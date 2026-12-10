#!/usr/bin/env bash
# Reproduce the Ledger box from a fresh Ubuntu 24.04 (Lightsail 2 vCPU / 2 GB).
# Run as root from the repository root:  sudo ./setup.sh
# Not run on the development machine (no sudo there); every step is idempotent.
set -euo pipefail
cd "$(dirname "$0")"
REPO="$(pwd)"
USER_NAME="${SUDO_USER:-ubuntu}"

# 1. Packages: compiler, io_uring, OpenSSL (AES-GCM, scrypt).
apt-get update
apt-get install -y --no-install-recommends gcc make curl git ca-certificates liburing-dev libssl-dev

# 2. Lean toolchain (pinned by lean-toolchain) for the build user.
sudo -u "$USER_NAME" bash -c 'command -v ~/.elan/bin/elan >/dev/null || \
  curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none'
sudo -u "$USER_NAME" bash -c "cd '$REPO' && PATH=\$HOME/.elan/bin:\$PATH ./build.sh && ./bin/ledger --selftest"

# 3. Kernel settings: many idle keep-alive connections, deep accept queue.
cat > /etc/sysctl.d/90-ledger.conf <<'SYS'
net.core.somaxconn = 65535
net.ipv4.tcp_max_syn_backlog = 65535
net.core.netdev_max_backlog = 16384
fs.file-max = 2097152
fs.nr_open = 2097152
net.ipv4.tcp_tw_reuse = 1
# small per-socket buffers: 60k connections must fit in 2 GB
net.ipv4.tcp_rmem = 4096 16384 262144
net.ipv4.tcp_wmem = 4096 16384 262144
vm.swappiness = 10
vm.dirty_background_bytes = 16777216
vm.dirty_bytes = 134217728
SYS
sysctl --system >/dev/null

# 4. Swap as a safety net (2 GB RAM).
if ! swapon --show | grep -q /swapfile; then
  fallocate -l 2G /swapfile && chmod 600 /swapfile && mkswap /swapfile && swapon /swapfile
  grep -q /swapfile /etc/fstab || echo '/swapfile none swap sw 0 0' >> /etc/fstab
fi

# 5. Service on port 8080, data in /var/lib/ledger.
install -d -o "$USER_NAME" /var/lib/ledger
cat > /etc/systemd/system/ledger.service <<UNIT
[Unit]
Description=Ledger (LoggerBench server)
After=network-online.target

[Service]
User=$USER_NAME
ExecStart=$REPO/bin/ledger 8080 /var/lib/ledger
Restart=always
RestartSec=0
LimitNOFILE=1048576
LimitMEMLOCK=infinity

[Install]
WantedBy=multi-user.target
UNIT
systemctl daemon-reload
systemctl enable --now ledger
systemctl restart ledger
sleep 1
curl -fsS http://localhost:8080/api/v1/logger/health && echo
