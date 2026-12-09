import Lake
open Lake DSL

/-! Lake checks the Lean (implementation, specs and proofs) and emits C for the executable's
modules. `build.sh` compiles that C plus `c/*.c` with gcc and links `bin/ledger`. -/
package ledger where

lean_lib Ledger
lean_lib Spec
lean_lib Proofs

@[default_target]
lean_exe ledger where
  root := `Main
