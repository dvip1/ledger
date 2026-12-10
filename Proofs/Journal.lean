import Proofs.Stream
import Proofs.Replay
/-! # J1: a torn or corrupted log tail never hides the frames before it

`pushFrame` writes `len u32 ‖ crc32c u32 ‖ payload`. Recovery parses with `parseFrames`, which
stops at the first frame that is truncated or fails its CRC. J1: for frames written by
`pushFrame`, followed by *any* bytes (a torn write, garbage, nothing), `parseFrames` returns every
one of those frames, at the right place, before it looks at the tail. -/
set_option linter.unusedSimpArgs false

namespace Ledger.Proofs
open Ledger Ledger.Codec

theorem get!_append_left (X Y : ByteArray) (j : Nat) (h : j < X.size) : (X ++ Y).get! j = X.get! j := by
  rw [get!_eq_byteZ, get!_eq_byteZ, byteZ_append]; simp [h]

theorem get!_append_right (X Y : ByteArray) (j : Nat) (h : X.size ≤ j) : (X ++ Y).get! j = Y.get! (j - X.size) := by
  rw [get!_eq_byteZ, get!_eq_byteZ, byteZ_append]; simp [show ¬ j < X.size by omega]

theorem rd32_append_left (X Y : ByteArray) (j : Nat) (h : j + 4 ≤ X.size) : rd32 (X ++ Y) j = rd32 X j := by
  unfold rd32
  rw [get!_append_left _ _ _ (by omega), get!_append_left _ _ _ (by omega), get!_append_left _ _ _ (by omega),
    get!_append_left _ _ _ (by omega)]

theorem rd32_append_right (X Y : ByteArray) (j : Nat) : rd32 (X ++ Y) (X.size + j) = rd32 Y j := by
  unfold rd32
  rw [get!_append_right _ _ _ (by omega), get!_append_right _ _ _ (by omega), get!_append_right _ _ _ (by omega),
    get!_append_right _ _ _ (by omega)]
  simp only [show X.size + j - X.size = j by omega, show X.size + j + 1 - X.size = j + 1 by omega,
    show X.size + j + 2 - X.size = j + 2 by omega, show X.size + j + 3 - X.size = j + 3 by omega]

theorem crcLoop_local (b b' : ByteArray) : ∀ (n i i' : Nat) (c : UInt32),
    (∀ j, j < n → b.get! (i + j) = b'.get! (i' + j)) → crcLoop b i c n = crcLoop b' i' c n := by
  intro n
  induction n with
  | zero => intro i i' c _; rfl
  | succ n ih =>
    intro i i' c h
    simp only [crcLoop]
    have h0 := h 0 (by omega)
    simp only [Nat.add_zero] at h0
    rw [h0]
    apply ih
    intro j hj
    have := h (j + 1) (by omega)
    rw [show i + 1 + j = i + (j + 1) by omega, show i' + 1 + j = i' + (j + 1) by omega]
    exact this

/-- One frame, as `pushFrame` writes it into an empty buffer. -/
def frame (p : ByteArray) : ByteArray := pushFrame .empty p

theorem pushSlice_all (out p : ByteArray) : pushSlice out p 0 p.size = out ++ p := by
  unfold pushSlice
  rw [ByteArray.copySlice_eq_append]
  simp [ByteArray.extract_zero_size]

theorem frame_eq (p : ByteArray) :
    frame p = push32 (push32 .empty p.size.toUInt32) (crc32c p 0 p.size.toUSize 0) ++ p := by
  unfold frame pushFrame; dsimp only; rw [pushSlice_all]

theorem toUSize_toNat (x : Nat) (h : x < USize.size) : x.toUSize.toNat = x := by
  simp [Nat.mod_eq_of_lt h]

theorem crc32c_eq (b : ByteArray) (off len : Nat) (ho : off < USize.size) (hl : len < USize.size) :
    crc32c b off.toUSize len.toUSize 0 = ~~~(crcLoop b off (~~~0) len) := by
  show crc32cRef b off.toUSize len.toUSize 0 = _
  unfold crc32cRef; rw [toUSize_toNat _ ho, toUSize_toNat _ hl]

/-- One well-formed frame is accepted and skipped, whatever follows it. -/
theorem parse_step (A p R : ByteArray) (acc : Array (Nat × Nat)) (f : Nat) (hp0 : 0 < p.size)
    (hp32 : p.size < 2 ^ 32) (hus : (A ++ (frame p ++ R)).size < USize.size) :
    parseFrames (A ++ (frame p ++ R)) A.size acc (f + 1) =
      parseFrames (A ++ (frame p ++ R)) (A.size + 8 + p.size) (acc.push (A.size + 8, p.size)) f := by
  have hfe := frame_eq p
  generalize hH : push32 (push32 .empty p.size.toUInt32) (crc32c p 0 p.size.toUSize 0) = H at hfe
  have hHs : H.size = 8 := by rw [← hH, size_push32, size_push32]; rfl
  have hb : A ++ (frame p ++ R) = A ++ (H ++ (p ++ R)) := by rw [hfe, ByteArray.append_assoc]
  rw [hb] at hus ⊢
  have hsz : (A ++ (H ++ (p ++ R))).size = A.size + 8 + p.size + R.size := by
    simp only [ByteArray.size_append, hHs]; omega
  have hL : rd32 (A ++ (H ++ (p ++ R))) A.size = p.size.toUInt32 := by
    have := rd32_append_right A (H ++ (p ++ R)) 0
    rw [Nat.add_zero] at this
    rw [this, rd32_append_left _ _ _ (by omega), ← hH, rd32_push32_lt _ _ _ (by simp [size_push32])]
    exact rd32_push32_eq ByteArray.empty _
  have hC : rd32 (A ++ (H ++ (p ++ R))) (A.size + 4) = crc32c p 0 p.size.toUSize 0 := by
    rw [rd32_append_right, rd32_append_left _ _ _ (by omega), ← hH]
    have : (push32 ByteArray.empty p.size.toUInt32).size = 4 := by rw [size_push32]; rfl
    rw [← this]; exact rd32_push32_eq _ _
  have hLn : p.size.toUInt32.toNat = p.size := by simp; omega
  conv => lhs; unfold parseFrames
  have c1 : ¬ (A.size + 8 > (A ++ (H ++ (p ++ R))).size) := by omega
  simp only [c1, ite_false, hL, hLn]
  have c2 : ¬ ((p.size == 0 || decide (A.size + 8 + p.size > (A ++ (H ++ (p ++ R))).size)) = true) := by
    rw [hsz]; intro h; simp at h
    rcases h with h | h
    · subst h; simp at hp0
    · omega
  simp only [c2, ite_false]
  have hcrc : crc32c (A ++ (H ++ (p ++ R))) (A.size + 8).toUSize p.size.toUSize 0 = crc32c p 0 p.size.toUSize 0 := by
    rw [crc32c_eq _ _ _ (by omega) (by omega)]
    show _ = crc32c p (0 : Nat).toUSize p.size.toUSize 0
    rw [crc32c_eq _ _ _ (by omega) (by omega)]
    congr 1
    apply crcLoop_local
    intro j hj
    rw [get!_append_right _ _ _ (by omega), get!_append_right _ _ _ (by omega), get!_append_left _ _ _ (by omega)]
    congr 1; omega
  rw [hcrc, hC]
  simp

/-- A log made of frames. -/
def frames : List ByteArray → ByteArray
  | [] => .empty
  | p :: ps => frame p ++ frames ps

/-- Where each frame's payload sits, for a log starting at byte `base`. -/
def entries (base : Nat) : List ByteArray → List (Nat × Nat)
  | [] => []
  | p :: ps => (base + 8, p.size) :: entries (base + 8 + p.size) ps

theorem size_frame (p : ByteArray) : (frame p).size = 8 + p.size := by
  rw [frame_eq, ByteArray.size_append, size_push32, size_push32]; rfl

theorem parse_frames : ∀ (ps : List ByteArray) (A T : ByteArray) (acc : Array (Nat × Nat)) (f : Nat),
    (∀ p ∈ ps, 0 < p.size ∧ p.size < 2 ^ 32) → (A ++ (frames ps ++ T)).size < USize.size →
    parseFrames (A ++ (frames ps ++ T)) A.size acc (f + ps.length) =
      parseFrames (A ++ (frames ps ++ T)) (A.size + (frames ps).size) (acc ++ (entries A.size ps).toArray) f := by
  intro ps
  induction ps with
  | nil => intro A T acc f _ _; simp [frames, entries]
  | cons p qs ih =>
    intro A T acc f hp hus
    have hp1 := hp p (by simp)
    have hb : A ++ (frames (p :: qs) ++ T) = A ++ (frame p ++ (frames qs ++ T)) := by
      simp [frames, ByteArray.append_assoc]
    rw [hb] at hus ⊢
    rw [show f + (p :: qs).length = (f + qs.length) + 1 by simp; omega]
    rw [parse_step A p (frames qs ++ T) acc _ hp1.1 hp1.2 hus]
    have hb2 : A ++ (frame p ++ (frames qs ++ T)) = (A ++ frame p) ++ (frames qs ++ T) := by
      simp [ByteArray.append_assoc]
    have hA : (A ++ frame p).size = A.size + 8 + p.size := by
      rw [ByteArray.size_append, size_frame]; omega
    rw [hb2] at hus ⊢
    have := ih (A ++ frame p) T (acc.push (A.size + 8, p.size)) f (fun q hq => hp q (by simp [hq])) hus
    rw [hA] at this
    rw [this]
    congr 1
    · simp only [frames, ByteArray.size_append, size_frame]; omega
    · simp [entries]

theorem parseFrames_mono (b : ByteArray) : ∀ (f o : Nat) (acc : Array (Nat × Nat)),
    ∃ X, (parseFrames b o acc f).1 = acc ++ X ∧ o ≤ (parseFrames b o acc f).2 := by
  intro f
  induction f with
  | zero => intro o acc; exact ⟨#[], by simp [parseFrames], by simp [parseFrames]⟩
  | succ f ih =>
    intro o acc
    unfold parseFrames
    split
    · exact ⟨#[], by simp, Nat.le_refl _⟩
    · dsimp only
      split
      · exact ⟨#[], by simp, Nat.le_refl _⟩
      · split
        · exact ⟨#[], by simp, Nat.le_refl _⟩
        · obtain ⟨X, h1, h2⟩ := ih (o + 8 + (rd32 b o).toNat) (acc.push (o + 8, (rd32 b o).toNat))
          exact ⟨#[(o + 8, (rd32 b o).toNat)] ++ X, by rw [h1]; simp, by omega⟩

theorem frames_size_ge (ps : List ByteArray) : ps.length ≤ (frames ps).size := by
  induction ps with
  | nil => simp
  | cons p qs ih => simp only [frames, ByteArray.size_append, size_frame, List.length_cons]; omega

/-- **J1.** A log whose first bytes are frames written by `pushFrame` (non-empty payloads), followed
    by anything at all, parses to exactly those frames first, and the valid prefix covers them:
    a torn or garbage tail can only add frames after them, never hide one. -/
theorem torn_tail_safe (ps : List ByteArray) (T : ByteArray)
    (hp : ∀ p ∈ ps, 0 < p.size ∧ p.size < 2 ^ 32) (hus : (frames ps ++ T).size < USize.size) :
    ∃ X, (parseFrames (frames ps ++ T) 0 #[] (frames ps ++ T).size).1 = (entries 0 ps).toArray ++ X ∧
      (frames ps).size ≤ (parseFrames (frames ps ++ T) 0 #[] (frames ps ++ T).size).2 := by
  have hf : (frames ps ++ T).size = ((frames ps ++ T).size - ps.length) + ps.length := by
    have := frames_size_ge ps; rw [ByteArray.size_append]; omega
  have h := parse_frames ps .empty T #[] ((frames ps ++ T).size - ps.length) hp (by simpa using hus)
  simp only [ByteArray.empty_append, ByteArray.size_empty, Nat.zero_add] at h
  rw [hf, h]
  obtain ⟨X, h1, h2⟩ := parseFrames_mono (frames ps ++ T) ((frames ps ++ T).size - ps.length) (frames ps).size
    (#[] ++ (entries 0 ps).toArray)
  exact ⟨X, by rw [h1]; simp, h2⟩

end Ledger.Proofs
