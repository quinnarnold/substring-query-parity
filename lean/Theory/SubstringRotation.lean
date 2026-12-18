module
public import Mathlib.Data.List.Rotate
public import Theory.SubstringParity

/-!
# A doubled binary period with a choice of cut

The public position is index zero in P. A bit chooses one of two
neighboring cuts before the doubled word is truncated. The resulting
linear word is tested by the same substring oracle as in SubstringParity.
-/

@[expose] public section
noncomputable section
namespace Theory.SubstringRotation

open Theory.SubstringRoutes

variable {P A w : List Bool} {e : ℕ} {c : Bool}

/-- The first three bits at the designated public cut. -/
def PublicCut (P : List Bool) : Prop := [false, true, true] <+: P

/-- False encodes sign +1, true encodes sign -1. -/
def offset (e : ℕ) (c : Bool) : ℕ := if e = 1 then c.toNat else 1 - c.toNat

def physical (A : List Bool) (e : ℕ) : List Bool := A ++ A ++ A.take e

def output (P : List Bool) (e : ℕ) (c : Bool) : List Bool :=
  physical (P.rotate (offset e c)) e

/-- A consecutive occurrence anywhere in the linear word x. -/
def Matches (x w : List Bool) : Prop := w <:+: x

/-- Parity of the number of true bits, computed in ZMod 2. -/
def parity (x : List Bool) : Bool := toBool (x.map toBit).sum

/-- The predicate agrees with the polynomial model for every question,
including the empty question. -/
theorem oracle_matches (x : List Bool) (q : SubstringParity.Question x.length) :
    SubstringParity.oracle x.get q = true ↔ Matches x (List.ofFn q.2) := by
  classical
  rw [SubstringParity.oracle, decide_eq_true_iff, Matches, List.infix_iff_getElem?]
  constructor
  · rintro ⟨k, le, ok⟩
    refine ⟨k, by rw [List.length_ofFn]; omega, ?_⟩
    intro i hi
    have lt : i < q.1.val := by simpa using hi
    rw [Nat.add_comm, List.getElem?_eq_getElem (by omega), List.getElem_ofFn]
    exact congrArg some (ok ⟨i,lt⟩)
  · rintro ⟨k, le, ok⟩
    rw [List.length_ofFn] at le
    refine ⟨k, by omega, ?_⟩
    intro j
    have m := ok j.val (by simp)
    rw [Nat.add_comm, List.getElem?_eq_getElem (by omega), List.getElem_ofFn] at m
    exact Option.some.inj m

theorem odd_parity (x : List Bool) :
    SubstringParity.odd x.get = if parity x then 1 else 0 := by
  have eq : (x.map toBit).sum = ∑ i, toBit (x.get i) := by
    conv_lhs => rw [← List.ofFn_get x, List.map_ofFn, List.sum_ofFn]
    rfl
  simp only [SubstringParity.odd, parity, eq, SubstringRoutes.toBool, decide_eq_true_eq]
  split <;> simp_all

theorem length_output (hp : PublicCut P) (he : e = 1 ∨ e = 2) (c : Bool) :
    (output P e c).length = 2 * P.length + e := by
  have h : 3 ≤ P.length := List.IsPrefix.length_le hp
  simp only [output, physical, List.length_append, List.length_rotate, List.length_take]
  omega

/-- The complete copies cancel, so only one or two visible bits matter. -/
theorem parity_output (hp : PublicCut P) (he : e = 1 ∨ e = 2) (c : Bool) :
    parity (output P e c) = c := by
  have cancel : ∀ z : SubstringSwitch.Bit, z + z = 0 := by decide
  unfold parity output physical
  simp only [List.map_append, List.sum_append, cancel, zero_add]
  obtain ⟨t, rfl⟩ := hp
  rcases he with rfl | rfl <;> cases c <;> simp [offset] <;> decide

theorem odd_output (hp : PublicCut P) (he : e = 1 ∨ e = 2) (c : Bool) :
    SubstringParity.odd (output P e c).get = if c then 1 else 0 := by
  rw [odd_parity, parity_output hp he]

private theorem periodic_at {i : ℕ} (hi : i < (physical A e).length) :
    (physical A e)[i]? = A[i % A.length]? := by
  unfold physical at *
  rw [List.append_assoc] at *
  rcases lt_or_ge i A.length with h|h
  · rw [List.getElem?_append_left h, Nat.mod_eq_of_lt h]
  rw [List.getElem?_append_right h, Nat.mod_eq_sub_mod h]
  rcases lt_or_ge (i - A.length) A.length with h'|h'
  · rw [List.getElem?_append_left h', Nat.mod_eq_of_lt h']
  simp only [List.length_append, List.length_take] at hi
  rw [List.getElem?_append_right h', List.getElem?_take_of_lt (by omega),
    Nat.mod_eq_sub_mod h', Nat.mod_eq_of_lt (by omega)]


/-- A short substring can start anywhere on the circle. The extra prefix
creates no new circular words, even for starts in the last partial copy. -/
private theorem physical_iff (e : ℕ) (hw : w.length ≤ A.length) :
    Matches (physical A e) w ↔ ∃ B, A.IsRotated B ∧ w <+: B := by
  constructor
  · intro h
    obtain ⟨k, le, m⟩ := List.infix_iff_getElem?.mp h
    refine ⟨A.rotate k, ⟨k, rfl⟩, List.prefix_iff_getElem?.mpr ?_⟩
    intro i hi
    rw [List.getElem?_rotate (hi.trans_le hw)]
    exact (periodic_at (A := A) (e := e) (i := i + k) (by omega)).symm.trans (m i hi)
  · rintro ⟨B, rot, sub⟩
    obtain ⟨k, hk, rfl⟩ := List.isRotated_iff_mod.mp rot
    have seen : A.rotate k <:+: A ++ A := by
      rw [List.rotate_eq_drop_append_take hk]
      refine ⟨A.take k, A.drop k, ?_⟩
      rw [← List.append_assoc, List.take_append_drop, List.append_assoc, List.take_append_drop]
    exact sub.isInfix.trans (seen.trans (List.prefix_append _ _).isInfix)

theorem circular (e : ℕ) (c : Bool) (hw : w.length ≤ P.length) :
    Matches (output P e c) w ↔ ∃ B, P.IsRotated B ∧ w <+: B := by
  have rot : P.IsRotated (P.rotate (offset e c)) := ⟨_, rfl⟩
  rw [output, physical_iff e (by simpa using hw)]
  exact ⟨fun ⟨B,r,h⟩ => ⟨B,rot.trans r,h⟩, fun ⟨B,r,h⟩ => ⟨B,rot.symm.trans r,h⟩⟩

/-- For every query through length L the oracle answer is independent
of the chosen cut, including at lengths zero and L. -/
theorem short (e : ℕ) (c : Bool) (hw : w.length ≤ P.length) :
    Matches (output P e c) w ↔ Matches (P ++ P) w := by
  rw [circular e c hw]
  simpa [physical] using (physical_iff 0 hw).symm

/-- At length L or greater the initial L bits reveal the entire period
up to rotation. Neither uniqueness of the marker nor any choice of
decoding procedure is needed here. -/
theorem long (hw : P.length ≤ w.length) (h : Matches (output P e c) w) :
    P.IsRotated (w.take P.length) := by
  have part : Matches (output P e c) (w.take P.length) :=
    (List.take_prefix _ _).isInfix.trans h
  have len : (w.take P.length).length = P.length := by
    rw [List.length_take, min_eq_left hw]
  obtain ⟨B,rot,pre⟩ := (circular e c len.le).mp part
  rw [pre.eq_of_length (len.trans rot.perm.length_eq)]
  exact rot

end Theory.SubstringRotation
end
end
