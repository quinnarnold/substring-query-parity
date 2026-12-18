module
public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Data.Nat.Find
import Mathlib.Algebra.Group.Basic

/-!
# Factoring a binary word at unique overlaps

Assume that each word outside the factorial dictionary occurs at most
once. To test a nonempty word, keep the whole question if its tail is
in the dictionary. Otherwise test the first bit followed by the shortest
prefix of the tail outside the dictionary, and recurse on the tail.
Only the recursive call must be shorter. The overlap has a unique position
whenever it occurs, so positive answers glue together.
The multiplicities also satisfy an additive identity under two-sided
extension, since extending on the right preserves the first overlap.
-/

@[expose] public section
noncomputable section
namespace Theory.SubstringFactor
open scoped Classical

/-- Membership is inherited by every contiguous subword. -/
def Factorial (D : List Bool → Prop) : Prop :=
  ∀ a w b, D (a ++ w ++ b) → D w

/-- Every word outside the dictionary occurs at most once in `x`. -/
def UniqueOutside (D : List Bool → Prop) (x : List Bool) : Prop :=
  ∀ a w b c d, ¬ D w → x = a ++ w ++ b → x = c ++ w ++ d → a = c

variable {D : List Bool → Prop} {x w u : List Bool}

theorem exists_prefix (hw : ¬ D w) : ∃ n, ¬ D (w.take n) :=
  ⟨w.length, by rwa [List.take_length]⟩

/-- The shortest prefix of `w` outside the dictionary. -/
def anchor (hw : ¬ D w) : List Bool := w.take (Nat.find (exists_prefix hw))

theorem anchor_prefix (hw : ¬ D w) : anchor hw <+: w := List.take_prefix _ _

theorem anchor_outside (hw : ¬ D w) : ¬ D (anchor hw) := Nat.find_spec (exists_prefix hw)

theorem anchor_append {b : List Bool} (hw : ¬ D w) (hwb : ¬ D (w ++ b)) :
    anchor hwb = anchor hw := by
  have endpt : ¬ D (w.take w.length) := by rwa [List.take_length]
  have eq : Nat.find (exists_prefix hw) = Nat.find (exists_prefix hwb) := by
    apply Nat.find_congr (p := fun n => ¬ D (w.take n))
      (q := fun n => ¬ D ((w ++ b).take n)) endpt
    intro n hn
    rw [List.take_append_of_le_length hn]
  unfold anchor
  rw [← eq, List.take_append_of_le_length (Nat.find_min' (exists_prefix hw) endpt)]

/-- One copy of the question `w`. -/
def atom (w u : List Bool) : ℕ := if u = w then 1 else 0

/-- Count the questions obtained by peeling off the first bit together
with its overlap until the remaining tail is in the dictionary. -/
def e (D : List Bool → Prop) : List Bool → List Bool → ℕ
  | [] => atom []
  | i :: w => if h : D w then atom (i :: w) else atom (i :: anchor h) + e D w

theorem e_cons (i : Bool) (hw : ¬ D w) :
    e D (i :: w) = atom (i :: anchor hw) + e D w := by
  rw [e, dite_eq_right hw]

private theorem atom_ne : atom w u ≠ 0 ↔ u = w := by simp [atom]

private theorem e_cons_ne (i : Bool) (hw : ¬ D w) :
    e D (i :: w) u ≠ 0 ↔ u = i :: anchor hw ∨ e D w u ≠ 0 := by
  rw [e_cons i hw, Pi.add_apply, ← atom_ne]
  simp only [ne_eq, Nat.add_eq_zero_iff, not_and_or]

theorem infix_of_ne (hu : e D w u ≠ 0) : u <:+: w := by
  induction w with
  | nil =>
    rw [e, atom_ne] at hu
    exact hu ▸ List.infix_rfl
  | cons i w ih =>
    by_cases hw : D w
    · rw [e, dite_eq_left hw, atom_ne] at hu
      exact hu ▸ List.infix_rfl
    rcases (e_cons_ne i hw).mp hu with rfl | h
    · exact ((List.prefix_cons_inj i).mpr (anchor_prefix hw)).isInfix
    · exact List.infix_cons (ih h)

theorem length_le (hu : e D w u ≠ 0) : u.length ≤ w.length :=
  (infix_of_ne hu).length_le

/-- The occurrence of the overlap in the tail must start just after
the first bit of the other piece. -/
private theorem glue {p : List Bool} {i : Bool} (hx : UniqueOutside D x)
    (hp : ¬ D p) (pref : p <+: w) (left : i :: p <:+: x) (right : w <:+: x) :
    i :: w <:+: x := by
  obtain ⟨r, rfl⟩ := pref
  obtain ⟨a, b, h₁⟩ := left
  obtain ⟨c, d, h₂⟩ := right
  have eq := hx (a ++ [i]) p b c (r ++ d) hp
    (by simpa using h₁.symm) (by simpa using h₂.symm)
  subst c
  exact ⟨a, d, by simpa using h₂⟩

/-- Occurrence is equivalent to positive answers for all the factors. -/
theorem infix_iff (hx : UniqueOutside D x) (hw : ¬ D w) :
    w <:+: x ↔ ∀ u, e D w u ≠ 0 → u <:+: x := by
  refine ⟨fun h _ hu => (infix_of_ne hu).trans h, ?_⟩
  induction w with
  | nil => exact fun _ => List.nil_infix
  | cons i w ih =>
    intro h
    by_cases ht : D w
    · exact h _ (by rw [e, dite_eq_left ht, atom_ne])
    apply glue hx (anchor_outside ht) (anchor_prefix ht)
    · exact h _ ((e_cons_ne i ht).mpr (.inl rfl))
    · exact ih ht fun u hu => h u ((e_cons_ne i ht).mpr (.inr hu))

/-- Adding a prefix contributes the same multiplicities whether or
not a suffix has already been added to the shared word. -/
theorem e_add (hD : Factorial D) (hw : ¬ D w) (a b : List Bool) :
    e D w + e D (a ++ w ++ b) = e D (w ++ b) + e D (a ++ w) := by
  induction a with
  | nil => exact add_comm _ _
  | cons i a ih =>
    have h : ¬ D (a ++ w) := fun ht => hw (hD a w [] (by simpa using ht))
    have h' : ¬ D (a ++ w ++ b) := fun ht => hw (hD a w b ht)
    simp only [List.cons_append, e_cons i h', e_cons i h, anchor_append h h']
    rw [add_left_comm, ih, add_left_comm (atom _)]

end Theory.SubstringFactor
