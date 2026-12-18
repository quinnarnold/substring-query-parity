module
public import Mathlib.Data.Nat.Basic

/-!
# Comparing placements in a list of consecutive records

A marker identifies
the phase within a record. Every other record met by the same question
has a corresponding record at the other placement, with all local
coordinates unchanged. Intervals are half-open throughout.
-/

@[expose] public section
namespace Theory.SubstringPositions

variable {M R n a b t u j z : ℕ}

/-- A common marker at question offset j and local offset z fixes
the phase without identifying the record numbers. -/
theorem same_phase (ha : a+j = t*R+z) (hb : b+j = u*R+z) : a%R = b%R := by
  have e : a+u*R = b+t*R := by omega
  simpa only [Nat.add_mul_mod_self_right] using congrArg (· % R) e

theorem local_iff (e : a+u*R = b+t*R) : a+j = t*R+z ↔ b+j = u*R+z := by
  omega

theorem meets_iff (e : a+u*R = b+t*R) :
    (a < t*R+R ∧ t*R < a+n) ↔ (b < u*R+R ∧ u*R < b+n) := by
  omega

theorem full_iff (e : a+u*R = b+t*R) :
    (a ≤ t*R ∧ t*R+R ≤ a+n) ↔ (b ≤ u*R ∧ u*R+R ≤ b+n) := by
  omega

private theorem offset (a R : ℕ) : a/R*R + a%R = a := by
  rw [Nat.mul_comm,Nat.div_add_mod]

/-- The unique candidate for a containing record is the quotient.
Equality at the right boundary still gives a contained placement. -/
theorem containing (hR : 0 < R) (hn : 0 < n) :
    (t*R ≤ a ∧ a+n ≤ t*R+R) ↔ t = a/R ∧ a%R+n ≤ R := by
  have off := offset a R
  constructor
  · rintro ⟨lo,hi⟩
    have le := (Nat.le_div_iff_mul_le hR).mpr lo
    have lt : a/R < t+1 := (Nat.div_lt_iff_lt_mul hR).mpr (by
      rw [Nat.add_mul,Nat.one_mul]
      omega)
    have eq : t = a/R := by omega
    rw [← eq] at off
    exact ⟨eq,by omega⟩
  rintro ⟨rfl,small⟩
  omega

theorem inside (hR : 0 < R) (hn : 0 < n)
    (fa : a+n ≤ M*R) (fb : b+n ≤ M*R) (phase : a%R = b%R) (small : a%R+n ≤ R) :
    (∃ t < M, t*R ≤ a ∧ a+n ≤ t*R+R) ∧
      (∃ u < M, u*R ≤ b ∧ b+n ≤ u*R+R) := by
  refine ⟨⟨a/R,(Nat.div_lt_iff_lt_mul hR).mpr (by omega),?_⟩,
    ⟨b/R,(Nat.div_lt_iff_lt_mul hR).mpr (by omega),?_⟩⟩
  · exact (containing hR hn).mpr ⟨rfl,small⟩
  · exact (containing hR hn).mpr ⟨rfl,by rwa [← phase]⟩

/-- In the crossing case neither placement fits in any one record. -/
theorem crossing (hR : 0 < R) (hn : 0 < n) (phase : a%R = b%R) (large : R < a%R+n) :
    (∀ t, t*R ≤ a → a+n ≤ t*R+R → False) ∧
      (∀ u, u*R ≤ b → b+n ≤ u*R+R → False) := by
  constructor
  · intro t lo hi
    exact large.not_ge ((containing hR hn).mp ⟨lo,hi⟩).2
  · intro u lo hi
    rw [phase] at large
    exact large.not_ge ((containing hR hn).mp ⟨lo,hi⟩).2

/-- In the crossing case the first interior boundary has the same
positive offset in both questions and a next record on each side. -/
theorem boundary (hR : 0 < R) (fa : a+n ≤ M*R) (fb : b+n ≤ M*R)
    (phase : a%R = b%R) (large : R < a%R+n) :
    ∃ d, 0 < d ∧ d < n ∧ a+d = (a/R+1)*R ∧ b+d = (b/R+1)*R ∧
      a/R+1 < M ∧ b/R+1 < M := by
  have e (x : ℕ) : x + (R-x%R) = (x/R+1)*R := by
    have := offset x R
    have := Nat.mod_lt x hR
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have left := e a
  have right := e b
  rw [← phase] at right
  have rem := Nat.mod_lt a hR
  refine ⟨R-a%R,Nat.sub_pos_of_lt rem,by omega,left,right,?_,?_⟩
  · exact Nat.lt_of_mul_lt_mul_right (by omega : (a/R+1)*R < M*R)
  · exact Nat.lt_of_mul_lt_mul_right (by omega : (b/R+1)*R < M*R)

/-- Translate by the difference in the two initial record indices.
Because the old record is met, its displacement from a/R is nonnegative.
The fit of the second question keeps its translated index in range. -/
theorem alignment (hR : 0 < R) (_hn : 0 < n)
    (_fa : a+n ≤ M*R) (fb : b+n ≤ M*R) (phase : a%R = b%R)
    (_ht : t < M) (lo : a < t*R+R) (hi : t*R < a+n) :
    ∃ u < M, b < u*R+R ∧ u*R < b+n ∧ a+u*R = b+t*R := by
  have idx : a/R ≤ t := by
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hR,Nat.succ_mul]
    exact lo
  let u := b/R+(t-a/R)
  have e : a+u*R = b+t*R := by
    have joined : a/R*R + (t-a/R)*R = t*R := by
      rw [← Nat.add_mul,Nat.add_sub_of_le idx]
    have := offset a R
    have := offset b R
    unfold u
    rw [Nat.add_mul]
    omega
  obtain ⟨left,right⟩ := (meets_iff e).mp ⟨lo,hi⟩
  exact ⟨u,Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le right fb),left,right,e⟩

theorem alignment_unique {v : ℕ} (hR : 0 < R)
    (e : a+u*R = b+t*R) (f : a+v*R = b+t*R) : u = v :=
  Nat.mul_right_cancel hR (Nat.add_left_cancel (e.trans f.symm))

end Theory.SubstringPositions
end
