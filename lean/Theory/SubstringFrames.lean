module
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max

/-!
# Absolute placements in two periods of equal length records

Each period starts
with the public gap. The indices of the complete records form one
interval in the doubled list, even if the placement crosses the
second gap. Only the records cut by the endpoints can be partial.
-/

@[expose] public section
namespace Theory.SubstringFrames

open Finset

/-- Two gaps of length G, before records zero and M. -/
def start (M R G t : ℕ) : ℕ := t*R + (if t < M then G else G+G)

variable {M R G t u a b x : ℕ}

theorem first (R G : ℕ) (ht : t < M) : start M R G t = t*R+G := by
  simp [start,ht]

theorem second (M R G u : ℕ) : start M R G (M+u) = M*R+G+(u*R+G) := by
  simp only [start,ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right M u)),Nat.add_mul]
  omega

theorem shift (R G : ℕ) (ht : t < M) :
    start M R G (M+t) = M*R+G+start M R G t := by
  rw [second,first R G ht]

/-- Distinct records are disjoint, including across the gap. -/
theorem separated (M R G : ℕ) (lt : t < u) : start M R G t + R ≤ start M R G u := by
  have h := Nat.mul_le_mul_right R (show t+1 ≤ u from lt)
  rw [Nat.add_mul,Nat.one_mul] at h
  unfold start
  split <;> split <;> omega

theorem monotone (M R G : ℕ) : Monotone (start M R G) := by
  intro i j hij
  rcases hij.eq_or_lt with rfl | lt
  · exact le_rfl
  have := separated M R G lt
  omega

theorem strictMono (M G : ℕ) (hR : 0 < R) : StrictMono (start M R G) := by
  intro i j lt
  have := separated M R G lt
  omega

theorem unique (lo : start M R G t ≤ x) (hi : x < start M R G t + R)
    (lo' : start M R G u ≤ x) (hi' : x < start M R G u + R) : t = u := by
  rcases lt_trichotomy t u with lt | eq | gt
  · have := separated M R G lt
    omega
  · exact eq
  · have := separated M R G gt
    omega

theorem first_bounds (R G : ℕ) (ht : t < M) :
    G ≤ start M R G t ∧ start M R G t + R ≤ M*R+G := by
  have h := Nat.mul_le_mul_right R (show t+1 ≤ M from ht)
  rw [Nat.add_mul,Nat.one_mul] at h
  rw [first _ _ ht]
  omega

theorem second_bounds (R G : ℕ) (lo : M ≤ t) (ht : t < 2*M) :
    M*R+G+G ≤ start M R G t ∧ start M R G t + R ≤ 2*(M*R+G) := by
  have h := Nat.mul_le_mul_right R (show t+1 ≤ 2*M from ht)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at h
  have := Nat.mul_le_mul_right R lo
  rw [start,ite_eq_right (Nat.not_lt.mpr lo)]
  omega

theorem bounds (R G : ℕ) (ht : t < 2*M) :
    G ≤ start M R G t ∧ start M R G t + R ≤ 2*(M*R+G) := by
  rcases lt_or_ge t M with lt | ge
  · have := first_bounds R G lt
    omega
  · have := second_bounds R G ge ht
    omega

private theorem block (hR : 0 < R) (lo : G ≤ x) (hi : x < M*R+G) :
    ∃ t, t < M ∧ t*R+G ≤ x ∧ x < t*R+G+R := by
  refine ⟨(x-G)/R,(Nat.div_lt_iff_lt_mul hR).mpr (by omega),?_⟩
  have h := Nat.div_mul_le_self (x-G) R
  have l := Nat.lt_mul_div_succ (x-G) hR
  rw [Nat.mul_comm R,Nat.add_mul,Nat.one_mul] at l
  omega

/-- Exact coverage, with the two gaps omitted. -/
theorem record_iff (hR : 0 < R) :
    (∃ t, t < 2*M ∧ start M R G t ≤ x ∧ x < start M R G t + R) ↔
      (G ≤ x ∧ x < M*R+G) ∨ (M*R+G+G ≤ x ∧ x < 2*(M*R+G)) := by
  constructor
  · rintro ⟨t,ht,lo,hi⟩
    rcases lt_or_ge t M with lt | ge
    · have := first_bounds R G lt
      omega
    · have := second_bounds R G ge ht
      omega
  rintro (⟨lo,hi⟩ | ⟨lo,hi⟩)
  · obtain ⟨t,ht,l,u⟩ := block hR lo hi
    refine ⟨t,by omega,?_⟩
    rw [first R G ht]
    exact ⟨l,u⟩
  obtain ⟨t,ht,l,u⟩ := block (x := x-(M*R+G)) (M := M) (G := G) hR (by omega) (by omega)
  refine ⟨M+t,by omega,?_⟩
  rw [second]
  omega

theorem cover (hR : 0 < R) (hx : x < 2*(M*R+G)) :
    x < G ∨ (M*R+G ≤ x ∧ x < M*R+G+G) ∨
      ∃ t, t < 2*M ∧ start M R G t ≤ x ∧ x < start M R G t + R := by
  rw [record_iff hR]
  omega

/-- The exact interval of complete records. When there are none the
empty interval [0,0) works, even for a placement inside a gap. -/
theorem whole (M R G a b : ℕ) :
    ∃ l r : ℕ, l ≤ r ∧ r ≤ 2*M ∧
      ∀ t, t ∈ Ico l r ↔ t < 2*M ∧ a ≤ start M R G t ∧ start M R G t + R ≤ b := by
  let S := (range (2*M)).filter fun t => a ≤ start M R G t ∧ start M R G t + R ≤ b
  have mem (t) : t ∈ S ↔ t < 2*M ∧ a ≤ start M R G t ∧ start M R G t + R ≤ b := by
    simp [S]
  by_cases hs : S.Nonempty
  · have lo := (mem _).mp (min'_mem S hs)
    have hi := (mem _).mp (max'_mem S hs)
    have order := min'_le S _ (max'_mem S hs)
    refine ⟨S.min' hs,S.max' hs+1,by omega,hi.1,?_⟩
    intro t
    rw [mem_Ico]
    constructor
    · rintro ⟨l,r⟩
      have left := monotone M R G l
      have right := monotone M R G (Nat.le_of_lt_succ r)
      omega
    intro h
    have ht := (mem _).mpr h
    exact ⟨min'_le S t ht,Nat.lt_succ_of_le (le_max' S t ht)⟩
  refine ⟨0,0,le_rfl,Nat.zero_le _,fun t => ?_⟩
  rw [← mem,not_nonempty_iff_eq_empty.mp hs]
  simp

/-- A strict cut through a record identifies at most one index. -/
theorem endpoint (M R G x : ℕ) :
    ∃ side : Option ℕ, ∀ t, side = some t ↔
      t < 2*M ∧ start M R G t < x ∧ x < start M R G t + R := by
  by_cases h : ∃ t, t < 2*M ∧ start M R G t < x ∧ x < start M R G t + R
  · obtain ⟨t,ht,lo,hi⟩ := h
    refine ⟨some t,fun u => ?_⟩
    rw [Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨ht,lo,hi⟩
    rintro ⟨_,l,r⟩
    exact unique lo.le hi l.le r
  exact ⟨none,fun t => iff_of_false (by simp) (fun ht => h ⟨t,ht⟩)⟩

/-- Outside the single-record case, require one interval of full records
and at most two partial records. A cut exactly at a boundary contributes
no partial record on that side. -/
theorem decompose (_hM : 0 < M) (_hR : 0 < R) (_hab : a ≤ b)
    (noInside : ∀ t, t < 2*M → start M R G t ≤ a → b ≤ start M R G t + R → False) :
    ∃ (l r : ℕ) (left right : Option ℕ), l ≤ r ∧ r ≤ 2*M ∧
      (∀ t ∈ Ico l r, a ≤ start M R G t ∧ start M R G t + R ≤ b) ∧
      (∀ t, left = some t → t < 2*M ∧ start M R G t < a ∧
        a < start M R G t + R ∧ start M R G t + R ≤ b) ∧
      (∀ t, right = some t → t < 2*M ∧ a ≤ start M R G t ∧
        start M R G t < b ∧ b < start M R G t + R) ∧
      (∀ t, t < 2*M → a < start M R G t + R → start M R G t < b →
        left = some t ∨ right = some t ∨ t ∈ Ico l r) := by
  obtain ⟨l,r,lr,hi,full⟩ := whole M R G a b
  obtain ⟨left,L⟩ := endpoint M R G a
  obtain ⟨right,U⟩ := endpoint M R G b
  refine ⟨l,r,left,right,lr,hi,fun t ht => ((full t).mp ht).2,?_,?_,?_⟩
  · intro t eq
    obtain ⟨ht,lo,cut⟩ := (L t).mp eq
    exact ⟨ht,lo,cut,(Nat.lt_of_not_ge (noInside t ht lo.le)).le⟩
  · intro t eq
    obtain ⟨ht,cut,lt⟩ := (U t).mp eq
    have h : ¬ start M R G t ≤ a := fun ha => noInside t ht ha lt.le
    exact ⟨ht,(Nat.lt_of_not_ge h).le,cut,lt⟩
  intro t ht ha hb
  rw [L,U,full]
  omega

end Theory.SubstringFrames
end
