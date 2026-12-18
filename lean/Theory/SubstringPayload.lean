module
public import Theory.SubstringStuff
public import Theory.SubstringWalsh
import Mathlib.Data.Nat.Find

/-!
# From physical cuts to intervals of network letters

The parameter m here is
the full wire length. A record has r+1 fields of m letters of h bits.
Each field starts with a marker of length 2k+2 and restarts zero insertion.
A physical interval can leave at most its two extreme letters incomplete.
-/

@[expose] public section
namespace Theory.SubstringPayload

open SubstringStuff (pos pos_strictMono)
open SubstringWalsh (W)

/-- Physical length of a marked field. -/
def field (h m k : ℕ) : ℕ := (2*k+2) + pos k (h*m)

/-- Physical length of an entire record. -/
def width (h m r k : ℕ) : ℕ := (r+1) * field h m k

/-- Physical position of the raw bit numbered i, starting at zero. -/
def loc (h m k i : ℕ) : ℕ :=
  (i / (h*m)) * field h m k + (2*k+2) + pos k (i % (h*m))

/-- Unstuffed binary spelling of the tape of Walsh letters. -/
def raw {h : ℕ} (x : ℕ → W h) (i : ℕ) : Bool :=
  if hh : 0 < h then decide (x (i/h) ⟨i%h, Nat.mod_lt i hh⟩ = 1) else false

variable {h m r k i j t p e a d : ℕ} {x y : ℕ → W h}

private theorem div_letter (t : ℕ) (j : Fin h) : (t*h+j.val) / h = t := by
  rw [Nat.mul_comm, Nat.mul_add_div (Nat.zero_lt_of_lt j.isLt),
    Nat.div_eq_of_lt j.isLt, Nat.add_zero]

theorem raw_bit (x : ℕ → W h) (t : ℕ) (j : Fin h) :
    raw x (t*h+j.val) = decide (x t j = 1) := by
  have hh := Nat.zero_lt_of_lt j.isLt
  have hm : (t*h+j.val) % h = j.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  simp [raw, hh, hm, div_letter]

theorem letter_eq (same : ∀ j : Fin h, raw x (t*h+j.val) = raw y (t*h+j.val)) :
    x t = y t := by
  funext j
  have he := same j
  rw [raw_bit, raw_bit] at he
  exact (show ∀ u v : ZMod 2, decide (u = 1) = decide (v = 1) → u = v by decide) _ _ he

theorem loc_field (j : ℕ) (ht : t < h*m) :
    loc h m k (j*(h*m)+t) = j*field h m k + (2*k+2) + pos k t := by
  rw [loc, Nat.mul_comm j, Nat.mul_add_div (Nat.zero_lt_of_lt ht),
    Nat.div_eq_of_lt ht, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]

theorem field_pos (h m k : ℕ) : 0 < field h m k := by
  unfold field
  omega

theorem loc_bounds (k i : ℕ) (hb : 0 < h*m) :
    (i/(h*m))*field h m k + (2*k+2) ≤ loc h m k i ∧
    loc h m k i < (i/(h*m)+1)*field h m k := by
  have hpos := pos_strictMono k (Nat.mod_lt i hb)
  unfold loc
  rw [Nat.succ_mul (i/(h*m)) (field h m k)]
  unfold field
  omega

theorem loc_strictMono (h m k : ℕ) : StrictMono (loc h m k) := by
  intro i j lt
  by_cases hb : 0 < h*m
  · rcases (Nat.div_le_div_right (c := h*m) lt.le).eq_or_lt with same | step
    · have hi := Nat.div_add_mod i (h*m)
      have hj := Nat.div_add_mod j (h*m)
      rw [same] at hi
      have rem : i % (h*m) < j % (h*m) := by omega
      rw [loc, loc, same]
      exact Nat.add_lt_add_left (pos_strictMono k rem) _
    · have cmp := Nat.mul_le_mul_right (field h m k)
        (show i/(h*m)+1 ≤ j/(h*m) from step)
      have left := (loc_bounds k i hb).2
      have right := (loc_bounds k j hb).1
      omega
  · simp only [loc, show h*m = 0 by omega, Nat.div_zero, Nat.zero_mul, Nat.mod_zero]
    exact Nat.add_lt_add_left (pos_strictMono k lt) _

theorem loc_lt_width (k : ℕ) (hi : i < (r+1)*(h*m)) :
    loc h m k i < width h m r k := by
  have hb : 0 < h*m := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hi)
  have hi' := (Nat.div_lt_iff_lt_mul hb).mpr hi
  exact (loc_bounds k i hb).2.trans_le (Nat.mul_le_mul_right (field h m k) hi')

theorem letter_lt_iff (hh : 0 < h) :
    i/h < (r+1)*m ↔ i < (r+1)*(h*m) := by
  rw [Nat.div_lt_iff_lt_mul hh, Nat.mul_assoc, Nat.mul_comm m h]

/-- A physical cut induces a raw cut, including before the first or
after the last data bit. -/
private theorem bit_cut (h m r k p : ℕ) :
    ∃ s, s ≤ (r+1)*(h*m) ∧
      ∀ i, i < (r+1)*(h*m) → (i < s ↔ loc h m k i < p) := by
  have ex : ∃ i, (r+1)*(h*m) ≤ i ∨ p ≤ loc h m k i :=
    ⟨_, Or.inl le_rfl⟩
  refine ⟨Nat.find ex, Nat.find_min' ex (Or.inl le_rfl), ?_⟩
  intro i hi
  constructor
  · exact fun hlt => Nat.lt_of_not_ge (fun hc => Nat.find_min ex hlt (Or.inr hc))
  · intro before
    apply Nat.lt_of_not_ge
    intro ge
    rcases Nat.find_spec ex with outside | after
    · exact hi.not_ge (outside.trans ge)
    · exact before.not_ge (after.trans ((loc_strictMono h m k).monotone ge))

/-- A raw bit observed by the physical interval [p,e). -/
def Hit (h m r k p e i : ℕ) : Prop :=
  i < (r+1)*(h*m) ∧ p ≤ loc h m k i ∧ loc h m k i < e

/-- The visible letters form [a,d). Both extrema must be observed if
the interval is nonempty. The cuts do not depend on the tape. -/
structure Clip (h m r k p e a d : ℕ) : Prop where
  hpos : 0 < h
  le : a ≤ d
  bound : d ≤ (r+1)*m
  left : p = 0 → a = 0
  right : width h m r k ≤ e → d = (r+1)*m
  hit : ∀ i, Hit h m r k p e i → a ≤ i/h ∧ i/h < d
  first : a < d → ∃ i, Hit h m r k p e i ∧ i/h = a
  last : a < d → ∃ i, Hit h m r k p e i ∧ i/h = d-1

/-- Clip a physical fragment to the smallest interval of letters that
contains all its data bits. Empty fragments need no letter completions. -/
theorem clip (h m r k : ℕ) (hh : 0 < h) (hpe : p ≤ e) :
    ∃ a d, Clip h m r k p e a d := by
  obtain ⟨s, hs, cs⟩ := bit_cut h m r k p
  obtain ⟨u, hu, cu⟩ := bit_cut h m r k e
  have su : s ≤ u := by
    apply Nat.le_of_not_gt
    intro lt
    have ub := lt.trans_le hs
    exact (Nat.lt_irrefl u) ((cu u ub).mpr (((cs u ub).mp lt).trans_le hpe))
  have start : p = 0 → s = 0 := by
    intro hp
    by_contra! ne
    have he := (cs 0 (by omega)).mp (by omega)
    omega
  have finish : width h m r k ≤ e → u = (r+1)*(h*m) := by
    intro he
    refine le_antisymm hu (Nat.le_of_not_gt ?_)
    intro lt
    exact (Nat.lt_irrefl u) ((cu u lt).mpr ((loc_lt_width k lt).trans_le he))
  have visible (i : ℕ) : Hit h m r k p e i ↔ s ≤ i ∧ i < u := by
    constructor
    · rintro ⟨hi,hp,he⟩
      exact ⟨Nat.le_of_not_gt (fun lt => hp.not_gt ((cs i hi).mp lt)), (cu i hi).mpr he⟩
    · rintro ⟨si,iu⟩
      have hi := iu.trans_le hu
      exact ⟨hi,Nat.le_of_not_gt (fun lt => si.not_gt ((cs i hi).mpr lt)), (cu i hi).mp iu⟩
  have end_div : (r+1)*(h*m)/h = (r+1)*m := by
    rw [Nat.mul_comm h m, ← Nat.mul_assoc, Nat.mul_div_cancel _ hh]
  rcases su.eq_or_lt with same | lt
  · have sd := Nat.div_le_div_right (c := h) hs
    rw [end_div] at sd
    refine ⟨s/h, s/h, hh, le_rfl, sd, ?_, ?_, ?_, ?_, ?_⟩
    · intro hp
      rw [start hp, Nat.zero_div]
    · intro he
      rw [same, finish he, end_div]
    · intro i hi
      have := (visible i).mp hi
      omega
    · exact fun hlt => (Nat.lt_irrefl _ hlt).elim
    · exact fun hlt => (Nat.lt_irrefl _ hlt).elim
  · have ord := Nat.div_le_div_right (c := h) (show s ≤ u-1 by omega)
    have bd : (u-1)/h < (r+1)*m := (letter_lt_iff hh).mpr (by omega)
    refine ⟨s/h, (u-1)/h+1, hh, by omega, bd, ?_, ?_, ?_, ?_, ?_⟩
    · intro hp
      rw [start hp, Nat.zero_div]
    · intro he
      have last := finish he
      have next : u-1 < ((u-1)/h+1)*h := (Nat.div_lt_iff_lt_mul hh).mp (Nat.lt_succ_self _)
      have ge := Nat.div_le_div_right (c := h)
        (show (r+1)*(h*m) ≤ ((u-1)/h+1)*h by omega)
      rw [end_div, Nat.mul_div_cancel _ hh] at ge
      exact le_antisymm bd ge
    · intro i hi
      obtain ⟨si,iu⟩ := (visible i).mp hi
      exact ⟨Nat.div_le_div_right si,
        Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : i ≤ u-1))⟩
    · exact fun _ => ⟨s, (visible s).mpr ⟨le_rfl,lt⟩, rfl⟩
    · exact fun _ => ⟨u-1, (visible _).mpr (by omega), (Nat.add_sub_cancel _ 1).symm⟩

theorem Clip.covers (c : Clip h m r k p e a d)
    (hi : i < (r+1)*(h*m)) (hl : p ≤ loc h m k i) (hr : loc h m k i < e) :
    a ≤ i/h ∧ i/h < d :=
  c.hit i ⟨hi,hl,hr⟩

/-- Every bit in an interior letter is visible. The first and last
letters also have the respective one-sided guarantees at a record end. -/
theorem Clip.complete (c : Clip h m r k p e a d)
    (lo : a ≤ i/h) (hi : i/h < d)
    (left : i/h = a → p = 0) (right : i/h = d-1 → width h m r k ≤ e) :
    Hit h m r k p e i := by
  have bound := (letter_lt_iff c.hpos).mp (hi.trans_le c.bound)
  have ne := lo.trans_lt hi
  refine ⟨bound, ?_, ?_⟩
  · rcases lo.eq_or_lt with eq | lt
    · rw [left eq.symm]
      exact Nat.zero_le _
    obtain ⟨j,hj,eq⟩ := c.first ne
    have before : j < i := by
      apply Nat.lt_of_not_ge
      intro ge
      have cmp := Nat.div_le_div_right (c := h) ge
      omega
    exact hj.2.1.trans (loc_strictMono h m k before).le
  · by_cases eq : i/h = d-1
    · exact (loc_lt_width k bound).trans_le (right eq)
    obtain ⟨j,hj,last⟩ := c.last ne
    have after : i < j := by
      apply Nat.lt_of_not_ge
      intro ge
      have cmp := Nat.div_le_div_right (c := h) ge
      omega
    exact (loc_strictMono h m k after).trans hj.2.2

theorem Clip.mem_iff (c : Clip h m r k p e a d) (t : ℕ) :
    a ≤ t ∧ t < d ↔ ∃ i, Hit h m r k p e i ∧ i/h = t := by
  constructor
  · rintro ⟨lo,hi⟩
    by_cases l : t = a
    · rw [l]
      exact c.first (lo.trans_lt hi)
    by_cases u : t = d-1
    · rw [u]
      exact c.last (lo.trans_lt hi)
    have div := Nat.mul_div_cancel t c.hpos
    exact ⟨t*h,c.complete (by omega) (by omega) (by omega) (by omega),div⟩
  · rintro ⟨i,hit,rfl⟩
    exact c.hit i hit

/-- An observed bit in an intermediate field, together with a record
boundary, forces the corresponding entire address window into [a,d). -/
theorem Clip.address (c : Clip h m r k p e a d) (hit : Hit h m r k p e i)
    (variableStart : m ≤ i/h) (variableEnd : i/h < r*m)
    (touch : p = 0 ∨ width h m r k ≤ e) :
    (a = 0 ∧ m < d) ∨ (d = (r+1)*m ∧ a < r*m) := by
  obtain ⟨lo,hi⟩ := c.hit i hit
  rcases touch with hl | hr
  · exact Or.inl ⟨c.left hl, variableStart.trans_lt hi⟩
  · exact Or.inr ⟨c.right hr, lo.trans_lt variableEnd⟩

/-- Agreement of visible raw bits pins all letters once the two possible
cut letters are specified. Each endpoint condition disappears independently
at the corresponding end of the record. -/
theorem Clip.read (c : Clip h m r k p e a d)
    (same : ∀ i, Hit h m r k p e i → raw x i = raw y i)
    (left : a < d → 0 < p → x a = y a)
    (right : a < d → e < width h m r k → x (d-1) = y (d-1)) :
    ∀ t, a ≤ t → t < d → x t = y t := by
  intro t lo hi
  have ne := lo.trans_lt hi
  by_cases l : t = a ∧ 0 < p
  · rw [l.1]
    exact left ne l.2
  by_cases u : t = d-1 ∧ e < width h m r k
  · rw [u.1]
    exact right ne u.2
  apply letter_eq
  intro j
  apply same
  apply c.complete <;> rw [div_letter] <;> omega

theorem Clip.letters (c : Clip h m r k p e a d)
    (same : ∀ i, i < (r+1)*(h*m) → p ≤ loc h m k i → loc h m k i < e →
      raw x i = raw y i)
    (ends : a < d → x a = y a ∧ x (d-1) = y (d-1)) :
    ∀ t, a ≤ t → t < d → x t = y t :=
  c.read (fun i hi => same i hi.1 hi.2.1 hi.2.2)
    (fun h _ => (ends h).1) (fun h _ => (ends h).2)

/-- Conversely, an agreement of the letters provides all visible data
bits, independently of the spelling outside this physical fragment. -/
theorem Clip.replay (c : Clip h m r k p e a d)
    (same : ∀ t, a ≤ t → t < d → x t = y t)
    (i : ℕ) (hi : Hit h m r k p e i) : raw x i = raw y i := by
  obtain ⟨lo,upper⟩ := c.hit i hi
  simp only [raw, same _ lo upper]

end Theory.SubstringPayload
