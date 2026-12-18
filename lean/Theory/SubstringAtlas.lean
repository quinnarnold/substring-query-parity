module
public import Theory.SubstringFactor
public import Theory.SubstringRepeat
public import Theory.SubstringMass

/-!
# Factoring substring answers with a fixed dictionary

Use one coordinate for each short question. A long repeated word has
constant answer true on its dictionary class. Every remaining word splits
at unique overlaps. On a fixed input, the multiplicity vector of each
positive long question is a sum of two vectors indexed by its endpoints.
-/

@[expose] public section
noncomputable section
namespace Theory.SubstringAtlas

open Finset SubstringUpper SubstringParity SubstringFactor SubstringRepeat
open SubstringCrux (Enabled)
open scoped Classical

variable {n m r L : ℕ}

/-! ## Questions as words -/

private def word (i : Question n) : List Bool := List.ofFn i.2

private theorem word_length (i : Question n) : (word i).length ≤ n := by
  rw [word,List.length_ofFn]
  exact Nat.le_of_lt_succ i.1.isLt

private theorem oracle_word (x : Word n) (i : Question n) :
    oracle x i = true ↔ word i <:+: List.ofFn x := by
  rw [oracle,decide_eq_true_iff,word,List.infix_iff_getElem?]
  constructor
  · rintro ⟨a,fit,agree⟩
    refine ⟨a,by rw [List.length_ofFn,List.length_ofFn]; omega,?_⟩
    intro j hj
    have bound : j < i.1.val := by simpa using hj
    rw [Nat.add_comm,List.getElem?_ofFn,dite_eq_left (by omega),List.getElem_ofFn]
    exact congrArg some (agree ⟨j,bound⟩)
  rintro ⟨a,fit,agree⟩
  rw [List.length_ofFn,List.length_ofFn] at fit
  refine ⟨a,by omega,fun j => ?_⟩
  have same := agree j.val (by simp)
  rw [Nat.add_comm,List.getElem?_ofFn,dite_eq_left (by omega),List.getElem_ofFn] at same
  exact Option.some.inj same

/-- Every factor with nonzero multiplicity can be queried. -/
private theorem enabled_iff (x : Word n) (f : List Bool → ℕ)
    (bound : ∀ u, f u ≠ 0 → u.length ≤ n) :
    Enabled (oracle x) (fun k => f (word k)) ↔
      ∀ u, f u ≠ 0 → u <:+: List.ofFn x := by
  constructor
  · intro enabled u hu
    let i := question u.get (bound u hu)
    have eq : word i = u := List.ofFn_get u
    rw [← eq]
    exact (oracle_word x i).mp (enabled i (by change f (word i) ≠ 0; rwa [eq]))
  · exact fun hit i hi => (oracle_word x i).mpr (hit _ hi)

/-- The same monomial is used for every input with the given dictionary. -/
private def represent (L : ℕ) (D : List Bool → Prop) (i : Question n) : Question n → ℕ :=
  if (word i).length < L then fun k => atom (word i) (word k)
  else if D (word i) then 0
  else fun k => e D (word i) (word k)

private theorem exact_on (L : ℕ) (x : Word n) (i : Question n) :
    oracle x i = true ↔ Enabled (oracle x) (represent L (small L x) i) := by
  rw [oracle_word,represent]
  by_cases short : (word i).length < L
  · have bound (u : List Bool) (h : atom (word i) u ≠ 0) : u.length ≤ n := by
      have eq : u = word i := by simpa [atom] using h
      exact eq.symm ▸ word_length i
    rw [ite_eq_left short,enabled_iff x _ bound]
    simp [atom]
  rw [ite_eq_right short]
  by_cases known : small L x (word i)
  · rw [ite_eq_left known]
    obtain ⟨a,_,_,hit,_⟩ := (small_iff.mp known).resolve_left short
    obtain ⟨u,v,eq,_⟩ := (at_iff x _ a).mp hit
    exact ⟨fun _ _ h => (h rfl).elim,fun _ => ⟨u,v,eq.symm⟩⟩
  rw [ite_eq_right known,enabled_iff x _ (fun _ hu =>
    (SubstringFactor.length_le hu).trans (word_length i))]
  exact SubstringFactor.infix_iff (SubstringRepeat.unique L x) known

/-! ## Short positive questions -/

/-- Below length m list every binary word. For the remaining lengths
below L, use one window at each possible starting position. -/
private def pool (m L : ℕ) (x : Word n) : Finset (List Bool) :=
  ((range m).biUnion fun k => (univ : Finset (Word k)).image List.ofFn) ∪
    ((Ico m L).biUnion fun k =>
      (range n).image fun a => ((List.ofFn x).drop a).take k)

private theorem mem_pool (m : ℕ) (hn : 0 < n) {x : Word n} {w : List Bool}
    (short : w.length < L) (hit : w <:+: List.ofFn x) : w ∈ pool m L x := by
  rw [pool,mem_union]
  rcases lt_or_ge w.length m with low|high
  · exact .inl (mem_biUnion.mpr ⟨w.length,mem_range.mpr low,
      mem_image.mpr ⟨w.get,mem_univ _,List.ofFn_get w⟩⟩)
  refine .inr (mem_biUnion.mpr ⟨w.length,mem_Ico.mpr ⟨high,short⟩,mem_image.mpr ?_⟩)
  by_cases empty : w.length = 0
  · have := List.length_eq_zero_iff.mp empty
    subst w
    exact ⟨0,mem_range.mpr hn,rfl⟩
  obtain ⟨a,b,eq⟩ := hit
  have size := congrArg List.length eq
  simp only [List.length_append,List.length_ofFn] at size
  refine ⟨a.length,mem_range.mpr (by omega),?_⟩
  rw [← eq,List.append_assoc,List.drop_left,List.take_left]

private theorem pool_card (hm : n ≤ 2^m) (hm' : 2^m ≤ 2*n) (hL : L = m+2*r+2)
    (x : Word n) : (pool m L x).card ≤ 6*n*2^r := by
  have early : ((range m).biUnion fun k =>
      (univ : Finset (Word k)).image List.ofFn).card ≤ 2^m := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ k ∈ range m, 2^k := by
        refine sum_le_sum fun k _ => card_image_le.trans ?_
        simp [Word]
      _ ≤ _ := by
        have sum := geom_sum_mul_add (1 : ℕ) m
        rw [Nat.mul_one] at sum
        change (∑ k ∈ range m, 2^k) + 1 = 2^m at sum
        omega
  have late : ((Ico m L).biUnion fun k =>
      (range n).image fun a => ((List.ofFn x).drop a).take k).card ≤ (L-m)*n := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _ ∈ Ico m L, n := sum_le_sum fun _ _ => card_image_le.trans_eq (card_range n)
      _ = _ := by rw [sum_const,Nat.card_Ico,smul_eq_mul]
  unfold pool
  apply (card_union_le _ _).trans
  calc
    _ ≤ 2^m + (L-m)*2^m := Nat.add_le_add early (late.trans (Nat.mul_le_mul_left _ hm))
    _ = (1+(L-m))*2^m := by rw [Nat.add_mul,Nat.one_mul]
    _ ≤ (3*2^r)*(2*n) := Nat.mul_le_mul (by have : r < 2^r := Nat.lt_two_pow_self; omega) hm'
    _ = _ := by ring

/-! ## Two endpoint vectors -/

/-- Evaluate multiplicities at query coordinates and allow subtraction. -/
private def vector (f : List Bool → ℕ) (i : Question n) : ℤ := f (word i)

/-- One family records suffixes minus the whole input, the other prefixes. -/
private def endpoints (D : List Bool → Prop) (x : Word n) : Finset (Question n → ℤ) :=
  ((range (n+1)).image fun a =>
    vector (e D ((List.ofFn x).drop a)) - vector (e D (List.ofFn x))) ∪
  ((range (n+1)).image fun b => vector (e D ((List.ofFn x).take b)))

private theorem endpoints_card (D : List Bool → Prop) (x : Word n) :
    (endpoints D x).card ≤ 2*(n+1) := by
  rw [endpoints,two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add
    (card_image_le.trans_eq (card_range _)) (card_image_le.trans_eq (card_range _)))

/-- For x = awb, use the suffix wb and prefix aw. The overlap identity
gives the vector of w after subtracting the vector of x once. -/
private theorem decompose {D : List Bool → Prop} (hD : Factorial D)
    {x : Word n} {w : List Bool} (hw : ¬ D w) (hit : w <:+: List.ofFn x) :
    ∃ p ∈ endpoints D x, ∃ q ∈ endpoints D x, vector (e D w) = p + q := by
  obtain ⟨a,b,eq⟩ := hit
  have size := congrArg List.length eq
  simp only [List.length_append,List.length_ofFn] at size
  refine ⟨vector (e D (w++b)) - vector (e D (List.ofFn x)),?_,vector (e D (a++w)),?_,?_⟩
  · refine mem_union.mpr (.inl (mem_image.mpr ⟨a.length,mem_range.mpr (by omega),?_⟩))
    rw [← eq,List.append_assoc,List.drop_left]
  · refine mem_union.mpr (.inr (mem_image.mpr ⟨(a++w).length,
      mem_range.mpr (by rw [List.length_append]; omega),?_⟩))
    rw [← eq,List.take_left]
  · rw [← eq]
    funext k
    have balance := congrFun (e_add hD hw a b) (word k)
    simp only [Pi.add_apply] at balance
    simp only [vector,Pi.add_apply,Pi.sub_apply]
    omega

/-- On a fixed dictionary class, every answer is a monomial in the true
substring coordinates. On each input, a positive answer has a short vector,
the zero vector, or a sum of two endpoint vectors. -/
theorem atlas (hm : n ≤ 2^m) (hm' : 2^m ≤ 2*n) (hL : L = m+2*r+2)
    (D : Finset (List Bool)) :
    ∃ e : Question n → Question n → ℕ, ∀ x : Word n, dict L x = D →
      (∀ i, oracle x i = true ↔ Enabled (oracle x) (e i)) ∧
      ∃ short ends : Finset (Question n → ℤ),
        short.card ≤ 6*n*2^r ∧ ends.card ≤ 2*(n+1) ∧
        ∀ i, oracle x i = true →
          (fun k => (e i k : ℤ)) ∈ short ∨ e i = 0 ∨
          ∃ a ∈ ends, ∃ b ∈ ends, (fun k => (e i k : ℤ)) = a + b := by
  refine ⟨represent L (fun w => w.length < L ∨ w ∈ D),?_⟩
  intro x hx
  subst D
  rw [show (fun w : List Bool => w.length < L ∨ w ∈ dict L x) = small L x from rfl]
  refine ⟨exact_on L x,(pool m L x).image (fun w => vector (atom w)),
    endpoints (small L x) x,card_image_le.trans (pool_card hm hm' hL x),endpoints_card _ _,?_⟩
  intro i yes
  have hit := (oracle_word x i).mp yes
  by_cases short : (word i).length < L
  · left
    rw [represent,ite_eq_left short]
    have hn : 0 < n := by have := Nat.one_le_pow m 2 Nat.two_pos; omega
    exact mem_image_of_mem _ (mem_pool m hn short hit)
  right
  by_cases known : small L x (word i)
  · left
    rw [represent,ite_eq_right short,ite_eq_left known]
  right
  rw [represent,ite_eq_right short,ite_eq_right known]
  exact decompose (SubstringRepeat.factorial L x) known hit

end Theory.SubstringAtlas
end
end
