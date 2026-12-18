module
public import Theory.SubstringMass

/-!
# Counting active exponents by short vectors and endpoint pairs

For each true answer allow one short vector, a zero contribution, or a
sum of two signed endpoint vectors. If j answers use short vectors then
at most 2(t-j) endpoints are needed. Within each of these two lists only
the multiplicities matter.
-/

@[expose] public section
noncomputable section
namespace Theory.SubstringSpan

open Finset SubstringCrux
open scoped Classical

/-- Sum over the possible numbers of short contributions. -/
def budget (B A t : ℕ) : ℕ :=
  ∑ j ∈ range (t + 1), (B + j).choose j * (A + 2 * (t - j)).choose (2 * (t - j))

variable {I E : Type}

/-- Sums from at most k entries, using none for unused positions. -/
private def sums (D : Finset (E → ℤ)) (k : ℕ) : Finset (E → ℤ) :=
  (univ : Finset (Sym (Option ↥D) k)).image (ShortBalance.decode Subtype.val)

private theorem sums_mem (D : Finset (E → ℤ)) (k : ℕ) (L : List ↥D)
    (hl : L.length ≤ k) : (L.map Subtype.val).sum ∈ sums D k := by
  let K := L.map some ++ List.replicate (k - L.length) none
  have hc : (K : Multiset (Option ↥D)).card = k := by
    simp only [K, Multiset.coe_card, List.length_append, List.length_map,
      List.length_replicate, Nat.add_sub_of_le hl]
  refine mem_image.mpr ⟨⟨K, hc⟩, mem_univ _, ?_⟩
  unfold ShortBalance.decode
  rw [Multiset.map_coe, Multiset.sum_coe]
  simp [K, List.map_map, Function.comp_def]

private theorem sums_card (D : Finset (E → ℤ)) (k : ℕ) {b : ℕ} (h : D.card ≤ b) :
    (sums D k).card ≤ (b + k).choose k := by
  refine card_image_le.trans ?_
  rw [card_univ, Sym.card_sym_eq_choose, Fintype.card_option, Fintype.card_coe,
    Nat.succ_add_sub_one]
  exact Nat.choose_le_choose k (Nat.add_le_add_right h k)

private def signed : (E → ℕ) →+ (E → ℤ) where
  toFun a i := a i
  map_zero' := by funext i; simp
  map_add' := by intro a b; funext i; simp

private theorem signed_injective : Function.Injective (signed (E := E)) :=
  fun _ _ h => funext fun i => Int.ofNat_inj.mp (congrFun h i)

/-- Split a set of true answers into the two lists, charging an endpoint
pair only to an answer that did not already use a short vector. -/
private theorem split (e : I → E → ℕ) (y : I → Bool) (short ends : Finset (E → ℤ))
    (cover : ∀ i, y i = true → signed (e i) ∈ short ∨ e i = 0 ∨
      ∃ a ∈ ends, ∃ b ∈ ends, signed (e i) = a + b)
    (s : Finset I) (yes : ∀ i ∈ s, y i = true) :
    ∃ (L : List ↥short) (R : List ↥ends), L.length ≤ s.card ∧
      R.length ≤ 2 * (s.card - L.length) ∧
      signed (∑ i ∈ s, e i) = (L.map Subtype.val).sum + (R.map Subtype.val).sum := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[], [], by simp⟩
  | @insert i s hi ih =>
    obtain ⟨L, R, hl, hr, eq⟩ := ih fun j hj => yes j (mem_insert_of_mem hj)
    rw [card_insert_of_notMem hi, sum_insert hi, map_add, eq]
    rcases cover i (yes i (mem_insert_self _ _)) with h | h | ⟨a, ha, b, hb, h⟩
    · refine ⟨⟨_, h⟩ :: L, R, by simp; omega, by simp; omega, ?_⟩
      simp [add_assoc]
    · exact ⟨L, R, by omega, by omega, by simp [h]⟩
    · refine ⟨L, ⟨a, ha⟩ :: ⟨b, hb⟩ :: R, by omega, by simp; omega, ?_⟩
      rw [h]
      simp only [List.map_cons, List.sum_cons]
      ac_rfl

/-- Count all active exponents without choosing a unique representation
of a query or a unique realization of an exponent. -/
theorem count [Fintype I] [Fintype E] (e : I → E → ℕ) (y : I → Bool) (t B A : ℕ)
    (short ends : Finset (E → ℤ)) (hs : short.card ≤ B) (he : ends.card ≤ A)
    (cover : ∀ i, y i = true → (fun k => (e i k : ℤ)) ∈ short ∨ e i = 0 ∨
      ∃ a ∈ ends, ∃ b ∈ ends, (fun k => (e i k : ℤ)) = a + b) :
    (SubstringMass.active e y t).card ≤ budget B A t := by
  let U (j : ℕ) := (sums short j ×ˢ sums ends (2 * (t - j))).image fun p => p.1 + p.2
  have sub : (SubstringMass.active e y t).image signed ⊆ (range (t + 1)).biUnion U := by
    intro z hz
    obtain ⟨α, hα, rfl⟩ := mem_image.mp hz
    obtain ⟨s, h, rfl⟩ := mem_image.mp hα
    obtain ⟨le, yes⟩ := (mem_filter.mp h).2
    obtain ⟨L, R, hl, hr, eq⟩ := split e y short ends cover s yes
    refine mem_biUnion.mpr ⟨L.length, mem_range.mpr (Nat.lt_succ_of_le (hl.trans le)), ?_⟩
    refine mem_image.mpr ⟨(_, _), mem_product.mpr ⟨sums_mem short _ L le_rfl,
      sums_mem ends _ R (by omega)⟩, eq.symm⟩
  rw [← card_image_of_injective _ signed_injective]
  refine (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun j _ => ?_))
  refine card_image_le.trans ?_
  rw [card_product]
  exact Nat.mul_le_mul (sums_card short j hs) (sums_card ends _ he)

end Theory.SubstringSpan
