module
public import Theory.SubstringRepeat
public import Theory.SubstringTrie
import Mathlib.Tactic.Ring

/-!
# A large class of words with a common dictionary

At least half of the binary cube has at most `t / s` distinct long
repeats. Counting the possible dictionaries on that half gives a lower
bound on the size of the largest class with identical repeats.
-/

@[expose] public section
noncomputable section
namespace Theory.SubstringClass
open Finset SubstringRepeat

variable {n L s t : ℕ}

private theorem half (hs : 0 < s) (ht : 0 < t) (fit : n ≤ t*s)
    (hL : 1 ≤ L) (cap : 4*n*s^2 ≤ 2^L) :
    2^n ≤ 2 * (univ.filter fun x : Fin n → Bool => (dict L x).card ≤ t/s).card := by
  let p := fun x : Fin n → Bool => (dict L x).card ≤ t/s
  let B := univ.filter fun x => ¬ p x
  have markov : B.card*t ≤ (∑ x : Fin n → Bool, (dict L x).card)*s := by
    calc
      _ = ∑ _ ∈ B, t := by simp
      _ ≤ ∑ x ∈ B, (dict L x).card*s := by
        refine sum_le_sum fun x hx => le_of_not_ge ?_
        exact fun h => (mem_filter.mp hx).2 ((Nat.le_div_iff_mul_le hs).mpr h)
      _ ≤ _ := by
        rw [← sum_mul]
        exact Nat.mul_le_mul_right _ (sum_le_sum_of_subset (filter_subset _ _))
  have bad : 2*B.card ≤ 2^n := by
    apply Nat.le_of_mul_le_mul_right _ ht
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := L) (by decide : 0 < 2))
    calc
      _ = 2^L * (2 * (B.card*t)) := by rw [Nat.mul_assoc 2]
      _ ≤ 2^L * (2 * ((∑ x : Fin n → Bool, (dict L x).card)*s)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ markov)
      _ = 2 * (2^L * (∑ x : Fin n → Bool, (dict L x).card)) * s := by ring
      _ ≤ 2 * (2 * n^2 * 2^n) * s :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (SubstringRepeat.count n L hL))
      _ = 4*n*s*2^n*n := by ring
      _ ≤ 4*n*s*2^n*(t*s) := Nat.mul_le_mul_left _ fit
      _ = 4*n*s^2*(2^n*t) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ cap
  have total := card_filter_add_card_filter_not (s := univ) p
  rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at total
  change 2^n ≤ 2 * (univ.filter p).card
  change (univ.filter p).card + B.card = 2^n at total
  omega

/-- One dictionary is shared by at least half the cube divided by the
number of possible encodings of a dictionary with at most `t / s` nodes. -/
theorem large (hs : 0 < s) (ht : 0 < t) (fit : n ≤ t*s)
    (hL : 1 ≤ L) (cap : 4*n*s^2 ≤ 2^L) :
    ∃ (D : Finset (List Bool)) (C : Finset (Fin n → Bool)),
      (∀ x ∈ C, dict L x = D) ∧ 2^n ≤ 2 * ((2^L + t/s).choose (t/s) * 4^(t/s)) * C.card := by
  let G := univ.filter fun x : Fin n → Bool => (dict L x).card ≤ t/s
  let F := G.image (dict L)
  have many : 2^n ≤ 2 * G.card := half hs ht fit hL cap
  have pos : 0 < 2^n := Nat.pow_pos (by decide)
  have ne : G.Nonempty := card_pos.mp (by omega)
  have bound : F.card ≤ (2^L + t/s).choose (t/s) * 4^(t/s) := by
    apply SubstringTrie.count
    · intro D hD
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hD
      exact (mem_filter.mp hx).2
    · intro D hD
      obtain ⟨x, _, rfl⟩ := mem_image.mp hD
      exact fun _ hw => (mem_dict.mp hw).1
    · intro D hD
      obtain ⟨x, _, rfl⟩ := mem_image.mp hD
      exact fun _ _ h hl => prefix_closed h hl
  let fiber := fun D => G.filter fun x => dict L x = D
  obtain ⟨D, _, best⟩ := F.exists_max_image (fun E => (fiber E).card) (ne.image _)
  have cover : G.card ≤ (fiber D).card * F.card :=
    card_le_mul_card_image_of_maps_to (fun _ hx => mem_image_of_mem (dict L) hx) _ best
  refine ⟨D, fiber D, fun _ hx => (mem_filter.mp hx).2, many.trans ?_⟩
  rw [Nat.mul_assoc, Nat.mul_comm _ (fiber D).card]
  exact Nat.mul_le_mul_left _ (cover.trans (Nat.mul_le_mul_left _ bound))

end Theory.SubstringClass
