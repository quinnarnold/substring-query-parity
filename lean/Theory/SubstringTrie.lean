module
public import Mathlib.Data.Sym.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Lex
import Mathlib.Data.List.OfFn
import Mathlib.Order.Prod.Lex.Basic

/-!
# Counting prefix-closed dictionaries above a length threshold

Store the words at the threshold as an unordered collection of roots,
padded to the size bound with a blank symbol. Visit all dictionary words
in order of length, breaking ties lexicographically, and store the two
bits indicating which children are present. Agreement through any level
fixes the positions of that level in the bit table, hence also the next
level.
-/

@[expose] public section
noncomputable section
namespace Theory.SubstringTrie
open Finset
open scoped Classical

variable {L K : ℕ} {D E : Finset (List Bool)} {u v : List Bool}

private def roots (L : ℕ) (D : Finset (List Bool)) : Finset (Fin L → Bool) :=
  univ.filter fun f => List.ofFn f ∈ D

private theorem roots_card (L : ℕ) (D : Finset (List Bool)) :
    (roots L D).card ≤ D.card :=
  card_le_card_of_injOn List.ofFn (fun _ h => (mem_filter.mp h).2)
    List.ofFn_injective.injOn

private def rootCode (L : ℕ) (size : D.card ≤ K) : Sym (Option (Fin L → Bool)) K :=
  Sym.mk ((roots L D).val.map some + Multiset.replicate (K - (roots L D).card) none)
    (by simp [Nat.add_sub_of_le ((roots_card L D).trans size)])

private theorem mem_rootCode (size : D.card ≤ K) (f : Fin L → Bool) :
    some f ∈ rootCode L size ↔ List.ofFn f ∈ D := by
  simp [rootCode, Sym.mem_mk, Multiset.mem_replicate, roots]

private theorem same_roots (sD : D.card ≤ K) (sE : E.card ≤ K)
    (h : rootCode L sD = rootCode L sE) (hu : u.length = L) :
    u ∈ D ↔ u ∈ E := by
  subst L
  rw [← List.ofFn_get u, ← mem_rootCode sD, h, mem_rootCode sE]

private def key (u : List Bool) : ℕ ×ₗ List Bool := toLex (u.length, u)

private def rank (D : Finset (List Bool)) (u : List Bool) : ℕ :=
  (D.filter fun v => key v < key u).card

private theorem rank_lt (hu : u ∈ D) (size : D.card ≤ K) : rank D u < K :=
  lt_of_lt_of_le (card_lt_card (filter_ssubset.mpr ⟨u, hu, lt_irrefl _⟩)) size

private theorem rank_strict (hu : u ∈ D) (h : key u < key v) : rank D u < rank D v := by
  apply card_lt_card
  refine ⟨fun w hw => ?_, fun sub => ?_⟩
  · exact mem_filter.mpr ⟨(mem_filter.mp hw).1, (mem_filter.mp hw).2.trans h⟩
  · exact (lt_irrefl (key u)) (mem_filter.mp (sub (mem_filter.mpr ⟨hu, h⟩))).2

private theorem rank_inj (hu : u ∈ D) (hv : v ∈ D) (h : rank D u = rank D v) : u = v := by
  rcases lt_trichotomy (key u) (key v) with lt | eq | gt
  · exact False.elim ((rank_strict hu lt).ne h)
  · exact congrArg Prod.snd (toLex.injective eq)
  · exact False.elim ((rank_strict hv gt).ne h.symm)

private theorem rank_eq (h : ∀ v : List Bool, v.length ≤ u.length → (v ∈ D ↔ v ∈ E)) :
    rank D u = rank E u := by
  unfold rank
  congr 1
  ext v
  rw [mem_filter, mem_filter]
  apply and_congr_left
  intro hv
  rcases Prod.Lex.lt_iff.mp hv with lt | ⟨eq, _⟩
  · exact h v lt.le
  · exact h v eq.le

private def bits (K : ℕ) (D : Finset (List Bool)) (i : Fin K) (b : Bool) : Bool :=
  decide (∃ u ∈ D, rank D u = i.val ∧ u ++ [b] ∈ D)

private theorem readBit (hu : u ∈ D) (i : Fin K) (hi : rank D u = i.val) (b : Bool) :
    bits K D i b = true ↔ u ++ [b] ∈ D := by
  rw [bits, decide_eq_true_iff]
  constructor
  · rintro ⟨v, hv, eq, child⟩
    rwa [rank_inj hu hv (hi.trans eq.symm)]
  · exact fun h => ⟨u, hu, hi, h⟩

private theorem decode (sD : D.card ≤ K) (sE : E.card ≤ K)
    (longD : ∀ w ∈ D, L ≤ w.length) (longE : ∀ w ∈ E, L ≤ w.length)
    (clD : ∀ u b, u ++ [b] ∈ D → L ≤ u.length → u ∈ D)
    (clE : ∀ u b, u ++ [b] ∈ E → L ≤ u.length → u ∈ E)
    (hroot : rootCode L sD = rootCode L sE) (hbits : bits K D = bits K E) : D = E := by
  ext w
  induction w using (measure List.length).wf.induction with
  | h w ih =>
    rcases lt_trichotomy w.length L with lt | eq | gt
    · exact ⟨fun h => (lt.not_ge (longD w h)).elim, fun h => (lt.not_ge (longE w h)).elim⟩
    · exact same_roots sD sE hroot eq
    have ne := List.length_pos_iff.mp ((Nat.zero_le L).trans_lt gt)
    have split : ∃ u b, w = u ++ [b] := ⟨_, _, (List.dropLast_append_getLast ne).symm⟩
    obtain ⟨u, b, rfl⟩ := split
    simp only [List.length_append, List.length_singleton] at gt
    have prev (v : List Bool) (hv : v.length ≤ u.length) : v ∈ D ↔ v ∈ E :=
      ih v (show v.length < (u ++ [b]).length by simpa using Nat.lt_succ_of_le hv)
    by_cases hu : u ∈ D
    · let i : Fin K := ⟨rank D u, rank_lt hu sD⟩
      have hu' := (prev u le_rfl).mp hu
      rw [← readBit hu i rfl, hbits, readBit hu' i (rank_eq prev).symm]
    · have hl : L ≤ u.length := Nat.le_of_lt_succ gt
      have hu' := mt (prev u le_rfl).mpr hu
      exact ⟨fun h => (hu (clD u b h hl)).elim, fun h => (hu' (clE u b h hl)).elim⟩

/-- A dictionary of at most `K` words, closed under removing the last
bit down to length `L`, uses one padded root multiset and two bits per
available node. -/
theorem count (C : Finset (Finset (List Bool))) (L K : ℕ)
    (size : ∀ D ∈ C, D.card ≤ K) (long : ∀ D ∈ C, ∀ w ∈ D, L ≤ w.length)
    (closed : ∀ D ∈ C, ∀ u b, u ++ [b] ∈ D → L ≤ u.length → u ∈ D) :
    C.card ≤ (2^L + K).choose K * 4^K := by
  let code (D : C) := (rootCode L (size _ D.property), bits K D.val)
  have inj : Function.Injective code := by
    intro D E h
    exact Subtype.ext (decode (size _ D.property) (size _ E.property)
      (long _ D.property) (long _ E.property) (closed _ D.property) (closed _ E.property)
      (congrArg Prod.fst h) (congrArg Prod.snd h))
  have bound := Fintype.card_le_of_injective code inj
  rw [Fintype.card_coe, Fintype.card_prod, Sym.card_sym_eq_choose, Fintype.card_option,
    Nat.succ_add_sub_one, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, Fintype.card_fin] at bound
  exact bound

end Theory.SubstringTrie
