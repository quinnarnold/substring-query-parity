module
public import Theory.SubstringCrux

/-!
# Covers by path and interval monomials

Only settings satisfying the predicate ok need to be represented. An
index can stand for many witnesses if the monomial selected from any
one of them is sound and is enabled on the entire index class.
-/

@[expose] public section
noncomputable section
namespace Theory.SubstringCover

open Finset SubstringCrux
open scoped Classical

variable {X E V : Type}

def Cover (net : X → E → Bool) (src : E → V) (dst : E → Option V) (addr : ℕ → V)
    (N : ℕ) (ok : X → Prop) (b k : ℕ) (P : X → Prop) : Prop :=
  ∃ A : Finset (E → ℕ), A.card ≤ b ∧ (∀ α ∈ A, Pieces src dst addr N k α) ∧
    ∀ s, ok s → (P s ↔ ∃ α ∈ A, Enabled (net s) α)

theorem enabled_add {x : E → Bool} {α β : E → ℕ} :
    Enabled x (α+β) ↔ Enabled x α ∧ Enabled x β := by
  simp only [Enabled,Pi.add_apply]
  constructor
  · exact fun h => ⟨fun i hi => h i (by omega),fun i hi => h i (by omega)⟩
  · rintro ⟨h,g⟩ i hi
    by_cases e : α i = 0
    · exact g i (by omega)
    · exact h i e

theorem enabled_sum {I : Type} {x : E → Bool} {p : I → E → ℕ} {T : Finset I} :
    Enabled x (∑ t ∈ T, p t) ↔ ∀ t ∈ T, Enabled x (p t) := by
  induction T using Finset.induction_on with
  | empty => simp [Enabled]
  | @insert i T hi ih => rw [sum_insert hi,enabled_add,ih,forall_mem_insert]

namespace Cover

variable {net : X → E → Bool} {src : E → V} {dst : E → Option V} {addr : ℕ → V}
    {N b k b' k' : ℕ} {ok P Q : X → Prop}

theorem congr (h : Cover net src dst addr N ok b k P)
    (eq : ∀ s, ok s → (P s ↔ Q s)) : Cover net src dst addr N ok b k Q := by
  obtain ⟨A,ha,p,c⟩ := h
  exact ⟨A,ha,p,fun s hs => (eq s hs).symm.trans (c s hs)⟩

theorem weaken (h : Cover net src dst addr N ok b k P) (hb : b ≤ b') (hk : k ≤ k') :
    Cover net src dst addr N ok b' k' P := by
  obtain ⟨A,ha,p,c⟩ := h
  refine ⟨A,ha.trans hb,?_,c⟩
  intro α hα
  obtain ⟨l,u,v,e⟩ := p α hα
  exact ⟨l,u.trans hk,v,e⟩

theorem and (h : Cover net src dst addr N ok b k P)
    (g : Cover net src dst addr N ok b' k' Q) :
    Cover net src dst addr N ok (b*b') (k+k') (fun s => P s ∧ Q s) := by
  obtain ⟨A,ha,p,c⟩ := h
  obtain ⟨B,hb,q,e⟩ := g
  refine ⟨(A ×ˢ B).image (fun z => z.1 + z.2),?_,?_,?_⟩
  · apply card_image_le.trans
    rw [card_product]
    exact Nat.mul_le_mul ha hb
  · intro α hα
    obtain ⟨⟨u,v⟩,mem,rfl⟩ := mem_image.mp hα
    obtain ⟨hu,hv⟩ := mem_product.mp mem
    obtain ⟨l,hl,pl,el⟩ := p u hu
    obtain ⟨r,hr,pr,er⟩ := q v hv
    refine ⟨l ++ r,?_,?_,?_⟩
    · rw [List.length_append]
      exact Nat.add_le_add hl hr
    · intro x hx
      exact (List.mem_append.mp hx).elim (pl x) (pr x)
    · rw [List.sum_append,el,er]
  · intro s hs
    simp only [c s hs,e s hs]
    constructor
    · rintro ⟨⟨u,hu,eu⟩,⟨v,hv,ev⟩⟩
      exact ⟨u+v,mem_image.mpr ⟨(u,v),mem_product.mpr ⟨hu,hv⟩,rfl⟩,
        enabled_add.mpr ⟨eu,ev⟩⟩
    · rintro ⟨α,hα,pass⟩
      obtain ⟨⟨u,v⟩,mem,rfl⟩ := mem_image.mp hα
      obtain ⟨hu,hv⟩ := mem_product.mp mem
      obtain ⟨eu,ev⟩ := enabled_add.mp pass
      exact ⟨⟨u,hu,eu⟩,⟨v,hv,ev⟩⟩

theorem or (h : Cover net src dst addr N ok b k P)
    (g : Cover net src dst addr N ok b' k Q) :
    Cover net src dst addr N ok (b+b') k (fun s => P s ∨ Q s) := by
  obtain ⟨A,ha,p,c⟩ := h
  obtain ⟨B,hb,q,e⟩ := g
  refine ⟨A ∪ B,(card_union_le _ _).trans (Nat.add_le_add ha hb),
    fun α hα => (mem_union.mp hα).elim (p α) (q α),?_⟩
  intro s hs
  simp only [c s hs,e s hs]
  constructor
  · rintro (⟨u,hu,eu⟩ | ⟨v,hv,ev⟩)
    · exact ⟨u,mem_union_left _ hu,eu⟩
    · exact ⟨v,mem_union_right _ hv,ev⟩
  · rintro ⟨α,hα,pass⟩
    exact (mem_union.mp hα).imp (fun h => ⟨α,h,pass⟩) (fun h => ⟨α,h,pass⟩)

theorem constant (hb : 1 ≤ b) (fixed : ∀ s t, ok s → ok t → P s → P t) :
    Cover net src dst addr N ok b k P := by
  by_cases h : ∃ s, ok s ∧ P s
  · obtain ⟨s,hs,hp⟩ := h
    refine ⟨{0},by simpa using hb,?_,fun t ht => ?_⟩
    · intro α hα
      rw [mem_singleton.mp hα]
      exact ⟨[],by simp⟩
    · exact ⟨fun _ => ⟨0,mem_singleton_self _,by simp [Enabled]⟩,
        fun _ => fixed s t hs ht hp⟩
  · refine ⟨∅,by simp,by simp,fun s hs => ?_⟩
    simp [show ¬P s from fun hp => h ⟨s,hs,hp⟩]

/-- Use one representative per occupied index. No finiteness assumption
on the witnesses or the settings is needed. -/
theorem group {Y U : Type} [Fintype U] (Q : X → Y → Prop) (idx : X → Y → U)
    (hb : Fintype.card U ≤ b) (witness : ∀ s, ok s → (P s ↔ ∃ y, Q s y))
    (piece : ∀ s y, ok s → Q s y → ∃ α, Pieces src dst addr N k α ∧
      (∀ t, ok t → Enabled (net t) α → P t) ∧
      (∀ t z, ok t → Q t z → idx s y = idx t z → Enabled (net t) α)) :
    Cover net src dst addr N ok b k P := by
  let used (u : U) := ∃ s y, ok s ∧ Q s y ∧ idx s y = u
  have rep (u : Subtype used) : ∃ α, Pieces src dst addr N k α ∧
      (∀ t, ok t → Enabled (net t) α → P t) ∧
      (∀ t z, ok t → Q t z → u.val = idx t z → Enabled (net t) α) := by
    obtain ⟨s,y,hs,hq,e⟩ := u.property
    rw [← e]
    exact piece s y hs hq
  choose A desc using rep
  refine ⟨univ.image A,?_,?_,?_⟩
  · exact card_image_le.trans ((card_le_univ _).trans ((Fintype.card_subtype_le used).trans hb))
  · intro α hα
    obtain ⟨u,_,rfl⟩ := mem_image.mp hα
    exact (desc u).1
  · intro s hs
    constructor
    · intro hp
      obtain ⟨y,hy⟩ := (witness s hs).mp hp
      let u : Subtype used := ⟨idx s y,s,y,hs,hy,rfl⟩
      exact ⟨A u,mem_image_of_mem _ (mem_univ _),(desc u).2.2 s y hs hy rfl⟩
    · rintro ⟨α,hα,pass⟩
      obtain ⟨u,_,rfl⟩ := mem_image.mp hα
      exact (desc u).2.1 s hs pass

end Cover
end Theory.SubstringCover
end
end
