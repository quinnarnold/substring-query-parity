module
public import Theory.SubstringPlacement
public import Theory.SubstringFragment

/-!
# Inside one record and questions without a full marker

A fixed internal offset can be tested by one path per pair of cut letters.
With no complete marker, a visible intermediate field can be copied
into a different record at the same offset. Otherwise the same placement
works throughout the terminal fiber.
-/

@[expose] public section
noncomputable section
namespace Theory.SubstringInternal

open SubstringLayout SubstringPayload SubstringPlacement SubstringRead
open SubstringWindows SubstringCover

variable {h m r k M G a : ℕ}

/-- Use one witness in the fiber to specify the exposed raw bits.
The address itself remains free. -/
theorem internal (l : Layout h m r k M G) (g : Endpoints h m) (w : List Bool)
    (hw : 0 < w.length) (p : ℕ) (fit : p + w.length ≤ width h (m+1) r k) :
    l.Budget g ((2^h)^2) 1 (fun s => ∃ t < M, l.See w s (origin l t+p)) := by
  by_cases ex : ∃ s, fiber r g s ∧ ∃ t < M, l.See w s (origin l t+p)
  · obtain ⟨s,hs,t,ht,one⟩ := ex
    have ht' : t < 2*M := by omega
    have cut : origin l t+p-origin l t ≤ origin l t+p+w.length-origin l t := by omega
    apply (SubstringFragment.any l g s (l.A (t%M)) hs cut).congr
    intro s' _
    constructor
    · rintro ⟨v,hit⟩
      obtain ⟨u,hu,eq⟩ := l.sur v
      refine ⟨u,hu,?_⟩
      have shifted := inside (s' := s') one hw ht' (by omega) (by omega) hu
      rw [Nat.add_sub_cancel_left] at shifted
      apply shifted.mpr
      unfold SubstringPlacement.Part Layout.data
      rwa [eq]
    · rintro ⟨u,hu,two⟩
      exact ⟨l.A (u%M),SubstringPlacement.compare one two ht' (by omega : u < 2*M)
        (by omega)⟩
  · apply Cover.constant (Nat.pow_pos (Nat.pow_pos Nat.two_pos))
    exact fun s _ hs _ hit => (ex ⟨s,hs,hit⟩).elim

/-- No intermediate data bit is observed in any touched record. -/
theorem public_only {l : Layout h m r k M G} {g : Endpoints h m} {w : List Bool}
    {s s' : Cfg h m r} (hs : fiber r g s) (hs' : fiber r g s') (one : l.See w s a)
    (outside : ∀ t, t < 2*M → ¬Varies l a w.length t) : l.See w s' a := by
  apply (same one).mpr
  intro t ht
  exact SubstringRead.fixed l.hh hs hs' (outside t ht)

/-- When there is no complete ordinary marker, copying a variable field
always gives a placement in the first list of records. Public placements
remain where they are. This allows restrictions on starts outside that list. -/
theorem unseen_where (l : Layout h m r k M G) (g : Endpoints h m) (w : List Bool)
    (keep : ℕ → Prop) (allow : ∀ a, Pure l a w.length → keep a)
    (miss : ∀ s a, l.See w s a → ∀ t, t < 2*M → ∀ j, j ≤ r →
      a ≤ origin l t + j*field h (m+1) k →
      origin l t + j*field h (m+1) k + (2*k+2) ≤ a+w.length → False) :
    l.Budget g 1 1 (fun s => ∃ a, l.See w s a ∧ keep a) := by
  apply Cover.constant le_rfl
  rintro s s' hs hs' ⟨a,one,ha⟩
  by_cases found : ∃ t, t < 2*M ∧ Varies l a w.length t
  · obtain ⟨t,ht,vis⟩ := found
    have hw : 0 < w.length := by
      obtain ⟨i,⟨_,lo,hi⟩,_,_⟩ := vis
      omega
    have localMiss : ∀ j, j ≤ r → a-origin l t ≤ j*field h (m+1) k →
        j*field h (m+1) k+(2*k+2) ≤ a+w.length-origin l t → False := by
      intro j hj lo hi
      exact miss s a one t ht j hj (by omega) (by omega)
    obtain ⟨left,right,copy⟩ := SubstringSpelling.no_marker l.hh vis localMiss
    obtain ⟨v,hit⟩ := copy s s' (l.A (t%M))
    obtain ⟨u,hu,eq⟩ := l.sur v
    refine ⟨_, (inside one hw ht (by omega) (by omega) hu).mpr ?_, allow _ ?_⟩
    · unfold SubstringPlacement.Part Layout.data
      rwa [eq]
    · have bounds := SubstringFrames.first_bounds (width h (m+1) r k) G hu
      unfold SubstringPlacement.Pure
      unfold origin at left right ⊢
      omega
  · exact ⟨a, public_only hs hs' one (fun t ht vis => found ⟨t,ht,vis⟩),ha⟩

/-- A question with no fully visible field marker has a constant
answer on the fiber. The absence hypothesis ranges over actual matches. -/
theorem unseen (l : Layout h m r k M G) (g : Endpoints h m) (w : List Bool)
    (miss : ∀ s a, l.See w s a → ∀ t, t < 2*M → ∀ j, j ≤ r →
      a ≤ origin l t + j*field h (m+1) k →
      origin l t + j*field h (m+1) k + (2*k+2) ≤ a+w.length → False) :
    l.Budget g 1 1 (l.Active w) :=
  (unseen_where l g w (fun _ => True) (fun _ _ => trivial) miss).congr
    (fun _ _ => by simp [Layout.Active])

end Theory.SubstringInternal
end
end
