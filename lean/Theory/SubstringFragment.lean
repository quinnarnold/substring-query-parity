module
public import Theory.SubstringLayout

/-!
# Single-record fragment covers

A matching record supplies a completion of the letters cut by the
fragment. One path suffices for each choice of those letters. If the
fragment reaches a record boundary, only one cut remains. On a terminal
fiber the exposed bits then determine the address whenever an
intermediate field is visible.
-/

@[expose] public section
noncomputable section
namespace Theory.SubstringFragment

open SubstringLayout SubstringWindows SubstringWalsh SubstringRead SubstringPayload
  SubstringTraces SubstringCover SubstringCrux

variable {h m r k M G : ℕ}

private theorem indexed (l : Layout h m r k M G) (g : Endpoints h m)
    (s : Cfg h m r) (x : Wire h m) {p e a d b : ℕ}
    (cut : Clip h (m+1) r k p e a d) {U : Type} [Fintype U]
    (idx : (ℕ → W h) → U) (card : Fintype.card U ≤ b)
    (left : ∀ u v, idx u = idx v → 0 < p → u a = v a)
    (right : ∀ u v, idx u = idx v → e < width h (m+1) r k → u (d-1) = v (d-1)) :
    l.Budget g b 1 (fun t => ∃ y, Agree (m+1) r k p e (tape s x) (tape t y)) := by
  apply Cover.group (fun t y => Agree (m+1) r k p e (tape s x) (tape t y))
    (fun t y => idx (tape t y)) card (fun _ _ => Iff.rfl)
  intro t y _ hit
  have bound : d ≤ r*(m+1)+(m+1) := by rw [← Nat.succ_mul]; exact cut.bound
  obtain ⟨u,v,α,walk,matchPath⟩ := SubstringTraces.path t y cut.le bound
  refine ⟨α,?_,?_,?_⟩
  · refine ⟨[α],le_rfl,?_,by simp⟩
    intro β hβ
    rw [List.mem_singleton.mp hβ]
    exact Or.inl ⟨u,v,walk⟩
  · intro t' _ pass
    obtain ⟨y',read⟩ := (matchPath t').mp pass
    exact ⟨y',hit.trans (cut.replay read)⟩
  · intro t' y' _ hit' eq
    refine (matchPath t').mpr ⟨y',?_⟩
    exact cut.read (hit.symm.trans hit') (fun _ => left _ _ eq) (fun _ => right _ _ eq)

/-- With a free address we may have to specify both boundary letters. -/
theorem any (l : Layout h m r k M G) (g : Endpoints h m)
    (s : Cfg h m r) (x : Wire h m) (hs : fiber r g s) {p e : ℕ} (hpe : p ≤ e) :
    l.Budget g ((2^h)^2) 1 (fun t => ∃ y, Agree (m+1) r k p e (tape s x) (tape t y)) := by
  unfold fiber at hs
  rw [← hs]
  obtain ⟨a,d,cut⟩ := clip h (m+1) r k l.hh hpe
  exact indexed l _ s x cut (fun u => (u a,u (d-1)))
    (by rw [Fintype.card_prod,card_W,pow_two])
    (fun _ _ eq _ => congrArg Prod.fst eq) (fun _ _ eq _ => congrArg Prod.snd eq)

/-- At a record boundary, matching the prescribed address costs at most
one cut letter, even if the fragment contains no intermediate data. -/
theorem fixed (l : Layout h m r k M G) (g : Endpoints h m)
    (s : Cfg h m r) (x : Wire h m) (hs : fiber r g s) {p e : ℕ} (hpe : p ≤ e)
    (side : p = 0 ∨ width h (m+1) r k ≤ e) :
    l.Budget g (2^h) 1 (fun t => Agree (m+1) r k p e (tape s x) (tape t x)) := by
  by_cases vis : Visible h (m+1) r k p e
  · obtain ⟨a,d,cut⟩ := clip h (m+1) r k l.hh hpe
    let idx (u : ℕ → W h) := if p = 0 then u (d-1) else u a
    have left (u v) (eq : idx u = idx v) (pos : 0 < p) : u a = v a := by
      simpa only [idx,ite_eq_right pos.ne'] using eq
    have right (u v) (eq : idx u = idx v) (short : e < width h (m+1) r k) :
        u (d-1) = v (d-1) := by
      have z := side.resolve_right short.not_ge
      simpa only [idx,ite_eq_left z] using eq
    apply (indexed l g s x cut idx (card_W h).le left right).congr
    intro t ht
    constructor
    · rintro ⟨y,hit⟩
      rwa [SubstringRead.address l.hh hs ht vis side hit] at hit
    · exact fun hit => ⟨x,hit⟩
  · apply Cover.constant (Nat.one_le_two_pow)
    exact fun _ _ _ ht _ => SubstringRead.fixed l.hh hs ht vis

end Theory.SubstringFragment
end
end
