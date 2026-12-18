module
public import Theory.SubstringAbsolute
public import Theory.SubstringInternal
public import Theory.SubstringSites
public import Theory.SubstringCrossing

/-!
# All starts of a short circular question
-/

@[expose] public section
noncomputable section
namespace Theory.SubstringCases

open SubstringLayout SubstringPayload SubstringRead SubstringPlacement SubstringCover
open SubstringSites SubstringFrames

variable {h m r k M G : ℕ}
variable (l : Layout h m r k M G) (g : Endpoints h m) (w : List Bool)
local notation "R" => width h (m+1) r k
local notation "L" => (G+M*R)
local notation "J" => ((2^h)^2)

/-- A family of placements with a unique start either has no matches,
or has exactly the test for that absolute start. -/
theorem anchored (range : ℕ → Prop)
    (span : ∀ s a, l.See w s a → range a → Span l a w.length)
    (uniq : ∀ s t a b, l.See w s a → l.See w t b → range a → range b → a=b) :
    l.Budget g J 3 (fun s => ∃ a, l.See w s a ∧ range a) := by
  by_cases ex : ∃ s a, l.See w s a ∧ range a
  swap
  · exact Cover.constant (Nat.succ_le_iff.mpr (by positivity))
      fun s _ _ _ hs => (ex ⟨s,hs⟩).elim
  obtain ⟨s,a,one,ha⟩ := ex
  apply Cover.congr (SubstringAbsolute.at_start l g w a (span s a one ha))
  intro t _
  refine ⟨fun h => ⟨a,h,ha⟩,?_⟩
  rintro ⟨b,two,hb⟩
  rwa [uniq s t a b one two ha hb]

/-- Retaining a fixed phase is equivalent to trying that offset in
each record when the whole question is contained in a record. -/
private theorem phase_iff {p : ℕ} (nonempty : 0 < w.length)
    (fit : p+w.length ≤ R) (t : Cfg h m r) :
    (∃ j < M, l.See w t (origin l j+p)) ↔
      ∃ b, l.See w t b ∧ Pure l b w.length ∧ Phase h m r k G b = p := by
  have pos := Nat.mul_pos (Nat.succ_pos r) (field_pos h (m+1) k)
  change 0 < R at pos
  constructor
  · rintro ⟨j,hj,seen⟩
    have bounds := first_bounds R G hj
    refine ⟨_,seen,⟨?_,?_⟩,?_⟩
    · unfold origin
      omega
    · unfold origin
      omega
    · unfold Phase origin
      rw [first _ _ hj, show j*R+G+p-G=j*R+p by omega, Nat.mul_comm j R,
        Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  rintro ⟨b,seen,⟨lo,hi⟩,rfl⟩
  have div := Nat.mod_add_div (b-G) R
  refine ⟨(b-G)/R,(Nat.div_lt_iff_lt_mul pos).mpr (by omega),?_⟩
  have hj : (b-G)/R < M := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
  unfold Phase origin
  rw [first _ _ hj,Nat.mul_comm ((b-G)/R) R]
  convert seen using 1
  omega

/-- In the list between the two gaps, all occurrences have a common
phase. If the placement crosses a boundary and has variable data,
one witness suffices to pin its start on the whole class. -/
theorem regular (mark : ∃ j ≤ r, Marked k j w) :
    l.Budget g J 3 (fun t => ∃ b, l.See w t b ∧ Pure l b w.length) := by
  have pos : 0 < w.length := by
    obtain ⟨j,_,i,le,_⟩ := mark
    omega
  by_cases ex : ∃ s, fiber r g s ∧ ∃ a, l.See w s a ∧ Pure l a w.length
  swap
  · exact Cover.constant (Nat.succ_le_iff.mpr (by positivity))
      fun s _ hs _ h => (ex ⟨s,hs,h⟩).elim
  obtain ⟨s,hs,a,one,pa⟩ := ex
  have phase (t : Cfg h m r) (b) (two : l.See w t b) (pb : Pure l b w.length) :
      Phase h m r k G a = Phase h m r k G b :=
    pure_phase mark one two pa.1 pb.1 pa.2 pb.2
  rcases le_or_gt (Phase h m r k G a + w.length) R with fit|cross
  · have H := SubstringInternal.internal l g w pos _ fit
    apply Cover.congr (H.weaken le_rfl (by decide : 1 ≤ 3))
    intro t _
    rw [phase_iff l w pos fit]
    constructor
    · rintro ⟨b,seen,pb,_⟩
      exact ⟨b,seen,pb⟩
    rintro ⟨b,seen,pb⟩
    exact ⟨b,seen,pb,(phase t b seen pb).symm⟩
  by_cases vis : ∃ j < 2*M, Varies l a w.length j
  · apply Cover.congr (SubstringAbsolute.at_start l g w a (SubstringCrossing.span l pa cross))
    intro t ht
    refine ⟨fun seen => ⟨a,seen,pa⟩, ?_⟩
    rintro ⟨b,two,pb⟩
    rwa [SubstringCrossing.anchor one two pa pb (phase t b two pb) cross hs ht vis]
  push Not at vis
  exact Cover.constant (Nat.succ_le_iff.mpr (by positivity))
    fun _ _ _ ht _ => ⟨a,SubstringInternal.public_only hs ht one vis,pa⟩

/-- Union of the regular family, the starts in the gap and the ends
in the gap. A visible reserved marker collapses everything to one
start. With no complete marker the answer is a constant. -/
theorem short : l.Budget g (3*(2^h)^2) 3 (l.Active w) := by
  by_cases res : Marked k (r+1) w
  · have one := anchored l g w (fun _ => True)
      (fun _ _ seen _ => reserved_noInside res seen)
      (fun _ _ _ _ one two _ _ => reserved_unique res one two)
    apply Cover.weaken (one.congr (Q := l.Active w) (fun _ _ => by simp [Layout.Active]))
      (by omega) le_rfl
  by_cases mark : ∃ j ≤ r, Marked k j w
  swap
  · have none := SubstringInternal.unseen l g w (fun _ _ seen t ht j hj lo hi =>
      mark ⟨j,hj,complete seen t ht j hj lo hi⟩)
    exact none.weaken (Nat.succ_le_iff.mpr (by positivity)) (by decide)
  have left := anchored l g w (fun a => a < G)
    (fun _ _ seen before => noInside seen (Or.inl before))
    (fun _ _ _ _ one two => gap_unique mark one two)
  have right := anchored l g w (fun a => L < a+w.length)
    (fun _ _ seen after => noInside seen (Or.inr after))
    (fun _ _ _ _ one two => seam_unique res mark one two)
  have all := ((regular l g w mark).or left).or right
  rw [show J+J+J=3*J by ring] at all
  apply Cover.congr all
  intro t _
  constructor
  · rintro ((⟨a,h,_⟩|⟨a,h,_⟩)|⟨a,h,_⟩) <;> exact ⟨a,h⟩
  rintro ⟨a,hit⟩
  rcases lt_or_ge a G with before|first
  · exact Or.inl (Or.inr ⟨a,hit,before⟩)
  rcases lt_or_ge L (a+w.length) with after|last
  · exact Or.inr ⟨a,hit,after⟩
  exact Or.inl (Or.inl ⟨a,hit,first,last⟩)

end Theory.SubstringCases
end
end
