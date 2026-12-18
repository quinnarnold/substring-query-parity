module
public import Theory.SubstringLayout

/-!
# Comparing two placements on the doubled list
-/

@[expose] public section
noncomputable section
namespace Theory.SubstringPlacement

open SubstringLayout SubstringPayload SubstringWindows SubstringRead SubstringFrames
open SubstringBook SubstringWalsh

variable {h m r k M G a b n t u : ℕ} {w : List Bool}
variable {l : Layout h m r k M G} {s s' : Cfg h m r}

abbrev origin (_l : Layout h m r k M G) (t : ℕ) :=
  start M (width h (m+1) r k) G t

def Part (l : Layout h m r k M G) (a n t : ℕ) (x y : ℕ → W h) :=
  Agree (m+1) r k (a-origin l t) (a+n-origin l t) x y

def Varies (l : Layout h m r k M G) (a n t : ℕ) :=
  Visible h (m+1) r k (a-origin l t) (a+n-origin l t)

def Span (l : Layout h m r k M G) (a n : ℕ) :=
  ∀ t, t<2*M → origin l t ≤ a → a+n ≤ origin l t + width h (m+1) r k → False

def Pure (_l : Layout h m r k M G) (a n : ℕ) :=
  G ≤ a ∧ a+n ≤ G+M*width h (m+1) r k

def Phase (h m r k G a : ℕ) := (a-G)%width h (m+1) r k

theorem compare (one : l.See w s a) (two : l.See w s' b) (ht : t < 2*M) (hu : u < 2*M)
    (align : a+origin l u = b+origin l t) :
    Part l a w.length t (l.data s (t%M)) (l.data s' (u%M)) := by
  apply (SubstringSpelling.iff_agree l.hh (Nat.succ_pos _) l.hk).mp
  intro i hi lo top
  let j := origin l t + i - a
  have bound : j < w.length := by unfold j; omega
  have eq := (one.2 j bound).trans (two.2 j bound).symm
  rw [show a+j = origin l t+i by unfold j; omega,
    show b+j = origin l u+i by unfold j; omega] at eq
  exact (record_get (X := l.data s) l.hk l.hg ht hi).symm.trans
    (eq.trans (record_get (X := l.data s') l.hk l.hg hu hi))

theorem same (one : l.See w s a) :
    l.See w s' a ↔ ∀ t, t < 2*M →
      Part l a w.length t (l.data s (t%M)) (l.data s' (t%M)) := by
  refine ⟨fun two t ht => SubstringPlacement.compare one two ht ht rfl, ?_⟩
  intro all
  refine ⟨one.1,fun j hj => ?_⟩
  rw [← one.2 j hj]
  by_cases has : ∃ t, t < 2*M ∧ origin l t ≤ a+j ∧ a+j < origin l t + width h (m+1) r k
  · obtain ⟨t,ht,lo,hi⟩ := has
    let i := a+j-origin l t
    have lt : i < width h (m+1) r k := by unfold i; omega
    have eq := (SubstringSpelling.iff_agree l.hh (Nat.succ_pos _) l.hk).mpr (all t ht)
      i lt (by unfold i; omega) (by unfold i; omega)
    rw [show a+j=origin l t+i by unfold i; omega]
    exact (record_get (X := l.data s') l.hk l.hg ht lt).trans
      (eq.symm.trans (record_get (X := l.data s) l.hk l.hg ht lt).symm)
  · exact outside l.hk l.hg (fun t ht lo hi => has ⟨t,ht,lo,hi⟩)

theorem inside (one : l.See w s a) (hw : 0 < w.length) (ht : t < 2*M)
    (left : origin l t ≤ a) (right : a+w.length ≤ origin l t + width h (m+1) r k)
    (hu : u < M) :
    l.See w s' (origin l u + (a-origin l t)) ↔
      Part l a w.length t (l.data s (t%M)) (l.data s' u) := by
  have h2 : u < 2*M := by omega
  have mod := Nat.mod_eq_of_lt hu
  constructor
  · intro two
    have h := SubstringPlacement.compare one two ht h2 (by omega)
    rwa [mod] at h
  intro part
  refine ⟨?_,fun i hi => ?_⟩
  · have bound : origin l u + width h (m+1) r k ≤ M*width h (m+1) r k+G :=
      (first_bounds _ _ hu).2
    omega
  let j := a-origin l t+i
  have lt : j < width h (m+1) r k := by unfold j; omega
  have eq := (SubstringSpelling.iff_agree l.hh (Nat.succ_pos _) l.hk).mpr part
    j lt (by unfold j; omega) (by unfold j; omega)
  rw [← one.2 i hi, show a+i=origin l t+j by unfold j; omega,Nat.add_assoc]
  have got := record_get (X := l.data s') l.hk l.hg h2 lt
  rw [mod] at got
  exact got.trans (eq.symm.trans (record_get (X := l.data s) l.hk l.hg ht lt).symm)

end Theory.SubstringPlacement
end
end
