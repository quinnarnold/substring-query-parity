module
public import Theory.SubstringPlacement
public import Theory.SubstringFragment

/-!
# Absolute starts in the unrolled period

An interval of complete records has a single formula. Each strict
cut costs at most one more path with q possible spellings.
-/

@[expose] public section
noncomputable section
namespace Theory.SubstringAbsolute

open Finset SubstringLayout SubstringPayload SubstringWindows SubstringRead SubstringFrames
open SubstringTraces SubstringCrux SubstringPlacement SubstringCover

variable {h m r k M G a n b d : ℕ}
variable {l : Layout h m r k M G} {s : Cfg h m r}
variable {g : Endpoints h m} {w : List Bool}
local notation "R" => width h (m+1) r k

def test (l : Layout h m r k M G) (a n : ℕ) (s : Cfg h m r) (j : ℕ) (t : Cfg h m r) :=
  Part l a n j (l.data s (j%M)) (l.data t (j%M))

/-- One complete interval, even when it crosses the seam of the
address list. Every full path includes its starting address. -/
theorem interval (l : Layout h m r k M G) (g : Endpoints h m) (s : Cfg h m r)
    (lo : b ≤ d) (hi : d ≤ 2*M)
    (whole : ∀ j ∈ Ico b d, a ≤ origin l j ∧ origin l j + R ≤ a+n) :
    l.Budget g 1 1 (fun t => ∀ j ∈ Ico b d, test l a n s j t) := by
  classical
  choose p paths agree using fun j => full_fixed s (l.A (j%M)) l.stages
  let α := ∑ j ∈ Ico b d, p j
  have fee : Piece src dst l.addr (2*M) α :=
    Or.inr ⟨b,d,p,lo,hi,fun j _ => paths j,rfl⟩
  refine ⟨{α},by simp,?_,?_⟩
  · intro β hb
    rw [mem_singleton.mp hb]
    exact ⟨[α],le_rfl,by simpa using fee,by simp⟩
  intro t _
  simp only [mem_singleton, exists_eq_left, α, enabled_sum]
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  obtain ⟨left,right⟩ := whole j hj
  rw [agree]
  unfold test SubstringPlacement.Part
  rw [Nat.sub_eq_zero_of_le left, SubstringRead.full l.hh (by omega : R ≤ a+n-origin l j),
    Nat.succ_mul]
  rfl

theorem end_piece (l : Layout h m r k M G) (hs : fiber r g s) (side : Option ℕ)
    (border : ∀ j, side = some j → a ≤ origin l j ∨ origin l j + R ≤ a+n) :
    l.Budget g (2^h) 1 (fun t => ∀ j, side = some j → test l a n s j t) := by
  cases side with
  | none => exact Cover.constant (Nat.succ_le_iff.mpr (by positivity)) (fun _ _ _ _ _ _ he => nomatch he)
  | some j =>
    have ext : a-origin l j = 0 ∨ R ≤ a+n-origin l j := by
      have := border j rfl
      omega
    apply Cover.congr (SubstringFragment.fixed l g s (l.A (j%M)) hs (by omega) ext)
    intro t _
    exact ⟨fun ht u eq => (Option.some.inj eq) ▸ ht,fun h => h j rfl⟩

theorem at_start (l : Layout h m r k M G) (g : Endpoints h m)
    (w : List Bool) (a : ℕ) (span : Span l a w.length) :
    l.Budget g ((2^h)^2) 3 (fun t => l.See w t a) := by
  by_cases seen : ∃ s, fiber r g s ∧ l.See w s a
  swap
  · exact Cover.constant (Nat.succ_le_iff.mpr (by positivity)) fun _ _ hs _ h => (seen ⟨_,hs,h⟩).elim
  obtain ⟨s,hs,one⟩ := seen
  have pos : 0 < R := Nat.mul_pos (Nat.succ_pos _) (field_pos _ _ _)
  obtain ⟨b,d,left,right,lo,hi,whole,lt,rt,ex⟩ :=
    decompose l.hM pos (Nat.le_add_right a w.length) span
  have core := interval (a := a) (n := w.length) l g s lo hi whole
  have lc := end_piece (a := a) (n := w.length) l hs left
    (fun j hj => Or.inr (lt j hj).2.2.2)
  have rc := end_piece (a := a) (n := w.length) l hs right
    (fun j hj => Or.inl (rt j hj).2.1)
  have comb := (core.and lc).and rc
  rw [one_mul,← pow_two] at comb
  apply Cover.congr comb
  intro t _
  rw [SubstringPlacement.same one]
  constructor
  · rintro ⟨⟨full,suffix⟩,initial⟩ j hj i hit
    have endpos := loc_lt_width k hit.1
    have left' : a < origin l j + R := by
      have h := hit.2.1
      omega
    have right' : origin l j < a+w.length := by
      have h := hit.2.2
      omega
    rcases ex j hj left' right' with h|h|h
    · exact suffix j h i hit
    · exact initial j h i hit
    · exact full j h i hit
  intro h
  refine ⟨⟨fun j hj => h j ?_,fun j hj => h j (lt j hj).1⟩,
    fun j hj => h j (rt j hj).1⟩
  exact (mem_Ico.mp hj).2.trans_le hi

end Theory.SubstringAbsolute
end
end
