module
public import Theory.SubstringRecovery
public import Theory.SubstringPositions
public import Theory.SubstringCover

/-!
# The doubled record layout and its query specification
-/

@[expose] public section
noncomputable section
namespace Theory.SubstringLayout

open SubstringBook SubstringPayload SubstringWindows SubstringRead SubstringTraces
open SubstringCover

/-- The gap precedes the records. This is the rotation beginning at
the reserved marker, before the final parity-dependent offset. -/
structure Layout (h m r k M G : ℕ) where
  hh : 0 < h
  hr : 0 < r
  hk : 2 ≤ k
  cap : r+2 ≤ 2^(k-1)
  hM : 0 < M
  hg : 2*k+2 ≤ G
  A : ℕ → Wire h m
  inj : ∀ t u, t < M → u < M → A t = A u → t = u
  sur : ∀ u, ∃ t < M, A t = u

variable {h m r k M G : ℕ}

namespace Layout

variable (l : Layout h m r k M G)

include l in
theorem stages : 0 < r*(m+1) := Nat.mul_pos l.hr (Nat.succ_pos _)

def addr (t : ℕ) : Vertex h m (r*(m+1)) := (⟨0,l.stages⟩,l.A (t%M))

def data (s : Cfg h m r) (t : ℕ) := tape s (l.A t)

def period (s : Cfg h m r) := book (m+1) r k M G (l.data s)

def line (s : Cfg h m r) := double (m+1) r k M G (l.data s)

def See (w : List Bool) (s : Cfg h m r) (a : ℕ) : Prop :=
  a < G+M*width h (m+1) r k ∧ ∀ i, i < w.length → (l.line s)[a+i]? = w[i]?

def Active (w : List Bool) (s : Cfg h m r) := ∃ a, l.See w s a

abbrev Budget (g : Endpoints h m) (b j : ℕ) (P : Cfg h m r → Prop) :=
  Cover net src dst l.addr (2*M) (fiber r g) b j P

theorem length (s : Cfg h m r) :
    (l.period s).length = G+M*width h (m+1) r k := book_length l.hk l.hg _ _ _ _

theorem cut (s : Cfg h m r) : SubstringRotation.PublicCut (l.period s) :=
  public_cut l.hk _ _ _ _ _

end Layout

end Theory.SubstringLayout
end
end
