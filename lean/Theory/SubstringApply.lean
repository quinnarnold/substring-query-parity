module
public import Theory.SubstringLayout
public import Theory.SubstringReduction

/-!
# From short circular tests to the linear binary oracle

Enumerate every input wire once and place all slack in the gap.
The two possible cuts give the two parity values. A short linear
question sees exactly the circular placements considered in the
layout. A long question identifies the whole switch setting.
-/

@[expose] public section
noncomputable section
namespace Theory.SubstringApply

open SubstringLayout SubstringRead SubstringPayload SubstringRotation
open SubstringWalsh SubstringWindows SubstringParity

variable {h m r k M G L e n : ℕ}

def vector (x : List Bool) (len : x.length = n) : Fin n → Bool :=
  fun i => x.get (Fin.cast len.symm i)

private theorem vector_odd (x : List Bool) (len : x.length = n) :
    odd (vector x len) = odd x.get := by
  subst n
  rfl

theorem vector_matches (x : List Bool) (len : x.length = n) (w : Question n) :
    oracle (vector x len) w = true ↔ Matches x (List.ofFn w.2) := by
  subst n
  exact oracle_matches x w

/-- In the doubled text, one can always choose the start in the first
copy, even for a question occurring in the final extra bits. -/
private theorem active (l : Layout h m r k M G) (s : Cfg h m r) (w : List Bool)
    (e : ℕ) (c : Bool) (hw : w.length < G+M*width h (m+1) r k) :
    Matches (output (l.period s) e c) w ↔ l.Active w s := by
  let p := l.period s
  have small : w.length < p.length := hw.trans_eq (l.length s).symm
  constructor
  · intro seen
    obtain ⟨_,⟨j,rfl⟩,pre⟩ := (circular e c small.le).mp seen
    let a := j % p.length
    have ha : a < p.length := Nat.mod_lt _ (Nat.zero_lt_of_lt small)
    have head : p.rotate j <+: (p ++ p).drop a := by
      rw [List.rotate_eq_drop_append_take_mod, List.drop_append_of_le_length ha.le]
      exact ⟨p.drop a, by rw [List.append_assoc, List.take_append_drop]⟩
    refine ⟨a,ha.trans_eq (l.length s),?_⟩
    intro i hi
    have hit := List.prefix_iff_getElem?.mp (pre.trans head) i hi
    rw [List.getElem?_drop] at hit
    rw [List.getElem?_eq_getElem hi]
    exact hit
  · rintro ⟨a,ha,ok⟩
    apply (SubstringRotation.short e c small.le).mpr
    rw [Matches, List.infix_iff_getElem?]
    refine ⟨a,by rw [List.length_append,l.length]; omega,?_⟩
    intro i hi
    rw [Nat.add_comm, ← List.getElem?_eq_getElem hi]
    exact ok i hi

theorem count : Fintype.card (Wire h m) = (2^h)^(m+1) := by
  have tail : Fintype.card (Fin m → W h) = (2^h)^m := by
    rw [Fintype.card_fun, Fintype.card_fin, card_W]
  rw [Fintype.card_prod, tail, card_W, pow_succ, Nat.mul_comm]

/-- A fixed enumeration independent of the setting. -/
def make (hh : 0 < h) (hr : 0 < r) (hk : 2 ≤ k) (cap : r+2 ≤ 2^(k-1))
    (hg : 2*k+2 ≤ G) : Layout h m r k ((2^h)^(m+1)) G := by
  let M := (2^h)^(m+1)
  have pos : 0 < M := Nat.pow_pos (Nat.pow_pos (by decide))
  let A : Fin M ≃ Wire h m := (Fintype.equivFinOfCardEq count).symm
  refine ⟨hh, hr, hk, cap, pos, hg, fun t => A ⟨t%M, Nat.mod_lt t pos⟩, ?_, ?_⟩
  · intro t u ht hu eq
    have mod : t%M = u%M := congrArg Fin.val (A.injective eq)
    exact (Nat.mod_eq_of_lt ht).symm.trans (mod.trans (Nat.mod_eq_of_lt hu))
  · intro u
    obtain ⟨t,rfl⟩ := A.surjective u
    exact ⟨t.val,t.isLt,congrArg A (Fin.ext (Nat.mod_eq_of_lt t.isLt))⟩

/-- From any layout of the right dimensions the short-query cover
completes the representation at the given length. -/
private theorem realize (l : Layout h m r k ((2^h)^(m+1)) G)
    (size : G+(2^h)^(m+1)*width h (m+1) r k = L) (he : e = 1 ∨ e = 2)
    (cover : ∀ (g : Endpoints h m) (w : List Bool),
      w.length < G+(2^h)^(m+1)*width h (m+1) r k →
        l.Budget g (3*(2^h)^2) 3 (l.Active w)) :
    SubstringReduction.Realize h m r k L e := by
  have len (s : Cfg h m r) (c : Bool) : (output (l.period s) e c).length = 2*L+e := by
    rw [length_output (l.cut s) he c, l.length, size]
  let x (s : Cfg h m r) (c : Bool) := vector (output (l.period s) e c) (len s c)
  have hit (s : Cfg h m r) (c : Bool) (w : Question (2*L+e)) :
      oracle (x s c) w = true ↔ Matches (output (l.period s) e c) (List.ofFn w.2) :=
    vector_matches _ _ _
  have read (s : Cfg h m r) (c : Bool) (w : Question (2*L+e)) (hw : w.1.val < L) :
      oracle (x s c) w = true ↔ l.Active (List.ofFn w.2) s :=
    (hit s c w).trans (active l s _ e c (by rwa [List.length_ofFn,size]))
  refine ⟨l.addr, x, ?_, ?_, ?_, ?_⟩
  · intro s c
    unfold x
    rw [vector_odd, odd_output (l.cut s) he c]
  · intro s w hw
    exact Bool.eq_iff_iff.mpr ((read s false w hw).trans (read s true w hw).symm)
  · intro s t c c' w hw hs ht
    exact SubstringRecovery.unique (e := e) l.hh l.hk l.cap l.hg l.A l.sur
      s t c c' (List.ofFn w.2) (by rwa [List.length_ofFn,size])
      ((hit s c w).mp hs) ((hit t c' w).mp ht)
  · intro g w hw
    obtain ⟨A,small,cost,ok⟩ := cover g (List.ofFn w.2) (by rwa [List.length_ofFn,size])
    exact ⟨A,small,cost,fun s hs => (read s false w hw).trans (ok s hs)⟩

/-- A cover of the short circular tests supplies every hypothesis of the
degree reduction. This includes the empty word and treats length exactly
one period as a long question. -/
theorem representation (short : ∀ {h m r k M G : ℕ} (l : Layout h m r k M G)
    (g : Endpoints h m) (w : List Bool), w.length < G+M*width h (m+1) r k →
    l.Budget g (3*(2^h)^2) 3 (l.Active w)) : SubstringReduction.Representation := by
  intro h m r k L e hh hr hk cap he fit
  let M := (2^h)^(m+1)
  have space : M*width h (m+1) r k+(2*k+2) ≤ L := by
    rw [width, ← Nat.mul_assoc]
    simpa only [field, SubstringStuff.pos, ← Nat.add_assoc, SubstringSizing.width] using fit
  let G := L - M*width h (m+1) r k
  have gap : 2*k+2 ≤ G := by unfold G; omega
  have size : G+M*width h (m+1) r k = L := Nat.sub_add_cancel (by omega)
  let l := make (m := m) hh hr hk cap gap
  exact realize l size he (short l)

end Theory.SubstringApply
end
end
