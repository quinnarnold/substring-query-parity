module
public import Theory.SubstringTraces
public import Theory.SubstringBlocks
public import Theory.SubstringDiagonal
public import Theory.SubstringSizing
public import Theory.SubstringHalf
public import Theory.SubstringQuantum
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reduction from a representation of binary answers

The premise Representation
specifies the two cuts, the uniqueness of the setting for long questions
and a cover of each short question on each terminal permutation class.
It is the remaining hypothesis of this module.
-/

@[expose] public section
noncomputable section
namespace Theory.SubstringReduction

open SubstringWindows SubstringTraces SubstringLayers SubstringWalsh SubstringCrux
open SubstringParity MvPolynomial SubstringBlocks Finset
open scoped Classical

/-- Here m counts the suffix letters of a wire. A complete wire has
m+1 letters. The marker parameter k enters through the fit conditions. -/
def Realize (h m r _k L e : ℕ) : Prop :=
  ∃ (addr : ℕ → Vertex h m (r*(m+1)))
    (x : Config h m (r*(m+1)) → Bool → Fin (2*L+e) → Bool),
    (∀ s c, odd (x s c) = if c then 1 else 0) ∧
    (∀ s (w : Question (2*L+e)), w.1.val < L →
      oracle (x s false) w = oracle (x s true) w) ∧
    (∀ s t c c' (w : Question (2*L+e)), L ≤ w.1.val →
      oracle (x s c) w = true → oracle (x t c') w = true → s = t) ∧
    ∀ (g : G h (Fin m → W h)) (w : Question (2*L+e)), w.1.val < L →
      ∃ A : Finset (Edge h m (r*(m+1)) → ℕ),
        A.card ≤ 3*(2^h)^2 ∧
        (∀ α ∈ A, Pieces src dst addr (2*(2^h)^(m+1)) 3 α) ∧
        ∀ s, route (shift h m) s = g →
          (oracle (x s false) w = true ↔ ∃ α ∈ A, Enabled (net s) α)

/-- One uniform premise for the permissible stream dimensions. -/
def Representation : Prop :=
  ∀ h m r k L e : ℕ, 1 ≤ h → 1 ≤ r → 2 ≤ k → r+2 ≤ 2^(k-1) →
    (e = 1 ∨ e = 2) →
    (2^h)^(m+1)*(r+1)*SubstringSizing.width h k (m+1)+(2*k+2) ≤ L →
    Realize h m r k L e

variable {h m r k L e n : ℕ}

private theorem switch_count :
    Fintype.card (SubstringLayers.L n (Fin m → W h)) = n*(2^h)^m := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, card_W]

private theorem wire_count :
    Fintype.card (W h × (Fin m → W h)) = (2^h)^(m+1) := by
  have tail : Fintype.card (Fin m → W h) = (2^h)^m := by
    rw [Fintype.card_fun, Fintype.card_fin, card_W]
  rw [Fintype.card_prod, tail, card_W, pow_succ, Nat.mul_comm]

private theorem vertex_count :
    Fintype.card (Vertex h m n) = 2^h*(n*(2^h)^m) := by
  rw [Fintype.card_prod, Fintype.card_fin, wire_count, pow_succ]
  ring

private theorem config_count :
    Fintype.card (Config h m n) = (2^h).factorial^(n*(2^h)^m) := by
  rw [Fintype.card_fun, Fintype.card_perm, switch_count, card_W]

private theorem route_count :
    Fintype.card (G h (Fin m → W h)) = ((2^h)^(m+1)).factorial := by
  rw [Fintype.card_perm, wire_count]

/-- Use a largest permutation class, so the bound on its size costs
at most one factor equal to the order of the permutation group. -/
private theorem largest {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (f : X → Y) : ∃ g, Fintype.card X ≤
      Fintype.card Y * Fintype.card {s // f s = g} := by
  let size (g : Y) := Fintype.card {s // f s = g}
  obtain ⟨g, _, max⟩ := univ.exists_max_image size univ_nonempty
  refine ⟨g, ?_⟩
  calc
    _ = ∑ i, size i := by
      rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv f), Fintype.card_sigma]
    _ ≤ ∑ _i : Y, size g := sum_le_sum max
    _ = _ := by rw [sum_const, card_univ, smul_eq_mul]

/-- Subtract predictions with all the long coordinates turned off.
Both cuts use this same baseline, so its contribution cancels. -/
private theorem contrast {X : Type} [Fintype X] {γ K : ℝ}
    (P : X → Bool → ℝ) (B : X → ℝ)
    (sep : ∀ s, 4*γ ≤ P s false - P s true)
    (bound : ∀ c, |∑ s, (P s c - B s)| ≤ K) :
    2*γ*Fintype.card X ≤ K := by
  have total : (∑ _s : X, 4*γ) ≤
      (∑ s, (P s false - B s)) - ∑ s, (P s true - B s) := by
    rw [← sum_sub_distrib]
    refine sum_le_sum fun s _ => ?_
    linarith only [sep s]
  rw [sum_const, card_univ, nsmul_eq_mul] at total
  linarith only [total, (abs_le.mp (bound false)).2, (abs_le.mp (bound true)).1]

/-- Apply the diagonal estimate separately at the two cuts. The formulas
for short queries are identical, so they give one common baseline. -/
private theorem fiber {I E V X : Type} [Fintype I] [Fintype E] [Fintype V] [Fintype X]
    (S : Finset (Finset I)) (a : Finset I → ℝ) (d : ℕ) (hd : 1 ≤ d)
    (hdeg : ∀ s ∈ S, s.card ≤ d) (bounded : ∀ x : I → Bool, |predict S a x| ≤ 2)
    (short : I → Prop) (reply : X → Bool → I → Bool)
    (same : ∀ s i, short i → reply s false i = reply s true i)
    (rare : ∀ s t c i, ¬short i → reply s c i = true → reply t c i = true → s = t)
    (network : X → E → Bool) (start : E → V) (stop : E → Option V) (depth : V → ℕ)
    (later : ∀ i v, stop i = some v → depth (start i) < depth v)
    (unique : ∀ s v, ∃! i, start i = v ∧ network s i = true)
    (addr : ℕ → V) (N J : ℕ)
    (read : ∀ i, short i → ∃ A : Finset (E → ℕ), A.card ≤ J ∧
      (∀ α ∈ A, Pieces start stop addr N 3 α) ∧
      ∀ s, reply s false i = true ↔ ∃ α ∈ A, Enabled (network s) α)
    {γ : ℝ} (sep : ∀ s, 4*γ ≤ predict S a (reply s false) - predict S a (reply s true)) :
    2*γ*Fintype.card X ≤
      ((2*(Fintype.card V + N + 2) + d*J*(3*2)).choose (d*J*(3*2)) : ℝ) *
        (32*(2+2^J) : ℝ)^d := by
  have padded (i : I) : ∃ A : Finset (E → ℕ), A.card ≤ J ∧
      (∀ α ∈ A, Pieces start stop addr N 3 α) ∧
      (short i → ∀ s, reply s false i = true ↔ ∃ α ∈ A, Enabled (network s) α) := by
    by_cases hi : short i
    · obtain ⟨A,small,fee,ok⟩ := read i hi
      exact ⟨A,small,fee,fun _ => ok⟩
    · exact ⟨∅, by simp, by simp, fun h => (hi h).elim⟩
  choose D small fees ok using padded
  let y (s : X) := answers D (fun _ α => α) (network s)
  refine contrast (fun s c => predict S a (reply s c))
    (fun s => predict S a (base short (y s))) sep ?_
  intro c
  let long (s : X) := reply s c
  have agree (s : X) : combined short long (y s) s = reply s c := by
    funext i
    by_cases hi : short i
    · rw [combined, ite_eq_left hi]
      have eq : y s i = reply s false i := by
        rw [Bool.eq_iff_iff]
        unfold y answers
        rw [decide_eq_true_iff]
        exact (ok i hi s).symm
      cases c
      · exact eq
      · exact eq.trans (same s i hi)
    · exact ite_eq_right hi
  obtain ⟨T,b,tdeg,tbounded,diff⟩ := tie S a d hdeg bounded short long
    (fun s t => rare s t c)
  have bound := SubstringDiagonal.estimate T b d hd tdeg tbounded J D (fun _ α => α)
    small network start stop depth later unique addr N 3 fees
  have diff' (s : X) : SubstringLinear.diff T b (bit (y s)) s =
      ↑(predict S a (reply s c) - predict S a (base short (y s))) := by
    rw [diff, agree]
  change ‖∑ s, SubstringLinear.diff T b (bit (y s)) s‖ ≤ _ at bound
  simp_rw [diff'] at bound
  rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs] at bound
  exact bound

/-- The arrays agree on ordinary coordinates. A positive exceptional coordinate
identifies its setting within a cut. This also applies to the auxiliary
output coordinates of a reconstruction procedure. -/
theorem pairedBound {I : Type} [Fintype I] {γ : ℝ} (hg : 0 < γ)
    (p : MvPolynomial I ℝ) {d : ℕ} (hd : 1 ≤ d) (deg : p.totalDegree ≤ d)
    (global : ∀ y, |1 - 2 * atBits p y| ≤ 2)
    (addr : ℕ → Vertex h m (r*(m+1)))
    (data : Config h m (r*(m+1)) → Bool → I → Bool) (short : I → Prop)
    (fixed : ∀ s w, short w → data s false w = data s true w)
    (rare : ∀ s t c w, ¬short w → data s c w = true → data t c w = true → s = t)
    (rep : ∀ (g : G h (Fin m → W h)) w, short w →
      ∃ A : Finset (Edge h m (r*(m+1)) → ℕ),
        A.card ≤ 3*(2^h)^2 ∧
        (∀ α ∈ A, Pieces src dst addr (2*(2^h)^(m+1)) 3 α) ∧
        ∀ s, route (shift h m) s = g →
          (data s false w = true ↔ ∃ α ∈ A, Enabled (net s) α))
    (sep : ∀ s, 2*γ ≤ atBits p (data s true) - atBits p (data s false)) :
    let q : ℕ := 2^h
    let M := q^(m+1)
    let S := r*(m+1)*q^m
    let H := 2*(q*S+2*M+2)
    let J := 3*q^2
    2*γ*((q.factorial:ℝ)^S) ≤ (M.factorial:ℝ) *
      ((H+d*J*(3*2)).choose (d*J*(3*2)) : ℝ) * (32*(2+2^J) : ℝ)^d := by
  obtain ⟨S,a,hdeg,repr⟩ := toSigned p
  have bounded (y) : |predict S a y| ≤ 2 := by
    rw [repr]
    exact global y
  let out : Config h m (r*(m+1)) → G h (Fin m → W h) := route (shift h m)
  obtain ⟨g,big⟩ := largest out
  let X := {s // out s = g}
  let : Fintype X := Subtype.fintype (fun s => out s = g)
  let reply (s : X) := data s.val
  have gap (s : X) : 4*γ ≤ predict S a (reply s false) - predict S a (reply s true) := by
    rw [repr, repr]
    unfold reply
    linarith only [sep s.val]
  have bound := fiber S a d hd (fun i hi => (hdeg i hi).trans deg) bounded short reply
    (fun s w hw => fixed s.val w hw)
    (fun s t c w hw hs ht => Subtype.ext (rare s.val t.val c w hw hs ht))
    (fun s => net s.val) src dst level forward (fun s => det s.val) addr
    (2*(2^h)^(m+1)) (3*(2^h)^2) (by
      intro w hw
      obtain ⟨A,card,fee,read⟩ := rep g w hw
      exact ⟨A,card,fee,fun s => read s.val s.property⟩) gap
  rw [config_count, route_count] at big
  let M := (2^h)^(m+1)
  let R := r*(m+1)*(2^h)^m
  have scale : (((2^h).factorial : ℝ)^R) ≤
      (M.factorial : ℝ) * Fintype.card X := by
    exact_mod_cast big
  rw [vertex_count] at bound
  have applied := (mul_le_mul_of_nonneg_left scale (show 0 ≤ 2*γ by positivity)).trans_eq
    (mul_left_comm _ _ _)
  have final := applied.trans (mul_le_mul_of_nonneg_left bound
    (Nat.cast_nonneg M.factorial))
  rw [← mul_assoc] at final
  exact final

/-- The linear coefficient bound with the actual switch, wire and vertex counts. -/
theorem Realize.bound (proof : Realize h m r k L e) {γ : ℝ} (hg : 0 < γ)
    (p : MvPolynomial (Question (2*L+e)) ℝ) (hd : 1 ≤ p.totalDegree)
    (global : ∀ y, -(1/2-γ) ≤ atBits p y ∧ atBits p y ≤ 1+(1/2-γ))
    (approx : ∀ z, |atBits p (oracle z) - odd z| ≤ 1/2-γ) :
    let q : ℕ := 2^h
    let M := q^(m+1)
    let S := r*(m+1)*q^m
    let H := 2*(q*S+2*M+2)
    let J := 3*q^2
    let d := p.totalDegree
    2*γ*((q.factorial:ℝ)^S) ≤ (M.factorial:ℝ) *
      ((H+d*J*(3*2)).choose (d*J*(3*2)) : ℝ) * (32*(2+2^J) : ℝ)^d := by
  obtain ⟨addr,x,odd_x,fixed,rare,rep⟩ := proof
  refine pairedBound hg p hd le_rfl ?_ addr (fun s c => oracle (x s c))
    (fun w => w.1.val < L) fixed
    (fun s t c w hw => rare s t c c w (not_lt.mp hw)) rep ?_
  · intro y
    obtain ⟨lo,hi⟩ := global y
    rw [abs_le]
    constructor <;> linarith
  · intro s
    have hi := (abs_le.mp (approx (x s false))).2
    have lo := (abs_le.mp (approx (x s true))).1
    simp only [odd_x, Bool.false_eq_true, ↓reduceIte] at hi lo
    linarith only [hi,lo]

/-- Number of bits per letter at exponent a. -/
def bits (a : ℝ) := ⌈8/(1-2*a)⌉₊

/-- The minimum usable length, with u = ⌈128/τ⌉. -/
def threshold (a : ℝ) := SubstringSizing.threshold (bits a) ⌈128/(1-2*a)⌉₊

/-- The linear coefficient c_a. -/
def c (a : ℝ) : ℝ := (1-2*a)^2 / (6 * (↑(3*(2^bits a)^2 : ℕ) : ℝ) * 128^2)

theorem c_pos {a : ℝ} (rateBound : a < 1/2) : 0 < c a := by
  have ht : 0 < 1-2*a := by linarith
  unfold c
  positivity

theorem endpoint_cost {τ : ℝ}
    (cost : (((2^h)^m : ℕ) : ℝ)*(h*m : ℕ) ≤ τ*n/16) :
    (((2^h)^m : ℕ) : ℝ)*Real.log (((2^h)^m : ℕ) : ℝ) ≤ τ*n/16*Real.log 2 := by
  have eq : Real.log (((2^h)^m : ℕ) : ℝ) = ((h*m : ℕ):ℝ)*Real.log 2 := by
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Real.log_pow, Nat.cast_mul]
    ring
  rw [eq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right cost (Real.log_nonneg (by norm_num))

variable {a γ : ℝ}

/-- All requested parameters fit at each length from the stated threshold. -/
theorem layout (ha : 0 < a) (rateBound : a < 1/2) (hn : threshold a ≤ n) :
    ∃ m r k L e, SubstringSizing.Feasible (1-2*a) (bits a) n (m+1) r k L e := by
  let τ := 1-2*a
  let u := ⌈128/τ⌉₊
  have ht : 0 < τ := by unfold τ; linarith
  have top : τ ≤ 1 := by unfold τ; linarith
  have eps : 128 ≤ τ*u := by
    rw [mul_comm]
    exact (div_le_iff₀ ht).mp (Nat.le_ceil _)
  have hu : 2 ≤ u := by
    have lb : (2:ℝ) ≤ u := (show (2:ℝ) ≤ 128 by norm_num).trans
      (eps.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) top))
    exact_mod_cast lb
  have hh : 1 ≤ bits a := Nat.ceil_pos.mpr (show 0 < 8/τ by positivity)
  obtain ⟨j,r,k,L,e,f⟩ := SubstringSizing.at_length ht hh hu eps hn
  cases j with
  | zero => exact False.elim (Nat.not_succ_le_zero _ f.1)
  | succ m => exact ⟨m,r,k,L,e,f⟩

/-- Conditional degree lower bound. The only encoding-dependent premise is the
binary query representation for the two cuts. -/
theorem degree (rep : Representation) (ha : 0 < a) (rateBound : a < 1/2)
    (hn : threshold a ≤ n) (bias : (2:ℝ)^(-a*n) ≤ γ) (_half : γ ≤ 1/2)
    (p : MvPolynomial (Question n) ℝ)
    (global : ∀ y, -(1/2-γ) ≤ atBits p y ∧ atBits p y ≤ 1+(1/2-γ))
    (approx : ∀ z, |atBits p (oracle z) - odd z| ≤ 1/2-γ) :
    c a * n < (p.totalDegree : ℝ) := by
  have ht : 0 < 1-2*a := by linarith only [rateBound]
  have hh : 8/(1-2*a) ≤ (bits a : ℝ) := Nat.le_ceil _
  have one : 1 ≤ bits a := Nat.ceil_pos.mpr (by positivity)
  have hg : 0 < γ := (Real.rpow_pos_of_pos (by norm_num) _).trans_le bias
  obtain ⟨m,r,k,L,e,_,hr,hk,tags,extra,eq,fit,nodes,size,cost⟩ := layout ha rateBound hn
  subst n
  have positive : 1 ≤ 2*L+e := by omega
  have hd := positive_degree positive p hg approx
  have encoding := rep (bits a) m r k L e one hr hk tags extra fit
  have bound := encoding.bound hg p hd global approx
  have rate := SubstringHalf.rate ha rateBound rfl hh rfl rfl positive hd nodes bias
    size (endpoint_cost cost) bound
  rw [c, div_mul_eq_mul_div]
  exact rate

open SubstringQuantum

variable {Z O : Type*} [Fintype Z] {t : ℕ}

/-- Conditional query bound for any finite adaptive parity procedure
with a fixed decoder of its output label. -/
theorem parity (rep : Representation) (ha : 0 < a) (rateBound : a < 1/2)
    (hn : threshold a ≤ n) (bias : (2:ℝ)^(-a*n) ≤ γ) (half : γ ≤ 1/2)
    (p : Procedure (Question n) Z O t) (v : State (Question n) Z) (hv : mass v = 1)
    (decode : O → Bool)
    (success : ∀ x, 1/2 + γ ≤ p.prob v (oracle x) (fun z => decode z = oddBit x)) :
    c a * n / 2 < (t : ℝ) := by
  obtain ⟨P, bound, repr, range⟩ := p.acceptance v hv (fun z => decode z = true)
  have global : ∀ y, -(1/2-γ) ≤ atBits P y ∧ atBits P y ≤ 1+(1/2-γ) := by
    intro y
    obtain ⟨lo,hi⟩ := range y
    constructor <;> linarith only [lo,hi,half]
  have approx : ∀ x, |atBits P (oracle x) - odd x| ≤ 1/2-γ := by
    intro x
    rw [repr]
    exact parity_approx p v hv decode success x
  have lower := degree rep ha rateBound hn bias half P global approx
  have strict := lower.trans_le (Nat.cast_le.mpr bound)
  rw [Nat.cast_mul, Nat.cast_ofNat] at strict
  linarith only [strict]

/-- Conditional query bound for recovering the entire hidden word. -/
theorem reconstruction (rep : Representation) (ha : 0 < a) (rateBound : a < 1/2)
    (hn : threshold a ≤ n) (bias : (2:ℝ)^(-a*n) ≤ γ) (half : γ ≤ 1/2)
    (p : Procedure (Question n) Z O t) (v : State (Question n) Z) (hv : mass v = 1)
    (decode : O → Fin n → Bool)
    (success : ∀ x, 1/2 + γ ≤ p.prob v (oracle x) (fun z => decode z = x)) :
    c a * n / 2 < (t : ℝ) := by
  refine parity rep ha rateBound hn bias half p v hv (fun z => oddBit (decode z)) ?_
  intro x
  exact (success x).trans (p.prob_mono v (oracle x) (fun _ eq => congrArg oddBit eq))

end Theory.SubstringReduction
end
end
