module
public import Theory.SubstringMarkers
public import Theory.SubstringPayload
public import Theory.SubstringRotation
public import Theory.SubstringFrames

/-!
# Two periods of the binary stream with permutation switches

The period begins with the reserved marker and a gap padded with zeros.
Each record has r+1 equal length fields. The second copy of the records
is separated from the first copy by another gap of the same length.
-/

@[expose] public section
noncomputable section
namespace Theory.SubstringBook

open SubstringMarkers SubstringPayload SubstringRotation
open SubstringStuff (bits)
open SubstringWalsh (W)
open SubstringFrames (start)

variable {h m r k M G i j t a : ℕ} {x : ℕ → W h} {X Y : ℕ → ℕ → W h}

def block {h : ℕ} (m k : ℕ) (x : ℕ → W h) (j : ℕ) : ℕ × List Bool :=
  (j, bits (h*m) k (fun z => raw x (j*(h*m)+z)))

def record {h : ℕ} (m r k : ℕ) (x : ℕ → W h) : List Bool :=
  stream k ((List.range (r+1)).map (block m k x))

def gap (r k G : ℕ) := marker k (r+1) ++ List.replicate (G-(2*k+2)) false

def book {h : ℕ} (m r k M G : ℕ) (X : ℕ → ℕ → W h) : List Bool :=
  gap r k G ++ (List.range M).flatMap (fun t => record m r k (X t))

def double {h : ℕ} (m r k M G : ℕ) (X : ℕ → ℕ → W h) : List Bool :=
  book m r k M G X ++ book m r k M G X

private theorem uniform_length {w : ℕ} {f : ℕ → List Bool}
    (len : ∀ t, (f t).length = w) (n : ℕ) :
    ((List.range n).flatMap f).length = n*w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,List.length_append,
      ih,len,Nat.succ_mul]

private theorem uniform_get {w n : ℕ} {f : ℕ → List Bool}
    (len : ∀ t, (f t).length = w) (hj : j < n) (hi : i < w) :
    ((List.range n).flatMap f)[j*w+i]? = (f j)[i]? := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|lt
    · rw [List.getElem?_append_right (by rw [uniform_length len]; omega),
        uniform_length len,Nat.add_sub_cancel_left]
    · have bound := Nat.mul_le_mul_right w (show j+1 ≤ n from lt)
      rw [Nat.succ_mul] at bound
      rw [List.getElem?_append_left (by rw [uniform_length len]; omega)]
      exact ih lt

private theorem block_length (hk : 2 ≤ k) (m : ℕ) (x : ℕ → W h) (j : ℕ) :
    (marker k (block m k x j).1 ++ (block m k x j).2).length = field h m k := by
  rw [List.length_append,marker_length hk]
  simp [block,field,SubstringStuff.pos]

theorem record_length (hk : 2 ≤ k) (m r : ℕ) (x : ℕ → W h) :
    (record m r k x).length = width h m r k := by
  rw [record,stream,List.flatMap_map]
  exact uniform_length (f := fun j => marker k (block m k x j).1 ++ (block m k x j).2)
    (block_length hk m x) (r+1)

theorem field_get (hk : 2 ≤ k) (hj : j ≤ r) (hi : i < field h m k) :
    (record m r k x)[j*field h m k+i]? =
      (marker k j ++ bits (h*m) k (fun z => raw x (j*(h*m)+z)))[i]? := by
  rw [record,stream,List.flatMap_map]
  exact uniform_get (f := fun j => marker k (block m k x j).1 ++ (block m k x j).2)
    (block_length hk m x) (Nat.lt_succ_of_le hj) hi

theorem gap_length (hk : 2 ≤ k) (hg : 2*k+2 ≤ G) (r : ℕ) :
    (gap r k G).length = G := by
  rw [gap,List.length_append,marker_length hk,List.length_replicate,Nat.add_sub_of_le hg]

theorem book_length (hk : 2 ≤ k) (hg : 2*k+2 ≤ G) (m r M : ℕ) (X : ℕ → ℕ → W h) :
    (book m r k M G X).length = G + M * width h m r k := by
  rw [book,List.length_append,gap_length hk hg]
  exact congrArg (G + ·) (uniform_length (f := fun t => record m r k (X t))
    (fun t => record_length hk m r (X t)) M)

theorem double_length (hk : 2 ≤ k) (hg : 2*k+2 ≤ G) (m r M : ℕ) (X : ℕ → ℕ → W h) :
    (double m r k M G X).length = 2 * (G + M * width h m r k) := by
  rw [double,List.length_append,book_length hk hg,two_mul]

theorem public_cut (hk : 2 ≤ k) (m r M G : ℕ) (X : ℕ → ℕ → W h) :
    PublicCut (book m r k M G X) :=
  ((marker_prefix hk (r+1)).trans (List.prefix_append _ _)).trans (List.prefix_append _ _)

private theorem period_get (hk : 2 ≤ k) (hg : 2*k+2 ≤ G)
    (ht : t < M) (hi : i < width h m r k) :
    (book m r k M G X)[t * width h m r k + G + i]? = (record m r k (X t))[i]? := by
  rw [book,List.getElem?_append_right (by rw [gap_length hk hg]; omega),gap_length hk hg,
    show t * width h m r k + G + i - G = t * width h m r k + i by omega]
  exact uniform_get (f := fun u => record m r k (X u))
    (fun u => record_length hk m r (X u)) ht hi

/-- Record t of the two copies reads tape number t modulo M. -/
theorem record_get (hk : 2 ≤ k) (hg : 2*k+2 ≤ G)
    (ht : t < 2*M) (hi : i < width h m r k) :
    (double m r k M G X)[start M (width h m r k) G t + i]? =
      (record m r k (X (t%M)))[i]? := by
  rw [double]
  rcases lt_or_ge t M with lt|ge
  · have bound := (SubstringFrames.first_bounds (width h m r k) G lt).2
    rw [List.getElem?_append_left (by rw [book_length hk hg]; omega),
      SubstringFrames.first _ _ lt,Nat.mod_eq_of_lt lt]
    exact period_get hk hg lt hi
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le ge
    have hu : u < M := by omega
    rw [SubstringFrames.second,List.getElem?_append_right (by rw [book_length hk hg]; omega),
      book_length hk hg,Nat.add_mod_left,Nat.mod_eq_of_lt hu]
    rw [show M*width h m r k+G+(u*width h m r k+G)+i-(G+M*width h m r k) =
          u*width h m r k+G+i by omega]
    exact period_get hk hg hu hi

private theorem gap_get (hk : 2 ≤ k) (hg : 2*k+2 ≤ G) (hi : i < G)
    (m r M : ℕ) (X : ℕ → ℕ → W h) :
    (book m r k M G X)[i]? = (gap r k G)[i]? :=
  List.getElem?_append_left (by rw [gap_length hk hg]; exact hi)

/-- Tapes cannot affect a gap or a position beyond the doubled word. -/
theorem outside (hk : 2 ≤ k) (hg : 2*k+2 ≤ G)
    (miss : ∀ t, t < 2*M → start M (width h m r k) G t ≤ i →
      i < start M (width h m r k) G t + width h m r k → False) :
    (double m r k M G X)[i]? = (double m r k M G Y)[i]? := by
  have pos : 0 < width h m r k := Nat.mul_pos (Nat.succ_pos _) (field_pos _ _ _)
  by_cases bound : i < 2 * (M * width h m r k + G)
  · rw [double,double]
    rcases SubstringFrames.cover (M := M) (G := G) pos bound with
      left | ⟨lo,hi⟩ | ⟨t,ht,lo,hi⟩
    · rw [List.getElem?_append_left (by rw [book_length hk hg]; omega),
        List.getElem?_append_left (by rw [book_length hk hg]; omega),
        gap_get hk hg left,gap_get hk hg left]
    · have off : i-(G+M * width h m r k) < G := by omega
      rw [List.getElem?_append_right (by rw [book_length hk hg]; omega),
        List.getElem?_append_right (by rw [book_length hk hg]; omega),
        book_length hk hg,book_length hk hg,gap_get hk hg off,gap_get hk hg off]
    · exact False.elim (miss t ht lo hi)
  · rw [List.getElem?_eq_none (by rw [double_length hk hg]; omega),
      List.getElem?_eq_none (by rw [double_length hk hg]; omega)]

/-! ## Sites of complete markers -/

private abbrev Blocks := List (ℕ × List Bool)

private def Site (k a i : ℕ) (bs : Blocks) : Prop :=
  ∃ l y r, bs = l ++ (a,y)::r ∧ i = (stream k l).length

private theorem site_append {l r : Blocks} :
    Site k a i (l ++ r) ↔ Site k a i l ∨
      ∃ j, Site k a j r ∧ i = (stream k l).length + j := by
  constructor
  · rintro ⟨u,y,v,e,idx⟩
    rcases List.append_eq_append_iff.mp e with ⟨w,s,h⟩|⟨w,s,h⟩
    · exact .inr ⟨_,⟨w,y,v,h,rfl⟩,by rw [idx,s,stream_append,List.length_append]⟩
    · cases w with
      | nil =>
        rw [List.append_nil] at s
        exact .inr ⟨0,⟨[],y,v,h.symm,rfl⟩,by rw [s,Nat.add_zero]; exact idx⟩
      | cons z w =>
        have head := (List.cons.inj h).1
        exact .inl ⟨u,y,w,by rw [head]; exact s,idx⟩
  · rintro (⟨u,y,v,e,idx⟩ | ⟨j,⟨u,y,v,e,idx⟩,off⟩)
    · exact ⟨u,y,v ++ r,by rw [e,List.append_assoc]; rfl,idx⟩
    · exact ⟨l ++ u,y,v,by rw [e,List.append_assoc],by rw [off,idx,stream_append,
        List.length_append]⟩

private theorem site_one {z : ℕ × List Bool} :
    Site k a i [z] ↔ a = z.1 ∧ i = 0 := by
  constructor
  · rintro ⟨l,y,r,e,idx⟩
    rcases List.append_eq_singleton_iff.mp e.symm with ⟨rfl,s⟩|⟨_,s⟩
    · exact ⟨congrArg Prod.fst (List.cons.inj s).1,idx⟩
    · contradiction
  · rintro ⟨rfl,rfl⟩
    exact ⟨[],z.2,[],rfl,rfl⟩

private theorem series_length {w : ℕ} {f : ℕ → Blocks}
    (len : ∀ t, (stream k (f t)).length = w) (n : ℕ) :
    (stream k ((List.range n).flatMap f)).length = n*w := by
  rw [stream,List.flatMap_assoc]
  exact uniform_length (f := fun t => stream k (f t)) len n

/-- A series of equally long strings supplies exactly the sites of its
members, translated by the member's position in the series. -/
private theorem site_series {w : ℕ} {f : ℕ → Blocks}
    (len : ∀ t, (stream k (f t)).length = w) (n : ℕ) :
    Site k a i ((List.range n).flatMap f) ↔
      ∃ t < n, ∃ j, Site k a j (f t) ∧ i = t*w+j := by
  induction n with
  | zero => simp [Site]
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,site_append,ih,
      series_length len]
    constructor
    · rintro (⟨t,ht,h⟩ | h)
      · exact ⟨t,by omega,h⟩
      · exact ⟨n,by omega,h⟩
    · rintro ⟨t,ht,h⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ht) with rfl|lt
      · exact .inr h
      · exact .inl ⟨t,lt,h⟩

private def fields (m r k : ℕ) (x : ℕ → W h) :=
  (List.range (r+1)).map (block m k x)

private theorem site_record (hk : 2 ≤ k) :
    Site k a i (fields m r k x) ↔ a ≤ r ∧ i = a*field h m k := by
  have len (t : ℕ) : (stream k [block m k x t]).length = field h m k := by
    simpa only [stream,List.flatMap_singleton] using block_length hk m x t
  rw [fields,List.map_eq_flatMap,site_series len]
  simp only [site_one,block]
  constructor
  · rintro ⟨t,ht,j,⟨rfl,rfl⟩,eq⟩
    exact ⟨Nat.le_of_lt_succ ht,eq⟩
  · rintro ⟨ha,e⟩
    exact ⟨a,Nat.lt_succ_of_le ha,0,⟨rfl,rfl⟩,e⟩

private def layout (m r k M G : ℕ) (X : ℕ → ℕ → W h) : Blocks :=
  [(r+1,List.replicate (G-(2*k+2)) false)] ++
    (List.range M).flatMap (fun t => fields m r k (X t))

private theorem layout_stream : stream k (layout m r k M G X) = book m r k M G X := by
  rw [layout,stream_append,stream,stream,List.flatMap_singleton,List.flatMap_assoc]
  rfl

private theorem site_book (hk : 2 ≤ k) (hg : 2*k+2 ≤ G) :
    Site k a i (layout m r k M G X) ↔
      (a = r+1 ∧ i = 0) ∨ (a ≤ r ∧ ∃ t < M, i = G + t * width h m r k + a * field h m k) := by
  have len (t : ℕ) : (stream k (fields m r k (X t))).length = width h m r k :=
    record_length hk m r (X t)
  have gapLen : (stream k [(r+1,List.replicate (G-(2*k+2)) false)]).length = G := by
    rw [stream,List.flatMap_singleton]
    exact gap_length hk hg r
  rw [layout,site_append,site_one,gapLen]
  refine or_congr_right ?_
  constructor
  · rintro ⟨p,site,eq⟩
    obtain ⟨t,ht,j,hj,e⟩ := (site_series len M).mp site
    obtain ⟨ha,id⟩ := (site_record hk).mp hj
    exact ⟨ha,t,ht,by omega⟩
  · rintro ⟨ha,t,ht,eq⟩
    exact ⟨_,(site_series len M).mpr ⟨t,ht,_,(site_record hk).mpr ⟨ha,rfl⟩,rfl⟩,
      by rw [eq,Nat.add_assoc]⟩

private theorem layout_good (hk : 2 ≤ k) (cap : r+2 ≤ 2^(k-1))
    (z : ℕ × List Bool) (hz : z ∈ layout m r k M G X) :
    Safe k z.2 ∧ z.1 < 2^(k-1) := by
  rcases List.mem_append.mp hz with head|body
  · obtain rfl := List.mem_singleton.mp head
    exact ⟨safe_zeros hk _,by dsimp; omega⟩
  · obtain ⟨t,_,inside⟩ := List.mem_flatMap.mp body
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp inside
    have hj' := List.mem_range.mp hj
    simp only [block]
    refine ⟨fun _ hi => SubstringStuff.no_run hk hi,?_⟩
    omega

/-- The two reserved starts identify the two periods. Every ordinary
marker identifies a field index and leaves only the choice of record. -/
theorem marker_iff (hk : 2 ≤ k) (cap : r+2 ≤ 2^(k-1)) (hg : 2*k+2 ≤ G) (ha : a ≤ r+1) :
    ((double m r k M G X).drop i).take (2*k+2) = marker k a ↔
      if a = r+1 then i = 0 ∨ i = G + M * width h m r k
      else ∃ t < 2*M, i = start M (width h m r k) G t + a * field h m k := by
  have good : ∀ z ∈ layout m r k M G X ++ layout m r k M G X,
      Safe k z.2 ∧ z.1 < 2^(k-1) := by
    simpa only [List.mem_append,or_self] using
      (layout_good (m := m) (M := M) (G := G) (X := X) hk cap)
  rw [double,← layout_stream,← stream_append,
    SubstringMarkers.marker_iff hk good (by omega : a < 2^(k-1))]
  change Site k a i (_ ++ _) ↔ _
  rw [site_append,layout_stream,book_length hk hg]
  simp_rw [site_book hk hg]
  split
  · rename_i reserved
    simp [reserved]
  · rename_i ordinary
    have le : a ≤ r := by omega
    simp only [ordinary,false_and,false_or,le,true_and]
    constructor
    · rintro (⟨t,ht,idx⟩ | ⟨j,⟨u,hu,idx⟩,e⟩)
      · exact ⟨t,by omega,by rw [SubstringFrames.first _ _ ht]; omega⟩
      · exact ⟨M+u,by omega,by rw [SubstringFrames.second]; omega⟩
    · rintro ⟨t,ht,idx⟩
      rcases lt_or_ge t M with first|second
      · rw [SubstringFrames.first _ _ first] at idx
        exact .inl ⟨t,first,by omega⟩
      · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le second
        rw [SubstringFrames.second] at idx
        exact .inr ⟨_,⟨u,by omega,rfl⟩,by omega⟩

end Theory.SubstringBook
end
end
