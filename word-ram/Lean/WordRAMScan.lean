import WordRAMRows

namespace WordRAM
open WordGram
abbrev Coord := Nat × Nat
abbrev Store := Nat → Coord → Int

def cells (w r : Nat) : List Coord := (List.range w).map fun d => (r,d)
def order (r w : Nat) : List Coord := (List.range r).flatMap (cells w)

structure Table {b : Nat} (h : Mem b) (V : Store) (m r w : Nat) : Prop where
  digits : ∀ t < r, ∀ i < m, ∀ d < w, get h .digit t i d = V i (t,d)
  matrix : ∀ t < r, ∀ i < m, ∀ j < m, get h .gram t i j = gram V (cells w t) i j

def gramMax (w u : Nat) := w*(u*u)
structure Room (b k a u w : Nat) : Prop where
  digitSum : Small b (k*(a*u))
  gramSum : Small b (k*(a*gramMax w u))
  quadSum : Small b (k*(a*(k*(a*gramMax w u))))

structure Call {b : Nat} (ρ : Env b) (k r w : Nat) : Prop where
  terms : atReg ρ .terms k
  blocks : atReg ρ .blocks r
  width : atReg ρ .width w

variable {b k m r w a u t : Nat} {h : Mem b} {ρ : Env b}
  {xs : Terms Nat} {V : Store}

theorem gramSmall (bound : ∀ i d, (V i d).natAbs ≤ u) (w t i j : Nat) :
    (gram V (cells w t) i j).natAbs ≤ gramMax w u := by
  simpa only [cells, gram, gramMax, List.length_map, List.length_range] using
    dot_bound (V i) (V j) (cells w t) u (fun d _ => bound i d) (fun d _ => bound j d)

theorem cell_eval {d : Nat}
    (len : atReg ρ .terms xs.length) (blk : atReg ρ .blk t) (dig : atReg ρ .dig d)
    (lt : t < r) (ld : d < w) (pack : Packed h m a xs) (tab : Table h V m r w)
    (bound : ∀ i d, (V i d).natAbs ≤ u) (room : Room b xs.length a u w) :
    Eval h ρ digitRow (combination V xs (t,d)) (4+xs.length*17) := by
  rw [← row_digit]
  exact digit_eval len blk dig pack (fun i => bound i _) room.digitSum
    (fun i hi => tab.digits t lt i hi d ld)

def sign (z : Int) : Ordering := if z = 0 then .eq else if z < 0 then .lt else .gt

theorem sign_zero {z : Int} : sign z = .eq ↔ z = 0 := by
  unfold sign
  split
  · simp_all
  split <;> simp_all

theorem sign_app (v : Coord → Int) (ds es : List Coord) (z : Int)
    (hz : sign z = lexSign v ds) :
    lexSign v (ds ++ es) = if z = 0 then lexSign v es else sign z := by
  simp only [lexSign_append, ← hz, sign_zero]

def probe : Expr := .test (.reg .hit) digitRow (.reg .hit)
def inspect : Expr := .fold .dig .hit (.reg .width) probe
def inspectCost (w k : Nat) := 4+w*(9+k*17)

theorem probe_run (len : atReg ρ .terms xs.length) (blk : atReg ρ .blk t)
    (lt : t < r) (sw : Small b w)
    (pack : Packed h m a xs) (tab : Table h V m r w)
    (bound : ∀ i d, (V i d).natAbs ≤ u) (room : Room b xs.length a u w)
    (d : Nat) (ld : d ≤ w) :
    ∃ z p, Iter h ρ .dig .hit probe d z p ∧ Fits b z ∧
      sign z = lexSign (combination V xs) (cells d t) ∧
      p ≤ 1+d*(9+xs.length*17) := by
  induction d with
  | zero => exact ⟨0,1,.start,fits_zero,rfl,Nat.le_add_right ..⟩
  | succ d ih =>
    obtain ⟨z,p,prev,hz,eq,fee⟩ := ih (Nat.le_of_succ_le ld)
    have sd := sw.down (Nat.le_of_succ_le ld)
    have a0 : atReg (bind2 ρ .dig .hit d z) .hit z := accumulator hz
    have next : cells (d+1) t = cells d t ++ [(t,d)] := by
      simp only [cells,List.range_succ,List.map_append,List.map_cons,List.map_nil]
    rw [next, sign_app _ _ _ z eq, Nat.succ_mul]
    by_cases nz : z = 0
    · subst z
      have out := cell_eval (saved len (by decide) (by decide))
        (saved blk (by decide) (by decide)) (counter sd (by decide : Reg.dig ≠ .hit))
        lt ld pack tab bound room (ρ := bind2 ρ .dig .hit d 0)
      have fit : Fits b (combination V xs (t,d)) := by
        rw [← row_digit]
        exact room.digitSum.down (row_bound _ _ _ _ pack.bound (fun i => bound i _))
      refine ⟨_,_,.step prev sd hz (.yes (var_read a0) out),fit,?_,by omega⟩
      simp only [ite_true,lexSign,sign]
    · refine ⟨_,_,.step prev sd hz (.no (var_read a0) nz (var_read a0)),hz,?_,by omega⟩
      rw [ite_eq_right nz]

theorem inspect_run (len : atReg ρ .terms xs.length) (blk : atReg ρ .blk t)
    (lt : t < r) (width : atReg ρ .width w)
    (pack : Packed h m a xs) (tab : Table h V m r w)
    (bound : ∀ i d, (V i d).natAbs ≤ u) (room : Room b xs.length a u w) :
    ∃ z p, Eval h ρ inspect z p ∧ Fits b z ∧
      sign z = lexSign (combination V xs) (cells w t) ∧ p ≤ inspectCost w xs.length := by
  obtain ⟨z,p,run,hz,eq,fee⟩ :=
    probe_run len blk lt width.small pack tab bound room w (Nat.le_refl _)
  exact ⟨_,_,.fold (var_read width) run,hz,eq,by unfold inspectCost; omega⟩

def scanBody : Expr := .test (.reg .seen) (.test quadratic .zero inspect) (.reg .seen)
def compareGram : Expr := .fold .blk .seen (.reg .blocks) scanBody

def queryCost (r w k : Nat) := 4+r*(quadCost k+7)+inspectCost w k

theorem scan_run (call : Call ρ xs.length r w) (pack : Packed h m a xs)
    (tab : Table h V m r w) (bound : ∀ i d, (V i d).natAbs ≤ u)
    (room : Room b xs.length a u w) (t : Nat) (lt : t ≤ r) :
    ∃ z p, Iter h ρ .blk .seen scanBody t z p ∧ Fits b z ∧
      sign z = lexSign (combination V xs) (order t w) ∧
      p ≤ 1+t*(quadCost xs.length+7)+(if z = 0 then 0 else inspectCost w xs.length) := by
  induction t with
  | zero => exact ⟨0,1,.start,fits_zero,rfl,by simp⟩
  | succ t ih =>
    obtain ⟨z,p,prev,hz,eq,fee⟩ := ih (Nat.le_of_succ_le lt)
    have st := call.blocks.small.down (Nat.le_of_succ_le lt)
    have az : atReg (bind2 ρ .blk .seen t z) .seen z := accumulator hz
    have next : order (t+1) w = order t w ++ cells w t := by
      simp only [order,List.range_succ,List.flatMap_append,List.flatMap_cons,
        List.flatMap_nil,List.append_nil]
    rw [next,sign_app _ _ _ z eq,Nat.succ_mul]
    by_cases nz : z = 0
    · subst z
      simp only [ite_true] at fee ⊢
      have len : atReg (bind2 ρ .blk .seen t 0) .terms xs.length :=
        saved call.terms (by decide) (by decide)
      have blk : atReg (bind2 ρ .blk .seen t 0) .blk t := counter st (by decide)
      have q := quad_eval len blk pack (gramSmall bound w t) room.gramSum room.quadSum
        (tab.matrix t lt)
      have check : (bilinear (gram V (cells w t)) xs xs).1 = 0 ↔
          lexSign (combination V xs) (cells w t) = .eq := by
        rw [block_zero_iff,lexSign_eq]
      by_cases test : (bilinear (gram V (cells w t)) xs xs).1 = 0
      · rw [test] at q
        exact ⟨0,_,.step prev st hz (.yes (var_read az) (.yes q .zero)),
          fits_zero,(check.mp test).symm,by simp only [ite_true]; omega⟩
      · obtain ⟨v,c,out,hv,good,cost⟩ :=
          inspect_run len blk lt (saved call.width (by decide) (by decide)) pack tab bound room
        have nz : v ≠ 0 := fun hh => test (check.mpr (good.symm.trans (sign_zero.mpr hh)))
        refine ⟨v,_,.step prev st hz (.yes (var_read az) (.no q test out)),hv,good,?_⟩
        rw [ite_eq_right nz]
        omega
    · refine ⟨z,_,.step prev st hz (.no (var_read az) nz (var_read az)),hz,?_,by omega⟩
      rw [ite_eq_right nz]

/-- Physical comparison; arbitrary repeated labels and signed coefficients.
The order is the sequence of coordinate cells in memory order. -/
theorem compare_ok (call : Call ρ xs.length r w) (pack : Packed h m a xs)
    (tab : Table h V m r w) (bound : ∀ i d, (V i d).natAbs ≤ u)
    (room : Room b xs.length a u w) :
    ∃ z p, Eval h ρ compareGram z p ∧ Fits b z ∧
      sign z = lexSign (combination V xs) (order r w) ∧ p ≤ queryCost r w xs.length := by
  obtain ⟨z,p,run,hz,eq,fee⟩ := scan_run call pack tab bound room r (Nat.le_refl _)
  refine ⟨z,_,.fold (var_read call.blocks) run,hz,eq,?_⟩
  unfold queryCost
  split at fee <;> omega

#print axioms compare_ok
end WordRAM
