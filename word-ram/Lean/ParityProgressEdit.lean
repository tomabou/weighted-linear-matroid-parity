import ParityProgressWitness
import ParityGuard

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Exact edits between empty searches, viewed on a fixed real part and
a single watched endpoint. The two orientations of a graft and both
directions of a zero-price normal pivot are covered. -/
namespace ParityProgressEdit
open Lean.Grind ParityLayout ParityBridge ParityBud ParityOptimal ParityShieldTerm
  ParityDefect ParityProgressShape ParityProgressSlope ParityProgressWitness
  ParityRank ParityConverse ParityProjection ParityInsertFlow ParityGuard

structure Board (V K F P : Type) where
  xs : List V
  ys : List V
  ds : List K
  cs : List K
  M : V → V → F
  a : V → P
  q : K → P

variable {V K F P : Type} {G : Pairs V} {B : List V} {f : V → Bool} {v : V}
  {S : K → V → Bool} {q q' : K → P} {cs cs' ds ds' us zs : List K} {a a' : V → P}
  {t : K → V × V} [Field F] [IntModule P] {δ : P} {xs ys vs ws : List V}
  {b c : Board V K F P} {M N : V → V → F} {k : K}

/-- R contains the chosen real endpoints (including v when it is real). -/
structure Live (S : K → V → Bool) (t : K → V × V) (R : List V) (v : V)
    (b : Board V K F P) : Prop where
  order : (v::(b.xs++b.ys)).Perm (R ++ ends (b.ds.map t))
  rows : b.xs.Nodup
  cols : b.ys.Nodup
  square : b.xs.length = b.ys.length
  det : minor b.M b.xs b.ys ≠ 0
  bal : gap S b.cs b.a b.q (b.xs++b.ys) = 0

variable {R : List V}

theorem floor_perm (S : K → V → Bool) (q : K → P) (p : cs.Perm cs') (vs : List V) :
    floorCost S q cs vs = floorCost S q cs' vs := by
  induction p with
  | nil => rfl
  | cons k _ ih => rw [floorCost,floorCost,ih]
  | swap a b l => simp only [floorCost]; grind
  | trans _ _ ih j => exact ih.trans j

theorem floor_points (S : K → V → Bool) (q : K → P) (cs : List K)
    (p : vs.Perm ws) : floorCost S q cs vs = floorCost S q cs ws := by
  induction cs with
  | nil => rfl
  | cons k ks ih => rw [floorCost,floorCost,pop_perm _ p,ih]

theorem free_zero (S : K → V → Bool) (a : V → P) (cs : List K) (vs : List V)
    (z : q k = 0) :
    gap S (k::cs) a q vs = gap S cs a q vs := by
  rw [gap,gap,floorCost,z,ParityTight.copies_zero]; grind

theorem add_pair {r d : V} {xs ys : List V} :
    ((r::xs)++(d::ys)).Perm (r::d::(xs++ys)) := List.perm_middle.cons r

theorem extend_order {r d : V} :
    (v::((r::xs)++(d::ys))).Perm (R++r::d::vs) ↔
    (v::(xs++ys)).Perm (R++vs) := by
  have u : (v::((r::xs)++(d::ys))).Perm (r::d::v::(xs++ys)) :=
    ((add_pair.cons v).trans (.swap r v _)).trans ((List.Perm.swap d v _).cons r)
  have w : (R++r::d::vs).Perm (r::d::(R++vs)) :=
    List.perm_middle.trans (List.perm_middle.cons r)
  exact ⟨fun h => (u.symm.trans (h.trans w)).cons_inv.cons_inv,
    fun h => u.trans (((h.cons d).cons r).trans w.symm)⟩

theorem pair_gap {r d : V} (same : ∀ j ∈ cs, S j r = S j d)
    (z : q k = 0) (h : a r + a d = 0) :
    gap S (k::cs) a q ((r::xs)++(d::ys)) = gap S cs a q (xs++ys) := by
  rw [free_zero _ _ _ _ z,gap,gap,price_perm _ add_pair,floor_points _ _ _ add_pair]
  have lo : floorCost S q cs (r::d::(xs++ys)) = floorCost S q cs (xs++ys) := by
    induction cs with
    | nil => rfl
    | cons j js ih =>
      rw [floorCost,floorCost,pop,pop,same _ List.mem_cons_self,
        ih (fun _ e => same _ (List.mem_cons_of_mem _ e))]
      have eq : ((S j d).toNat + ((S j d).toNat + pop (S j) (xs++ys))) % 2 =
          pop (S j) (xs++ys) % 2 := by omega
      rw [eq]
  rw [lo]
  unfold price
  simp only [List.map_cons,List.sum_cons]
  grind

def bordered (t : K → V × V) (b : Board V K F P) (k : K) (N : V → V → F) :
    Board V K F P :=
  { b with xs := (t k).1::b.xs, ys := (t k).2::b.ys,
           cs := k::b.cs, ds := k::b.ds, M := N }

structure Pivot (S : K → V → Bool) (t : K → V × V) (b : Board V K F P)
    (k : K) (N : V → V → F) : Prop where
  freshRow : (t k).1 ∉ b.xs
  freshCol : (t k).2 ∉ b.ys
  apart : ∀ j ∈ b.cs, S j (t k).1 = S j (t k).2
  zero : b.q k = 0
  pair : b.a (t k).1 + b.a (t k).2 = 0
  nz : N (t k).1 (t k).2 ≠ 0
  sch : ∀ i ∈ b.xs, ∀ j ∈ b.ys, schur N (t k).1 (t k).2 i j = b.M i j

variable [DecidableEq V]

theorem order (h : Live S t R v b) (p : b.xs.Perm xs) (r : b.ys.Perm ys)
    (d : b.ds.Perm ds) (w : b.cs.Perm cs) :
    Live S t R v {b with xs := xs, ys := ys, ds := ds, cs := cs} := by
  have u := p.append r
  have a := p.nodup_iff.mp h.rows
  have l := r.nodup_iff.mp h.cols
  have e := p.length_eq.symm.trans (h.square.trans r.length_eq)
  refine ⟨(u.symm.cons v).trans (h.order.trans ((ends_perm (d.map t)).append_left _)),
    a,l,e,free_minor b.M xs ys a l e
      (ParityPeel.reorder (minor_free _ _ _ h.det) p r),?_⟩
  change gap S cs b.a b.q (xs++ys) = 0
  rw [gap,←floor_perm _ _ w,←floor_points _ _ _ u,←price_perm _ u]
  exact h.bal

theorem pivot (x : Pivot S t b k N) :
    Live S t R v (bordered t b k N) ↔ Live S t R v b := by
  have o : (v::(((t k).1::b.xs)++((t k).2::b.ys))).Perm (R ++ ends ((k::b.ds).map t)) ↔
      (v::(b.xs++b.ys)).Perm (R ++ ends (b.ds.map t)) := by
    rw [List.map_cons,show t k = ((t k).1,(t k).2) from rfl,ends]
    exact extend_order
  have pr := pair_gap (xs:=b.xs) (ys:=b.ys) x.apart x.zero x.pair
  constructor
  · intro h
    have a := (List.nodup_cons.mp h.rows).2
    have l := (List.nodup_cons.mp h.cols).2
    have e : b.xs.length = b.ys.length := Nat.succ.inj h.square
    have free := ParityInsert.shrink_free x.nz x.freshCol (minor_free _ _ _ h.det)
    exact ⟨o.mp h.order,a,l,e,free_minor b.M _ _ a l e
      (ParityShieldDet.restrict free (fun i hi j hj => (x.sch _ hi _ hj).symm)),pr.symm.trans h.bal⟩
  · intro h
    have a := List.nodup_cons.mpr ⟨x.freshRow,h.rows⟩
    have l := List.nodup_cons.mpr ⟨x.freshCol,h.cols⟩
    have e := congrArg Nat.succ h.square
    have free := ParityInsert.enlarge_free x.nz
      (ParityShieldDet.restrict (minor_free _ _ _ h.det) x.sch)
    exact ⟨o.mpr h.order,a,l,e,free_minor N _ _ a l e free,pr.trans h.bal⟩

theorem make (h : Live S t R v b) (u w : V → F)
    (row : (t k).1 ∉ b.xs) (col : (t k).2 ∉ b.ys)
    (same : ∀ j ∈ b.cs, S j (t k).1 = S j (t k).2)
    (z : b.q k = 0) (pair : b.a (t k).1 + b.a (t k).2 = 0) :
    Live S t R v (bordered t b k (ParityInsert.border b.M (t k).1 (t k).2 u w)) := by
  refine (pivot ⟨row,col,same,z,pair,ParityInsert.unit _ _ _ _ _,?_⟩).mpr h
  intro i hi j hj
  exact ParityInsert.recover _ _ _ (fun e => row (e ▸ hi)) (fun e => col (e ▸ hj))

theorem graft (h : Live S t R v b) (r d : V) (mask : V → Bool) (row : Bool)
    (off : mask d = false) (donor : if row then d ∈ b.xs else d ∈ b.ys) :
    Live S t R v {b with M := if row then turn (repair (turn b.M) r d mask)
                                      else repair b.M r d mask} := by
  let zero : V → V → F := fun _ _ => 0
  have rep : Represents zero [] [] [] b.xs b.ys b.M zero :=
    ⟨minor_free _ _ _ h.det,by simp,by simp⟩
  refine ⟨h.order,h.rows,h.cols,h.square,free_minor _ _ _ h.rows h.cols h.square ?_,h.bal⟩
  cases row
  · exact (ParityInsertFlow.graft rep (by simpa using donor) h.cols r off).pivot
  · exact (ParityInsertFlow.graft_row rep (by simpa using donor) r off).pivot

#print axioms floor_perm
#print axioms floor_points
#print axioms free_zero
#print axioms add_pair
#print axioms extend_order
#print axioms pair_gap
#print axioms order
#print axioms pivot
#print axioms make
#print axioms graft
end ParityProgressEdit
