import WordBasisBirth
import WordBasisReady
import WordSalaryGather
namespace WordRAM.Native.Birth
open Ordinary ParityCode PortController WordBootWeightSpec WordGram
open WordSize Low32.Seed
open PortChart (Job)
open Lean.Grind
open Low32.Salary.Gather (desc)
open Stitch (putAt before)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x : Ctrl F P} {L : Nat→Int}
  {J : Job F P} {b f r w m i j n K s : Nat}
  {H D : File b} {M : Nat→Int} {V : Store} {v : Coord→Int} {z : Int}

def unitStore (r w : Nat) : Store := fun i c =>
  if i<r*w+1 then Basis.vector w i c else 0

theorem bank {h : Mem b} (init : Table h (Basis.vector w) m r w) :
    Table h (unitStore r w) m r w := by
  have valid (t d k : Nat) (ht : t<r) (hd : d<w) :
      unitStore r w k (t,d)=Basis.vector w k (t,d) := by
    unfold unitStore
    split
    · rfl
    exact (ite_eq_right (show k≠Basis.addr w (t,d) by have := Basis.lim ht hd;omega)).symm
  refine ⟨?_,?_⟩
  · intro t ht k mk d hd
    rw [init.digits t ht k mk d hd,valid _ _ _ ht hd]
  intro t ht k mk l ml
  rw [init.matrix t ht k mk l ml]
  suffices ∀ds : List Nat, (∀d∈ds,d<w) →
      dot (Basis.vector w k) (Basis.vector w l) (ds.map (fun d=>(t,d)))=
      dot (unitStore r w k) (unitStore r w l) (ds.map (fun d=>(t,d))) from
    this _ (fun _ q=>List.mem_range.mp q)
  intro ds
  induction ds with
  | nil => exact fun _=>rfl
  | cons d ds ih =>
    intro all
    rw [List.map_cons,dot.eq_2,dot.eq_2,ih (fun l ml=>all l (List.mem_cons_of_mem _ ml)),
      valid _ _ _ ht (all d List.mem_cons_self),valid _ _ _ ht (all d List.mem_cons_self)]

def decodeAt (n w : Nat) (v : Nat→Int) (c : Coord) :=
  ((desc w n c).map v).getD 0

structure Supports (M : Nat→Int) (V : Store) (n s m w : Nat) (L : Nat→Int) : Prop where
  cover : n<s
  room : s+n≤m
  scalar : ∀j<n,M (s+j)=L j
  empty : ∀j<n,∀c,V (s+j) c=0
  low : ∀j<n,M (n-j)=0
  one : ∀j<n,∀c,V (n-j) c=decodeAt n w (unit j) c

theorem dropped (p : Supports M V n s m w L) :
    Supports (putAt M m z) (putAt V m v) n s (m+1) w L := by
  have := p.cover
  have := p.room
  refine ⟨p.cover,by omega,?_,?_,?_,?_⟩
  · intro j hj;rw [before _ _ (by omega),p.scalar j hj]
  · intro j hj c;rw [before _ _ (by omega),p.empty j hj]
  · intro j hj;rw [before _ _ (by omega),p.low j hj]
  intro j hj c;rw [before _ _ (by omega),p.one j hj]

theorem obtainTable (init : Launch.Seeded u L H D r w K) (space : grand u≤r*w) :
    TripleTable D (unitStore r w) (Launch.panel u L r w) (r*w+1+grand u) r w K ∧
    Supports (Launch.panel u L r w) (unitStore r w) (grand u) (r*w+1)
      (r*w+1+grand u) w (Launch.ext u L) := by
  have p := init.table
  refine ⟨⟨p.br,p.bw,bank init.filled.table,p.main,?_,p.size⟩,
    by omega,Nat.le_refl _,?_,?_,?_,?_⟩
  · intro i c;unfold unitStore;split;exact Basis.norm _ _ _;exact Nat.zero_le _
  · intro j hj;unfold Launch.panel Basis.mainStore
    rw [ite_eq_right (by omega)];simp only [Nat.add_sub_cancel_left,ite_eq_left hj]
  · intro j _ c;exact ite_eq_right (by omega)
  · intro j _;exact ite_eq_left (by omega)
  intro j hj c
  unfold unitStore decodeAt desc
  rw [ite_eq_left (by omega)]
  unfold Basis.vector Basis.addr
  by_cases test : c.1*w+c.2<grand u <;> simp only [test,ite_true,ite_false] <;> simp only [Option.map_some,Option.map_none,Option.getD_none,Option.getD_some,unit]
  · split <;> split <;> omega
  split <;> omega

def terms (J : Job F P) (s i : Nat) : Terms Nat :=
  let n := grand J.u
  [(s+i/2,home J i), (s+J.d.line,away J i), (n-i/2,base J i),
   (n-gate J i,edge J i), (n-J.d.line,away J i),
   (n-up J,-delta J i), (n-down J,-delta J i)]

theorem model {B : Nat} (caps : ∀j,(Launch.ext J.u L j).natAbs≤B) (bound : 3*B≤K)
    (supply : Supports M V (grand J.u) s m w (Launch.ext J.u L)) (ok : i<span J.u) :
    Linear.Rule V M m K 4 (terms J s i) 2 1 (scalar J L i)
      (decodeAt (grand J.u) w (result J i)) := by
  have a : i/2<grand J.u := by have := totalColumns J.u J.even;omega
  have c : J.d.line<grand J.u := by have := J.offer.line;unfold grand;omega
  have e := edge_bound J i
  have f : up J<grand J.u := by have := J.offer.row;unfold up grand;omega
  have g : down J<grand J.u := by have := J.offer.col;unfold down grand;omega
  have good := tiny J i
  have room := supply.room
  refine ⟨?_,?_,?_,le_trans (bounded caps _) bound,?_,by decide,by decide⟩
  · simp only [terms,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    have := supply.cover
    repeat' first | omega | constructor
  · simp only [terms,WordGram.row,supply.low _ a,supply.low _ c,supply.low _ e,supply.low _ f,
      supply.low _ g,supply.scalar _ a,supply.scalar _ c,scalar,total,away]
    ring
  · intro z
    simp only [terms,combination,supply.one _ a,supply.one _ c,supply.one _ e,supply.one _ f,
      supply.one _ g,supply.empty _ a,supply.empty _ c,away,decodeAt]
    cases desc w (grand J.u) z <;> simp only [Option.map_some,Option.map_none,Option.getD_none,
      Option.getD_some,result,bid] <;> ring
  intro z
  unfold decodeAt
  cases desc w (grand J.u) z with
  | none => exact Nat.zero_le _
  | some j =>
    change (result J i j).natAbs≤16
    have := resultSmall J i j;omega

#print axioms model
end WordRAM.Native.Birth
