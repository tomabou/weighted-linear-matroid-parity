import PortSeedThreshold

/-! Store the physically clipped continuation and retain the stack floor. -/
namespace PortSeedThreshold
open Lean.Grind PortChart ParityCode ParityMachine
open PortIndexSafeLoop (Entered)
open PortIndexFootprint (Safe)
open FiveScanIndex (Tree depth)
open PortIndexPacket (price)
open PortIndexThreshold (limit)
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] [OrderedAdd P] {sc : Scalars P} {u : Input F P} {x y : Ctrl F P}
  {foot : Nat → Prop} {f : Nat → Nat} {t : Tree Nat Nat} {k m d : Nat} {a b : Ctrl F P}
open ParityPrice (Lex)
open FiveScanIndex (Good items)

def install : List Atom :=
  [.mov 87 93,.mov 94 101,.inc 94,.inc 94,.inc 94,.inc 94,.save 94 86]

structure Posted (x y : Ctrl F P) : Prop where
  output : y.index (x.index 101+4)=x.index 86
  keep : ∀ i,i≠87 → i≠94 → i≠x.index 101+4 → y.index i=x.index i
  floor : y.index 87=x.index 93
  value : y.value=x.value
  field : y.field=x.field
  result : y.result=x.result

theorem post (hi : 128≤x.index 101) : Posted x (after sc x install) := by
  have eq : x.index 101+1+1+1+1=x.index 101+4 := by omega
  refine ⟨?_,?_,?_,rfl,rfl,rfl⟩
  · simp [install,after,act,setI,put,eq]
  · intro i s e n
    simp [install,after,act,setI,put,eq,n,s,e]
  simp [install,after,act,setI,put,eq,show 87≠x.index 101+4 by omega]

structure Edited (x y : Ctrl F P) (m d : Nat) : Prop where
  keep : ∀ i,i<50 ∨ 101≤i ∧ (i<m ∨ x.index 87+2*d≤i) → i≠x.index 101+4 → y.index i=x.index i
  val : ∀ i,i≠7 → i≠8 → i≠9 → y.value i=x.value i
  field : y.field=x.field
  res : y.result=x.result
  floor : y.index 87=x.index 87
  step : y.index 101=x.index 101
  speaker : y.index 100=source x

theorem Posted.commit (p : Shifted x a) (q : PortIndexCutAll.Fixed m d a b)
    (h : Posted b y) (g : 128≤x.index 101) (n : 128≤m)
    (cs : Safe foot k f b.index t (b.index 86))
    (good : ∀ i,foot i → 128≤i ∧ i≠x.index 101+4) :
    Edited x y m d ∧ y.index 60=b.index 60 ∧
    Safe foot k f y.index t (root y) := by
  have eq := (q.words 101 (by omega)).trans (p.keep 101 (by decide))
  have nx := (h.keep 101 (by decide) (by decide) (by omega)).trans eq
  have child : root y=b.index 86 := by rw [root,nx,←eq,h.output]
  refine ⟨⟨?_,fun i v w e => (congrFun h.value i).trans
    ((q.price i v w e).trans (p.value i v w e)),h.field.trans (q.field.trans p.field),
    h.result.trans (q.result.trans p.result),h.floor.trans (q.floor.trans p.floor),nx,
    (h.keep 100 (by decide) (by decide) (by omega)).trans
      ((q.words 100 (by omega)).trans p.parent)⟩,h.keep 60 (by decide) (by decide) (by omega),?_⟩
  · intro i r e
    refine (h.keep _ (by omega) (by omega) (by omega)).trans
      ((q.words _ ?_).trans (p.keep _ (by omega)))
    rw [p.floor];omega
  rw [child]
  exact cs.transport (Nat.le_refl _) (fun i _ _ w => h.keep _ (by have := good i w;omega)
    (by have := good i w;omega) (by have := good i w;omega)) (fun _=>id)

def program := offset ;;ₚ PortIndexLower.program ;;ₚ block install

def clipped (z : FiveScan.Task Nat Nat (Lex P) F) (sender : Nat) (direct : Bool)
    (tree : Tree Nat Nat) :=
  FiveScanIndex.upper z.g.block (FiveScanFast.upper z sender direct)
    (FiveScanIndex.lower z.g.block (FiveScanFast.lower z sender) tree)

theorem run (z : FiveScan.Task Nat Nat (Lex P) F) (direct : Bool)
    (sender : Nat) (record : 128≤x.index 101) (selected : source x=sender)
    (real : 128≤sender) (tag : x.index sender=k+1)
    (low : 128≤m) (alloc : x.index 60=m) (fits : m+4*depth t≤x.index 87)
    (cur : Safe foot m z.g.block x.index t (root x))
    (good : ∀ i,foot i → 128≤i ∧ i≠x.index 101+4)
    (fresh : ∀ i,m≤i → i<m+4*depth t → foot i)
    (cap : z.cap=none) (fee : price x sender=z.g.h sender)
    (keys : ∀ i∈items t, 128≤i ∧ price x i=z.g.h i)
    (sorted : (items t).Pairwise (fun i j => z.g.h i≤z.g.h j)) (ok : Good z.g.block t) :
    ∃ y shift, Runs sc u program x y (75*depth t+33) ∧ shift≤4*depth t ∧
      y.index 60=m+shift ∧ Edited x y m (depth t) ∧
      Safe foot (m+shift) z.g.block y.index (clipped z sender direct t) (root y) := by
  obtain ⟨a,e,p,h⟩ := enter (sc:=sc) (u:=u) record (by omega) (selected.symm ▸ tag) low
    (by omega) cur (fun i j=>(good i j).1)
  have hi : a.index 93=a.index 87 := p.stack.trans p.floor.symm
  have key : limit a= -z.g.h sender := by rw [p.bound,selected,fee]
  have keeps (i) (g : i∈items t) : price a i=z.g.h i := by
    obtain ⟨l,v⟩ := keys i g
    rw [←v,price,price,p.value _ (by omega) (by omega) (by omega),
      p.value _ (by omega) (by omega) (by omega)]
  obtain ⟨b,k,r,c,f,w,q⟩ :=
    PortIndexSafeFastCut.runNoCap (sc:=sc) (u:=u) z sender direct h
      (p.alloc.trans alloc) hi (by rw [p.floor];exact fits) fresh cap key keeps sorted ok
  have pos := (q.words 101 (by omega)).trans (p.keep 101 (by decide))
  have written := post (sc:=sc) (x:=b) (by omega)
  obtain ⟨d,lo,s⟩ := written.commit p q record low w good
  exact ⟨_,k,(e.seq (r.seq (straight sc u b install))).mono
    (by change 24+(75*depth t+2+7)≤_;omega),c,lo.trans f,d,s⟩

#print axioms post
#print axioms Posted.commit
#print axioms run

end PortSeedThreshold
