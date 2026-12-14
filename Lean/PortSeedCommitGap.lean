import PortSeedCommit
import PortIndexSafeFastCutGap

/-! Clone/stack gap invariant for the unmodified machine. -/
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

theorem runGap (z : FiveScan.Task Nat Nat (Lex P) F) (direct : Bool)
    (sender : Nat) (record : 128≤x.index 101) (selected : source x=sender)
    (real : 128≤sender) (tag : x.index sender=k+1)
    (caps : x.index 101+4<m) (low : 128≤m) (alloc : x.index 60=m) (fits : m+4*depth t≤x.index 87)
    (cur : Safe foot m z.g.block x.index t (root x))
    (good : ∀ i,foot i → 128≤i ∧ i≠x.index 101+4)
    (fresh : ∀ i,m≤i → i<m+4*depth t → foot i)
    (cap : z.cap=none) (fee : price x sender=z.g.h sender)
    (keys : ∀ i∈items t, 128≤i ∧ price x i=z.g.h i)
    (sorted : (items t).Pairwise (fun i j => z.g.h i≤z.g.h j)) (ok : Good z.g.block t) :
    ∃ y shift, Runs sc u program x y (75*depth t+33) ∧ shift≤4*depth t ∧
      y.index 60=m+shift ∧ Edited x y m (depth t) ∧
      Safe foot (m+shift) z.g.block y.index (clipped z sender direct t) (root y) ∧
      (∀ i, m+8*depth t≤i → i<x.index 87 → y.index i=x.index i ∧ y.value i=x.value i) := by
  obtain ⟨a,e,p,h⟩ := enter (sc:=sc) (u:=u) record (by omega) (selected.symm ▸ tag) low
    (by omega) cur (fun i j=>(good i j).1)
  have hi : a.index 93=a.index 87 := p.stack.trans p.floor.symm
  have key : limit a= -z.g.h sender := by rw [p.bound,selected,fee]
  have keeps (i) (g : i∈items t) : price a i=z.g.h i := by
    obtain ⟨l,v⟩ := keys i g
    rw [←v,price,price,p.value _ (by omega) (by omega) (by omega),
      p.value _ (by omega) (by omega) (by omega)]
  obtain ⟨b,k,r,c,f,w,q,gap⟩ :=
    PortIndexSafeFastCut.runNoCapGap (sc:=sc) (u:=u) z sender direct h
      (p.alloc.trans alloc) hi (by rw [p.floor];exact fits) fresh cap key keeps sorted ok
  have pos := (q.words 101 (by omega)).trans (p.keep 101 (by decide))
  have written := post (sc:=sc) (x:=b) (by omega)
  obtain ⟨d,lo,s⟩ := written.commit p q record low w good
  refine ⟨_,k,(e.seq (r.seq (straight sc u b install))).mono
    (by change 24+(75*depth t+2+7)≤_;omega),c,lo.trans f,d,s,?_⟩
  intro i lo hi
  exact ⟨(written.keep i (by omega) (by omega) (by omega)).trans
    ((gap i lo (by rw [p.floor];exact hi)).trans (p.keep i (by omega))),
    d.val i (by omega) (by omega) (by omega)⟩


#print axioms runGap

end PortSeedThreshold
