import PortEpochDoorRaster
import PortEpochSeek
/-! Assemble a dense N-word bitmap in one pass of N steps to clear
and a descending pass of g including the real endpoints. -/
namespace PortEpoch.Physical.Reader
open Lean.Grind ParityCode ParityPrice ParityMachine
open PortChart hiding physical
open PortBill (physical)
open PeelArray (Block)
open PortChart.Exit (Harvest)
open ParityBud (ends)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P}
  {i j k r N n A B T R g q p : Nat} {L M : List Nat}

variable {p₀ : P}
namespace Bit


def erase := loop (.le 47 23) (block [.save 23 10,.inc 23])
def restore := block [.mov 23 41] ;;ₚ PortChart.Replay.hop 23 13 2
def raster := erase ;;ₚ restore ;;ₚ draw

theorem eraseRun (sc : Scalars P) (u : Input F P) (lo : 128≤B)
    (zero : x.index 10=0) (beg : x.index 23=B) (last : x.index 47=B+n) :
    ∃y, Runs sc u erase x y (4*n+1) ∧ Along x y B (B+n) ∧
      y.value=x.value ∧ ∀i,B≤i→i<B+n→y.index i=0 := by
  induction n generalizing x B with
  | zero =>
    have eq : test x (.le 47 23):=by rw [test,last,beg];omega
    exact ⟨_,Runs.stop _ _ eq _,Along.diag _ _,rfl,fun i l h=>False.elim (by omega)⟩
  | succ n ih =>
    have ne : ¬test x (.le 47 23):=by rw [test,last,beg];omega
    let v:=setI x B 0
    let y:=setI v 23 (B+1)
    have b : v.index 23=B:=(set_ne _ _ (by omega)).trans beg
    have one : Runs sc u (block [.save 23 10,.inc 23]) x y 2:=by
      have r:=straight sc u x [.save 23 10,.inc 23]
      change Runs _ _ _ _ (setI (setI x (x.index 23) (x.index 10)) 23
        ((setI x (x.index 23) (x.index 10)).index 23+1)) _ at r
      rw [beg,zero] at r
      change Runs _ _ _ _ (setI v 23 (v.index 23+1)) _ at r
      rw [b] at r;exact r
    have w:Along x y B (B+1):=by
      refine ⟨⟨rfl,rfl,fun _ _=>rfl⟩,?_⟩
      intro i l h; unfold y v;rw [set_ne _ _ (by omega),set_ne _ _ (by omega)]
    obtain ⟨z,r,f,e,h⟩:=ih (B:=B+1) (x:=y) (by omega)
      ((w.lock 10 (by omega) (by decide)).trans zero) (set_eq _ _ _)
      (by rw [w.keep _ (by decide) (by omega),last];omega)
    refine ⟨_,(Runs.again ne one r).mono (by omega),⟨w.toSame.trans f.toSame,?_⟩,e,?_⟩
    · intro i a q
      exact (f.keep _ a (by omega)).trans (w.keep _ a (by omega))
    intro i l p
    by_cases atB:i=B
    · subst i
      rw [f.keep _ (by omega) (by omega)]
      unfold y v;rw [set_ne _ _ (by omega),set_eq]
    exact h i (by omega) (by omega)

structure Render (x y : Ctrl F P) (B n : Nat) : Prop extends Same x y where
  keep : ∀i,i<10 ∨ 35≤i → i<B ∨ B+n≤i → y.index i=x.index i

theorem rasterRun (sc : Scalars P) (u : Input F P) (lo : 128≤B)
    (zero : x.index 10=0) (beg : x.index 23=B) (last : x.index 47=B+n)
    (nb : x.index 41=B) (fit : 2*x.index 13≤n) :
    ∃y, Runs sc u raster x y (24*n+9) ∧ Render x y B n ∧
      Test y B n (labels sc (x.index 13) (x.value 10)) := by
  obtain ⟨v,r,a,va,blank⟩:=eraseRun sc u lo zero beg last
  let q:=setI v 23 (v.index 41)
  have go : Runs sc u (block [.mov 23 41]) v q 1:=straight sc u v _
  obtain ⟨w,s,val,field,res,dest,safe⟩:=shift sc u q 23 13 2 (by decide) (by decide) (by decide)
  have cnt:q.index 13=x.index 13:=(set_ne _ _ (by decide)).trans (a.lock _ (by omega) (by decide))
  have cur:q.index 23=B:=(set_eq _ _ _).trans ((a.keep _ (by decide) (by omega)).trans nb)
  have entry:w.index 13=x.index 13:=(safe _ (by decide) (by decide)).trans cnt
  have eq:w.value=x.value:=val.trans va
  have stable (i:Nat) (fixed : i<10 ∨ 35≤i ∨ i=10) : w.index i=v.index i :=
    (safe _ (by omega) (by omega)).trans (set_ne _ _ (by omega))
  obtain ⟨z,t,l,_,result⟩:=drawRun (x:=w) sc u lo
    ((stable 10 (by decide)).trans ((a.lock _ (by omega) (by decide)).trans zero))
    (by rw [entry,dest,cnt,cur];omega)
  rw [entry] at t l result
  rw [eq] at result
  rw [cnt] at s
  have same : Same v w:=⟨field,res,fun i _=>congrFun val i⟩
  refine ⟨_,(r.seq ((go.seq s).seq t)).mono (by omega),⟨(a.toSame.trans same).trans l.toSame,?_⟩,?_⟩
  · intro i e p; rw [l.keep _ (by omega) (by omega),stable _ (by omega),a.keep _ (by omega) p]
  intro i h
  by_cases k:i<2*x.index 13
  · exact result i k
  rw [l.keep _ (by omega) (by omega),stable _ (by omega),blank _ (by omega) (by omega)]
  exact ⟨fun m=>False.elim (m rfl),fun m=>False.elim (k (below _ _ _ m))⟩
#print axioms rasterRun
end Bit
end PortEpoch.Physical.Reader
