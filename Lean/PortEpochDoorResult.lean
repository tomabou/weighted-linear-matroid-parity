import PortEpochDoorKeys
/-! The complete physical release mask. Uniform price per candidate
and per *direct* child; the outer event count is not multiplied by
the cost of inspecting all live cuts at full width. -/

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

open PortChart.Replay (hop)
open PortController (grand)
open ForestLine.Executable (Desk)
open PortEpoch.Physical.Sparse
open PortArm (slot owner pointer Directory)
variable {a : Desk F P}

open PortChart.Exit (Books)
variable {w : Books P} {S U V J : Nat} {lst ks : List Nat}

open PortGauge.Trim.Yard.Files (Home rootCell links)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortScanArena (Arena mark)
open PortRefresh (Plan)
open PortScrub (atStep atRun Step)
open StencilPort (header)
open PortFreshBank (Space)
open PortChart.Replay (Untouched)
open PortRoster (Roster)
open ParityPriceDigits (count)
variable {h : Harvest F P} {t : TensorBlocks.Table} {rr : Roster}
  {f past : Nat→Nat} {s : FiveStore.Store F} {routes : Nat→List Nat} {storage : Nat→Nat→List Nat}

open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files.Repair (Authority)
open PortGauge.Trim.Yard.Files (priceAt masks)
open PortGauge.Reroll (control)
open PortFreshBank (top)
open PortArm.Donor (Tagged)
open PortSeat (Locator Hooks)

open PortGauge.Trim.Yard.Files (zeroCell Saved)
open PortOwnerView (View)
open ForestLine.Executable (Frontline Book)
open PortChart.Exit (RoundInvariant)
namespace Bit
variable {old : Frontline F P} {d : Desk F P} {ds : Nat→Option Nat} {δ : Lex P}
open PortOwnerView (Floor layer atlas)
open PortChart.Exit.Reopen (Shell)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
variable {C Z : Nat}


def clear := block [.lit 26 1] ;;ₚ mux

theorem clearRun (sc:Scalars P) (u:Input F P) (hi:128≤T)
    (sz:x.index 1=N) (ptr:x.index 42=T) :
    ∃y,Runs sc u clear x y (7*N+5) ∧ Wires T N x y ∧ Pins T N 1 y := by
  let v:=setI x 26 1
  have ef:Wires T N x v:=⟨rfl,rfl,rfl,fun _ _ _=>set_ne _ _ (by omega)⟩
  obtain ⟨y,r,e,p⟩:=muxRun sc u (x:=v) hi sz ptr (C:=1) rfl
  exact ⟨_,((straight sc u x [.lit 26 1]).seq r).mono
    (by simp only [List.length_cons,List.length_nil];omega),ef.chain e,p⟩

structure Kept (x y:Ctrl F P) (p N:Nat) : Prop extends Same x y where
  same : ∀i,i<10∨49≤i→i<p∨p+N≤i→y.index i=x.index i
  table : y.index 47=p
  size : y.index 1=N

theorem Kept.frame (e:Kept x y (queueBase t u) (physical u.n)) : Frame t u x y :=
  ⟨e.toSame,fun i f l _ _=>e.same _ f (by omega)⟩

def read := arm ;;ₚ traverse ;;ₚ clear
def fee (N : Nat) (ls:List Nat) (ask:Nat→Bool) := 119*N+46+debit N ls ask

theorem fromBits (a : RoundInvariant sc u old w routes storage)
    (v : View old.desk d old.mark ds)
    (b : Valid t u R x s rr (w.tick old.desk old.mark δ) (d.bump δ) ds f past)
    (h : Floor x (physical u.n) R (vault u.n R) w)
    (m:k∈w.cs) (pay : w.falling old.desk old.mark k=true)
    (ptr : x.index (zeroCell R (physical u.n))=priceAt (vault u.n R) f k)
    (frame:Lens t u R x y (vault u.n R) w.cs.length)
    (init:Test y (queueBase t u) (physical u.n) (bitReal sc u old w k)) :
    ∃z,Runs sc u read y z (fee (physical u.n) w.cs.reverse (issues x w (ownerRow R u w k))) ∧
      Kept x z (queueBase t u) (physical u.n) ∧ z.index 42=mark u.n R ∧
      Mask z (queueBase t u) (physical u.n) u w k (requestDoor old w storage k) := by
  obtain ⟨_,_,low,space⟩:=extentBound b.plan.space b.plan.arena
  obtain ⟨j,r,e⟩:=armRun a v b h m ptr frame init
  have press : 128≤mark u.n R:=by unfold mark;omega
  have far : mark u.n R+2*physical u.n≤vault u.n R:=by
    have age:=b.bank.space.upper;unfold mark;omega
  have outside : queueBase t u+physical u.n≤mark u.n R:=by unfold mark;omega
  have tags:=cardsAt a v b e.pins (layer.low _ _ _)
    (fun i l=>e.fix i (by omega) (by omega) (fun _ _=>by unfold lane slot;omega)) e.start
  obtain ⟨q,s,g,out⟩:=walkRun sc u e.board tags (by rw [e.start,e.stop,List.length_reverse])
  have back := (g.keep 42 (by decide) (by omega)).trans e.mat
  obtain ⟨z,l,wire,done⟩:=clearRun sc u press ((g.keep 1 (by decide) (by omega)).trans e.size) back
  have fieldFrame : Same j z := ⟨wire.field.trans g.field,wire.res.trans g.res,
    fun i _=>congrFun (wire.val.trans g.vals) i⟩
  have same (i:Nat) (fi:i<10∨49≤i) (dist:i<queueBase t u∨queueBase t u+physical u.n≤i) :
      z.index i=x.index i:=by
    by_cases eq:∃j,j<physical u.n ∧ i=lane (mark u.n R) j
    · obtain ⟨j,hj,rfl⟩:=eq
      rw [done _ hj,lane,b.plan.dir.slots.name _ hj,Nat.add_comm]
    have f : ∀j,j<physical u.n→i≠lane (mark u.n R) j:=fun j l e=>eq ⟨j,l,e⟩
    rw [wire.fix _ (by omega) f,g.keep _ (by omega) (by omega),e.fix _ fi dist f]
  have marks := (wire.stable 42 (by decide) (by omega)).trans back
  refine ⟨_,(r.seq (s.seq l)).mono (by unfold fee;omega),
    ⟨e.toSame.trans fieldFrame,same,?_,(same 1 (by decide) (by omega)).trans b.plan.size⟩,marks,?_⟩
  · rw [wire.stable _ (by omega) (by omega),g.keep _ (by omega) (by omega)]
    exact e.board.base
  intro i hi
  rw [wire.stable _ (by omega) (by omega),out i hi,e.full i hi,←visibleBits a m pay (chosenBy a v b h m)]
  rw [_root_.or_assoc]
  exact or_congr Iff.rfl _root_.or_comm

def openDoor (t:TensorBlocks.Table) := bitmap t ;;ₚ read
def quote (N exposed : Nat) := 1300*N+300+exposed*(19*N+23)

theorem maskRun (a : RoundInvariant sc u old w routes storage)
    (v : View old.desk d old.mark ds)
    (b : Valid t u R x s rr (w.tick old.desk old.mark δ) (d.bump δ) ds f past)
    (h : Floor x (physical u.n) R (vault u.n R) w)
    (m:k∈w.cs) (pay : w.falling old.desk old.mark k=true)
    (ptr : x.index (zeroCell R (physical u.n))=priceAt (vault u.n R) f k) :
    ∃ask : Nat→Bool,(∀j∈w.cs,ask j=true↔Child w j k) ∧
      ∃z,Runs sc u (openDoor t) x z (quote (physical u.n) (w.cs.reverse.filter ask).length) ∧
        Kept x z (queueBase t u) (physical u.n) ∧ z.index 42=mark u.n R ∧
        Mask z (queueBase t u) (physical u.n) u w k (requestDoor old w storage k) := by
  obtain ⟨y,r,e,s⟩:=bitmapRun a v b m pay ptr
  obtain ⟨z,t,g,q,o⟩:=fromBits a v b h m pay ptr e s
  have len : w.cs.length≤physical u.n:=b.bank.short
  refine ⟨issues x w (ownerRow R u w k),chosenBy a v b h m,_,(r.seq t).mono ?_,g,q,o⟩
  unfold quote fee debit
  rw [List.length_reverse];omega

#print axioms maskRun
end Bit
end PortEpoch.Physical.Reader
