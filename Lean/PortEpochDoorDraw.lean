import PortEpochDoorStage
/-! The physical winner→endpoint bitmap chain. The argument Ledger is
used only in the proof, not as data to the machine. -/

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

def rawBitmap := root ;;ₚ code ;;ₚ raster

theorem rawRun (sc : Scalars P) (h : Panel u a x (physical u.n) (mark u.n R) p)
    (sz : x.index 1=physical u.n) (beg : x.index 23=p) (last : x.index 47=p+physical u.n)
    (lo : 128≤R) (ready : Charged u a (w.stalk k))
    (pointer : x.index (zeroCell R (physical u.n))=S)
    {M₀ : Nat} (data : Saved x (physical u.n) S M₀ T U w k q)
    (lc : 128≤S) (lm : 128≤M₀) (small : (w.link k).1<physical u.n) :
    ∃ y,Runs sc u rawBitmap x y (87*physical u.n+49) ∧
      Render x y p (physical u.n) ∧
      Test y p (physical u.n) (labels sc (grand u) (amount a (w.stalk k))) := by
  have zero:=h.zero
  have goal:=h.space
  have lower:=h.low
  obtain ⟨v,r,e,c⟩:=rootRun sc u sz h.pointer zero (by omega) lo pointer data lc lm small
  have atV : v.index 23=p:=e.endAt.trans beg
  obtain ⟨z,s,g,cnt,amount⟩:=codeRun sc (h.copy e (by omega) (by omega)) c ready atV
  have s₀:=e.join g (by omega)
  have z₀ : z.index 23=p:=s₀.endAt.trans beg
  have guard := s₀.keepLow (by omega)
  obtain ⟨y,l,f,b⟩:=rasterRun sc u lower ((guard 10 (by decide) (by decide)).trans zero) z₀
    ((guard 47 (by decide) (by decide)).trans last) ((guard 41 (by decide) (by decide)).trans h.price)
    (by rw [cnt];exact ready.budget)
  rw [cnt,amount] at b
  refine ⟨_,(r.seq (s.seq l)).mono (by omega),⟨s₀.toSame.trans f.toSame,?_⟩,b⟩
  intro i t n
  rw [f.keep _ t n]
  exact s₀.keep _ (by omega) (by omega) (by omega) (by omega)

def bitmap (t : TensorBlocks.Table) := locate t ;;ₚ rawBitmap

structure Lens (t : TensorBlocks.Table) (u : Input F P) (R : Nat) (x y : Ctrl F P)
    (V d : Nat) : Prop extends Same x y where
  same : ∀i,i<10∨49≤i→i<queueBase t u∨queueBase t u+physical u.n≤i→y.index i=x.index i
  shelf : y.index 35=V+8*physical u.n
  price : y.index 41=queueBase t u
  marks : y.index 42=mark u.n R
  twice : y.index 44=2*grand u
  stop : y.index 46=V+8*physical u.n+4*d

theorem bitmapRun (a : RoundInvariant sc u old w routes storage)
    (v : View old.desk d old.mark ds)
    (b : Valid t u R x s rr (w.tick old.desk old.mark δ) (d.bump δ) ds f past)
    (m : k∈w.cs) (pay : w.falling old.desk old.mark k=true)
    (ptr : x.index (zeroCell R (physical u.n))=priceAt (vault u.n R) f k) :
    ∃y, Runs sc u (bitmap t) x y (887*physical u.n+169) ∧
      Lens t u R x y (vault u.n R) w.cs.length ∧
      Test y (queueBase t u) (physical u.n) (bitReal sc u old w k) := by
  have p:=b.plan
  obtain ⟨pos,fit,lo,le⟩:=extentBound p.space p.arena
  have age:=b.bank.space.upper
  have high:128≤R:=by omega
  have top : queueBase t u+physical u.n≤mark u.n R:=by unfold mark;omega
  have press : 128≤mark u.n R:=by omega
  obtain ⟨z,r,e,live⟩:=locateRun sc p.space p.arena p.size b.reg
  have h : Panel u (d.bump δ) z (physical u.n) (mark u.n R) (queueBase t u):=by
    refine ⟨p.space.even,pos,fit,top,lo,live.zero,live.price,live.marks,live.cnt,live.twice,
      p.dir.copy (fun j l _=>e.same _ (by omega)),p.bound,?_⟩
    intro i l
    rw [e.vals]
    exact congrArg Lex.aux (p.prices i l)
  obtain ⟨g,eq⟩:=charged (δ:=δ) a m pay p.space.legal v
  have slot := b.bank.data k m
  obtain ⟨ls,_,lm,_⟩:=b.bank.interval m
  have link:(w.link k).1∈(d.bump δ).shelf.axes:=by
    change (w.link k).1∈d.shelf.axes
    rw [v.shelf];exact (a.mounted.st.escrow.toNetwork.axes m).1
  obtain ⟨y,l,f,bits⟩:=rawRun (w:=w.tick old.desk old.mark δ) sc h
    ((e.same 1 (by decide)).trans p.size) live.first live.mask high g
    ((e.same _ (by unfold zeroCell;omega)).trans ptr)
    (slot.move (fun i l _=>e.same i (by omega)) (fun i l _=>e.same i (by omega))
      (by unfold PortGauge.Deck.value;rw [e.vals])) (by omega) (by omega) (p.bound _ link)
  change Test y _ _ (labels sc (grand u) (amount (d.bump δ) (w.stalk k))) at bits
  rw [eq] at bits
  refine ⟨_,(r.seq l).mono (by omega),⟨(show Same x z from ⟨e.field,e.res,fun j _=>congrFun e.vals j⟩).trans f.toSame,?_,
    (f.keep _ (by decide) (by omega)).trans live.cards,(f.keep _ (by decide) (by omega)).trans live.price,
    (f.keep _ (by decide) (by omega)).trans live.marks,(f.keep _ (by decide) (by omega)).trans live.twice,
    (f.keep _ (by decide) (by omega)).trans live.endAt⟩,bits⟩
  intro i m h
  exact (f.keep _ (by omega) h).trans (e.same _ m)

#print axioms rawRun
#print axioms bitmapRun
end Bit
end PortEpoch.Physical.Reader
