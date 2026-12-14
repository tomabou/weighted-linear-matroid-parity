import PortEpochDoorChild
/-! Add the terminal of the exposed page. It is the side *inside*
the winning mask, not the outside bud or an assumed row. -/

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

variable {M₀ : Nat}
def takeTip := block [.get 15 15] ;;ₚ fork (.le 15 10) (block [.mov 17 14]) (block [.mov 17 13])
def selectTip := (atStep 12 42 41 ;;ₚ block unpack) ;;ₚ (hop 15 13 1 ;;ₚ takeTip)
theorem takeRun (sc : Scalars P) (u : Input F P) (z : x.index 10=0)
    (l : x.index 13=(w.link k).1) (r : x.index 14=(w.link k).2)
    (b : x.index (x.index 15)=(w.sets k (w.link k).1).toNat) :
    ∃ y,Runs sc u takeTip x y 4 ∧ Print x y [] 11 35 ∧ y.index 17=w.tip k ∧ y.index 13=(w.link k).1 := by
  let a:=setI x 15 (x.index (x.index 15))
  have go:Runs sc u (block [.get 15 15]) x a 1:=straight sc u _ _
  cases e:w.sets k (w.link k).1 with
  | false =>
    have yes:test a (.le 15 10):=by rw [e] at b;change x.index (x.index 15)≤x.index 10;rw [b,z];decide
    let f:=after sc a [.mov 17 14]
    have m:Print x f [] 11 35:=
      Print.empty ⟨rfl,rfl,fun _ _=>rfl⟩ (fun i h=>by
        unfold f a;simp only [after,act];rw [set_ne _ _ (by omega),set_ne _ _ (by omega)])
    refine ⟨_,(go.seq (Runs.yes yes (straight sc u a [.mov 17 14]) _)).mono (by decide),m,?_,l⟩
    rw [Books.tip,e];exact r
  | true =>
    have no:¬test a (.le 15 10):=by rw [e] at b;change ¬x.index (x.index 15)≤x.index 10;rw [b,z];decide
    let f:=after sc a [.mov 17 13]
    have m:Print x f [] 11 35:=
      Print.empty ⟨rfl,rfl,fun _ _=>rfl⟩ (fun i h=>by
        unfold f a;simp only [after,act];rw [set_ne _ _ (by omega),set_ne _ _ (by omega)])
    refine ⟨_,(go.seq (Runs.no no (straight sc u a [.mov 17 13]) _)).mono (by decide),m,?_,l⟩
    rw [Books.tip,e];exact l


theorem selectTipRun (sc : Scalars P) (u : Input F P)
    (sz : x.index 1=physical u.n) (inputs : x.index 42=mark u.n R)
    (zero : x.index 10=0) (beg : 128≤x.index 23) (lo : 128≤R)
    (pointer : x.index (zeroCell R (physical u.n))=S)
    (data : Saved x (physical u.n) S M₀ T U w k q)
    (lc : 128≤S) (lm : 128≤M₀) (small : (w.link k).1<physical u.n) :
    ∃ y,Runs sc u selectTip x y (48*physical u.n+17) ∧
      Print x y [] 11 35 ∧ y.index 17=w.tip k ∧ y.index 13=(w.link k).1 := by
  obtain ⟨z,r,t⟩:=atRun sc u x 12 42 41 (by decide) (by decide)
  have c:Print x z [] 11 35:=
    Print.empty ⟨t.field,t.res,fun i _=>congrFun t.val _⟩ (fun _ a=>t.fix _ (by omega) (by omega))
  have point : z.index 12=zeroCell R (physical u.n):=by rw [t.sum,sz,inputs,mark,zeroCell];omega
  have copy : Saved z (physical u.n) S M₀ T U w k q:=
    data.move (fun _ l _=>t.fix _ (by omega) (by omega))
      (fun _ l _=>t.fix _ (by omega) (by omega)) (by unfold PortGauge.Deck.value;rw [t.val])
  obtain ⟨v,d,b,_,first,second,mask⟩:=readSlot sc u point
    ((c.high _ (by unfold zeroCell;omega)).trans pointer) copy lc
  obtain ⟨q,p,e,g,h,i,f⟩:=shift sc u v 15 13 1 (by decide) (by decide) (by decide)
  have br : Print v q [] 11 35:=
    Print.empty ⟨g,h,fun _ _=>congrFun e _⟩ (fun _ p=>f _ (by omega) (by omega))
  have chain:= (c.join b beg).join br beg
  have addr : q.index 15=M₀+(w.link k).1:=by rw [i,mask,first,Nat.mul_one]
  have bits : q.index (q.index 15)=(w.sets k (w.link k).1).toNat := by
    rw [addr,chain.high _ (by omega),data.bits _ small]
  obtain ⟨y,a,j,m⟩:=takeRun sc u ((chain.keepLow beg 10 (by decide) (by decide)).trans zero)
    ((f 13 (by decide) (by decide)).trans first) ((f 14 (by decide) (by decide)).trans second) bits
  rw [sz] at r
  rw [first] at p
  refine ⟨_,((r.seq d).seq (p.seq a)).mono (by omega),chain.join j beg,m⟩


#print axioms selectTipRun
end Bit
end PortEpoch.Physical.Reader
