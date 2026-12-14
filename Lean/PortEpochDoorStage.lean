import PortEpochDoorRoot
/-! Obtain the winning bud from a pointer in the actual cap register.
The selected card is read by three ordinary indirect loads. -/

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

variable {M₀ : Nat}
theorem rootRun (sc : Scalars P) (u : Input F P)
    (sz : x.index 1=physical u.n) (inputs : x.index 42=mark u.n R)
    (zero : x.index 10=0) (beg : 128≤x.index 23) (lo : 128≤R)
    (pointer : x.index (zeroCell R (physical u.n))=S)
    (data : Saved x (physical u.n) S M₀ T U w k q)
    (lc : 128≤S) (lm : 128≤M₀) (small : (w.link k).1<physical u.n) :
    ∃ y,Runs sc u root x y (48*physical u.n+17) ∧
      Print x y [] 11 35 ∧ y.index 34=w.stalk k := by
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
  obtain ⟨y,a,j,m⟩:=sideRun sc u ((chain.keepLow beg 10 (by decide) (by decide)).trans zero)
    ((f 13 (by decide) (by decide)).trans first) ((f 14 (by decide) (by decide)).trans second) bits
  rw [sz] at r
  rw [first] at p
  refine ⟨_,((r.seq d).seq (p.seq a)).mono (by omega),chain.join j beg,m⟩

def seat := block [.mov 20 42] ;;ₚ hop 20 34 2
def code := seat ;;ₚ load ;;ₚ priceSeek
theorem codeRun (sc : Scalars P) (h : Panel u a x N T p)
    (atIx : x.index 34=i) (ready : Charged u a i)
    (head : x.index 23=p) :
    ∃ y, Runs sc u code x y (15*N+23) ∧
      Print x y [] 11 35 ∧ y.index 13=grand u ∧ y.value 10=amount a i := by
  let w:=after sc x [.mov 20 42]
  obtain ⟨y,r,e,b,f,m,g⟩:=shift sc u w 20 34 2 (by decide) (by decide) (by decide)
  have n : w.index 34=i:=atIx
  have same : Print x y [] 11 35 := by
    refine Print.empty ⟨b,f,fun _ _=>congrFun e _⟩ ?_
    intro j work
    rw [g _ (by omega) (by omega)]
    exact set_ne _ _ (by omega)
  have pos : y.index 20=slot T i := by
    rw [m,n]; change x.index 42+i*2=_
    rw [h.pointer,slot];omega
  have len : y.index 23=x.index 23 := same.endAt
  have low:=h.low;have top:=h.space
  have bound:=h.bound _ ready.point
  obtain ⟨z,t,d,who,reg,_⟩:=loadRun sc (h.copy same (by omega) (by omega)) pos bound (by omega)
  have chain:=same.join d (by omega)
  have amt:=h.copy chain (by omega) (by rw [chain.endAt,head];simp;omega)
  obtain ⟨v,s,q,_,col,fee⟩:=priceRun (a:=a) sc u who reg amt.count bound
    (h.bound _ ready.here) (by rw [amt.price,amt.scores _ ready.point]) (by rw [amt.price,amt.scores _ ready.here])
  rw [n] at r
  exact ⟨_,(((straight sc u x [.mov 20 42]).seq r).seq (t.seq s)).mono (by simp only [List.length_cons,List.length_nil];omega),chain.join q (by omega),col,fee⟩

#print axioms rootRun
#print axioms codeRun
end Bit
end PortEpoch.Physical.Reader
