import PortEpochDoorAncestor
/-! Derive the real-label cutoff and tracked axis end from the actual header. -/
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

open PortOwnerView (AwakeView)
namespace Awake



open PortChart.Exit.Station (father)
open PortSeat (handle)

def ranges (t : TensorBlocks.Table):=PortFreshBank.address t ;;ₚ
   (block [.mov 39 12,.lit 35 0] ;;ₚ hop 35 13 2 ;;ₚ hop 35 14 2)

theorem rangesRun (sc:Scalars P) (sp:Space t u x) :
    ∃y,Runs sc u (ranges t) x y (52*physical u.n+31) ∧ Quiet x y 10 40 ∧
      y.index 35=2*grand u ∧ y.index 39=extent t u ∧
      ∀i,21<i→i≠35→i≠39→y.index i=x.index i := by
  obtain ⟨z,r,e,_,main,cnt,raw⟩:=PortFreshBank.addressRun sc sp
  let b:=setI (setI z 39 (z.index 12)) 35 0
  have one :Runs sc u (block [.mov 39 12,.lit 35 0]) z b 2:=straight sc u z _
  obtain ⟨v,g,q,p₀,c,j,k⟩:=shift sc u b 35 13 2 (by decide) (by decide) (by decide)
  obtain ⟨y,h,q',p',c',a,l⟩:=shift sc u v 35 14 2 (by decide) (by decide) (by decide)
  have where₀ (i:Nat) (n:i≠35∧i≠11) : y.index i=b.index i :=
    (l _ (by omega) (by omega)).trans (k _ (by omega) (by omega))
  have where₁ (i:Nat) (low:i<10∨21<i) (n:i≠35) (m:i≠39) :y.index i=x.index i:=by
    rw [where₀ _ (by omega)]
    unfold b;rw [set_ne _ _ n,set_ne _ _ m,e.same _ low]
  have dur : v.index 14=u.m:=(k _ (by decide) (by decide)).trans raw
  have read : b.index 13=count u:=cnt
  have s:count u≤physical u.n:=sp.small
  have small : u.m≤physical u.n:=by have :=sp.legal;unfold physical;omega
  refine ⟨_,(r.seq (one.seq (g.seq h))).mono (by omega),
    ⟨q'.trans (q.trans e.val),p'.trans (p₀.trans e.field),c'.trans (c.trans e.res),
      fun i l=>where₁ _ (by omega) (by omega) (by omega)⟩,?_,
    (where₀ _ (by decide)).trans main,fun i h=>where₁ _ (.inr h)⟩
  rw [a,dur,j,read,show b.index 35=0 from rfl,grand];omega

def pieces := atStep 36 42 42 ;;ₚ block [.mov 37 36,.inc 37,.inc 37,.inc 37,.get 37 37,.get 36 36] ;;ₚ
    atStep 38 42 26 ;;ₚ atStep 40 36 13

theorem piecesRun (sc:Scalars P) (u:Input F P) (sz:x.index 1=N) (start:x.index 42=R+256*N)
    (lo:128≤R) (base:x.index (rootCell R N)=V)
    (door:x.index (PortOwnerView.index R N+1)=V+8*(N*N)) :
    ∃y,Runs sc u pieces x y (90*N+15) ∧ Quiet x y 11 41 ∧
      y.index 36=V ∧ y.index 37=V+8*(N*N) ∧ y.index 38=R+282*N ∧ y.index 40=V+13*N ∧
      ∀i,11≠i→i<36∨i=39∨40<i→y.index i=x.index i := by
  obtain ⟨z,r,e⟩:=atRun sc u x 36 42 42 (by decide) (by decide)
  have j:z.index 36=rootCell R N:=by rw [e.sum,start,sz,rootCell];omega
  have h:128≤rootCell R N:=by unfold rootCell;omega
  let b:=after sc z [.mov 37 36,.inc 37,.inc 37,.inc 37,.get 37 37,.get 36 36]
  have first : Runs sc u (block [.mov 37 36,.inc 37,.inc 37,.inc 37,.get 37 37,.get 36 36]) z b 6:=
    straight sc u z _
  have f : Quiet z b 36 38:=qblock sc z _ (by decide)
  have val : b.index 36=V:=by
    unfold b;simp only [after,act,set_eq,set_ne _ _ (by decide:36≠37)]
    rw [j];repeat rw [set_ne _ _ (by omega)]
    rw [e.fix _ (by omega) (by omega),base]
  have room : b.index 37=V+8*(N*N):=by
    unfold b;simp only [after,act,set_eq,set_ne _ _ (by decide:37≠36)]
    rw [j];repeat rw [set_ne _ _ (by omega)]
    rw [e.fix _ (by omega) (by omega)];exact door
  obtain ⟨v,m,k⟩:=atRun sc u b 38 42 26 (by decide) (by decide)
  obtain ⟨y,q,l⟩:=atRun sc u v 40 36 13 (by decide) (by decide)
  have s (i:Nat) (lo:i<11∨40<i) :b.index i=x.index i:=(f.same _ (by omega)).trans
    (e.fix _ (by omega) (by omega))
  have b₁:b.index 1=N:=(s _ (by decide)).trans sz
  have v₁:v.index 1=N:=(k.fix _ (by decide) (by decide)).trans b₁
  have keep (i:Nat) (a:11≠i) (b:i<36∨i=39∨40<i) : y.index i=x.index i:=by
    rw [l.fix _ (by omega) (by omega),k.fix _ (by omega) (by omega),f.same _ (by omega),
      e.fix _ (by omega) (by omega)]
  refine ⟨_,(r.seq (first.seq (m.seq q))).mono (by omega),⟨l.val.trans (k.val.trans (f.vals.trans e.val)),
      l.field.trans (k.field.trans (f.field.trans e.field)),l.res.trans (k.res.trans (f.res.trans e.res)),
      fun i a=>keep _ (by omega) (by omega)⟩,
    (l.fix _ (by decide) (by decide)).trans ((k.fix _ (by decide) (by decide)).trans val),
    (l.fix _ (by decide) (by decide)).trans ((k.fix _ (by decide) (by decide)).trans room),?_,?_,keep⟩
  · rw [l.fix _ (by decide) (by decide),k.sum,s _ (by decide),start,b₁];omega
  rw [l.sum,k.fix _ (by decide) (by decide),val,v₁];omega

#print axioms piecesRun
end Awake
end Bit
end PortEpoch.Physical.Reader
