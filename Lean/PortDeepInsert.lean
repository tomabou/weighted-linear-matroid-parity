import PortSwingLookup
import PortDeepAwake
namespace PortDeep
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open ForestLine.Executable (Desk Frontline Book)
open PortArm (owner slot Directory)
open PortArm.Donor (Tagged)
open PortRoster.Stem (encode)
open PortChart.Exit (Books velocity)
open PortScanArena (mark Arena)
open PortChart.Replay (Untouched hop hopRun jumped)
open PortScrub (Start atStep atRun roles tags)
open PortClockShift (code)
open PortDeadlineMerge (key)
open PortLaunch.Records (ptr)
open ParityGuard (Role)
open ParityPrice (Lex)
set_option maxHeartbeats 1400000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E J K L M N R S T U V W X Y Z : Nat}
  {f : Frontline F P} {w : Books P} {s : Book P} {δ : Lex P}
  {a : Desk F P} {tag : Nat→Option Nat}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P}
open PortChart.Exit (Network Ports reverseRole)
open PortChart.Exit.Reopen (H)
open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files (mirror)
open PortGauge.Trim.Yard.Files.Repair (Mirror role)
open PortRefresh.Raw (decode decodeCode changeRaw)
open PortClockShift (changeOne)
open PortGauge.Trim.Yard.Files.Repair (Registry Root readCmd readRun readFee)
open PortGauge.Trim.Yard.Files.Repair (Ready)
open PortGauge.Trim.Yard.Files (priceAt)
open FiveStore (Store)
variable {b : Desk F P} {labels : Nat→Option Nat} {rr : PortRoster.Roster}
  {book : Books P} {num past : Nat→Nat} {st : Store F}
open PortEpoch.Later (Live Toll)
open PortChart.Exit.SignedSweep (Pulse Flags)
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {e₁ : Store F} {X₁ : PortPrefix.Book F P} {g₁ : Live t sc u X₁ x}

open PortSwing (read plusRun Point)
open PortRefresh (twin twinRun)

def bumpCmd := ((atStep 13 30 8 ;;ₚ atStep 12 36 282) ;;ₚ
  (atStep 22 36 55 ;;ₚ block [.get 22 22])) ;;ₚ (hop 12 22 2 ;;ₚ hop 13 22 2)
def install (t : Table) := (readCmd t ;;ₚ bumpCmd) ;;ₚ (twin false ;;ₚ twin false)

theorem bumpRun (sc : Scalars P) (u : Input F P)
    (reg : Root x R N V d) (lo : 128≤R) (saved : x.index (R+55*N)=2*k)
    (small : 2*k+1<N) :
    ∃y,Runs sc u bumpCmd x y (370*N+18) ∧ Untouched x y 10 48 ∧
      y.index 12=ptr (R+282*N) (2*k) ∧ y.index 13=ptr (base V N) (2*k) := by
  obtain ⟨a,r₁,g⟩:=atRun sc u x 13 30 8 (by decide) (by decide)
  obtain ⟨b,r₂,h⟩:=atRun sc u a 12 36 282 (by decide) (by decide)
  obtain ⟨c,r₃,l⟩:=atRun sc u b 22 36 55 (by decide) (by decide)
  obtain ⟨e,r₄,m,grab⟩:=read sc u c 22
  have n:=(Point.step l).trans m
  rw [l.sum,h.fix _ (by decide) (by decide),g.fix _ (by decide) (by decide),reg.base,
    h.fix _ (by decide) (by decide),g.fix _ (by decide) (by decide),reg.dim,Nat.mul_comm N,
    l.fix _ (by omega) (by omega),h.fix _ (by omega) (by omega),g.fix _ (by omega) (by omega),
    saved] at grab
  obtain ⟨v,r₅,q,src⟩:=plusRun sc u e 12 22 2 (by decide) (by decide) (by decide)
  obtain ⟨y,r₆,s,toE⟩:=plusRun sc u v 13 22 2 (by decide) (by decide) (by decide)
  rw [reg.dim] at r₁
  rw [g.fix _ (by decide) (by decide),reg.dim] at r₂
  rw [h.fix _ (by decide) (by decide),g.fix _ (by decide) (by decide),reg.dim] at r₃
  rw [grab] at r₅
  rw [q.same _ (by decide) (by decide),grab] at r₆
  refine ⟨y,(((r₁.seq r₂).seq (r₃.seq r₄)).seq (r₅.seq r₆)).mono (by omega),
    ⟨fun i p=>(s.same i (by omega) (by omega)).trans ((q.same i (by omega) (by omega)).trans
      ((n.same i (by omega) (by omega)).trans ((h.fix i (by omega) (by omega)).trans
        (g.fix i (by omega) (by omega))))),
    s.field.trans (q.field.trans (n.field.trans (h.field.trans g.field))),
    s.val.trans (q.val.trans (n.val.trans (h.val.trans g.val))),
    s.res.trans (q.res.trans (n.res.trans (h.res.trans g.res)))⟩,?_,?_⟩
  · rw [s.same _ (by decide) (by decide),src,grab,n.same _ (by decide) (by decide),
      h.sum,g.fix _ (by decide) (by decide),g.fix _ (by decide) (by decide),reg.base,reg.dim]
    unfold ptr;omega
  rw [toE,q.same _ (by decide) (by decide),q.same _ (by decide) (by decide),grab,
    n.same _ (by decide) (by decide),h.fix _ (by decide) (by decide),g.sum,reg.mine,reg.dim]
  unfold ptr base;omega

structure Inserted (x y : Ctrl F P) (n R k : Nat) : Prop where
  ix : ∀i,i<10 ∨ 48<i → y.index i=x.index i
  field : y.field=x.field
  res : y.result=x.result
  val : ∀i,i<ptr (base (vault n R) (physical n)) (2*k) ∨
    ptr (base (vault n R) (physical n)) (2*k)+4≤i → y.value i=x.value i
  read : ∀j,j=2*k ∨ j=2*k+1→key y (ptr (base (vault n R) (physical n)) j)=
    key x (ptr (PortShadow.base n R) j)

theorem Inserted.frame (a : Inserted x y n R k) (bound : 2*k+1<physical n) : Frame x y R n :=
  ⟨a.ix,a.field,a.res,fun i _ m=>a.val i (by unfold ptr;omega)⟩

#print axioms bumpRun
#print axioms Inserted.frame

end PortDeep
