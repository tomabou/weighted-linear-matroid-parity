import PortDeepBud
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
open PortRefresh (Freshened emit emitRun)
open PortShadow (prefresh prefreshRun route routeRun plant plantRun)
variable {ys : List Nat}
structure Sprouted (x y : Ctrl F P) (m n R k : Nat) : Prop where
  keep : ∀ i,i<10 ∨ 23<i → y.index i=x.index i
  field : y.field=x.field
  res : y.result=x.result
  val : ∀ i,i<ptr (PortShadow.base n R) (2*k) ∨ ptr (PortShadow.base n R) (2*k)+4≤i →
    i<ptr (base (vault n R) (physical n)) (2*k) ∨
      ptr (base (vault n R) (physical n)) (2*k)+4≤i → y.value i=x.value i
  phases : ∃z,Freshened x z m (ptr (PortShadow.base n R) (2*k)) ∧
    Freshened z y m (ptr (base (vault n R) (physical n)) (2*k))

theorem sproutRun (sc : Scalars P) (sp : PortFreshBank.Space t u x)
    (ar : Arena t u R x) (raw : PortFreshBank.Stored t u x (k::ys))
    (size : x.index 1=physical u.n) (gate : x.index 25=m)
    (small : m<physical u.n) (fresh : 2*k+1<physical u.n) (wide : 128≤header t)
    (reg : x.index (R+298*physical u.n)=vault u.n R) :
    ∃y,Runs sc u (sprout t) x y (1034*physical u.n+239) ∧
      Sprouted x y (ptr (queueBase t u) m) u.n R k := by
  obtain ⟨z,r,e⟩:=plantRun sc sp ar raw size gate small fresh wide
  have h:=PortFreshBank.before t u
  have lo:=(PortRole.space ar wide).2.2
  have q:=e.keep _ (show header t+1<10∨23<header t+1 by omega)
  have sp' : PortFreshBank.Space t u z :=
    ⟨⟨(e.keep _ (by omega)).trans sp.dim,(e.keep _ (by omega)).trans sp.pairs,
       sp.small,by rw [q];exact sp.room⟩,(e.keep _ (by omega)).trans sp.rank,
       by rw [q];exact sp.high,sp.even,sp.legal⟩
  have ar' : Arena t u R z :=
    ⟨ar.above,by rw [q];exact ar.safe,
      (e.keep _ (by unfold PortFreshBank.top;omega)).trans ar.first,
      (e.keep _ (by unfold PortFreshBank.top;omega)).trans ar.last⟩
  obtain ⟨y,s,j⟩:=shootsRun sc sp' ar' (raw.keep (fun i l _=>e.keep i (by omega)))
    ((e.keep 1 (by decide)).trans size) ((e.keep _ (by decide)).trans gate) small fresh wide
    ((e.keep _ (by omega)).trans reg)
  exact ⟨y,(r.seq s).mono (by omega),fun i b=>(j.keep i b).trans (e.keep i b),
    j.field.trans e.field,j.res.trans e.res,fun i b c=>(j.vals i c).trans (e.vals i b),
    z,e,j⟩

#print axioms sproutRun

end PortDeep
