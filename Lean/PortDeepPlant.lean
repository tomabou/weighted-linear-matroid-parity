import PortDeepInsert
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
open PortRefresh (twinRun)
theorem installRun (sc : Scalars P) (p : Ready t u R x st rr book b labels num past)
    (wide : 128≤header t) (saved : x.index (R+55*physical u.n)=2*k)
    (small : 2*k+1<physical u.n) :
    ∃ y,Runs sc u (install t) x y (800*physical u.n+90) ∧ Inserted x y u.n R k := by
  have lo:=(PortRole.space p.plan.arena wide).2.2
  have gap:=p.bank.space.upper
  have pos:=p.bank.space.nonzero
  obtain ⟨z,r₀,f,g⟩:=readRun sc p.plan.space p.plan.arena p.plan.size p.reg pos
  obtain ⟨v,r₁,h,src,dst⟩:=bumpRun sc u g lo ((f.same _ (by omega)).trans saved) small
  obtain ⟨q,r₂,s⟩:=twinRun sc u false src dst (by unfold ptr base;omega)
  obtain ⟨y,r₃,l⟩:=twinRun sc u false s.src s.dst (by unfold ptr base;omega)
  refine ⟨y,((r₀.seq r₁).seq (r₂.seq r₃)).mono (by unfold readFee PortScanMeta.fee;omega),
    fun i m=>(l.keep _ (by omega) (by omega)).trans ((s.keep _ (by omega) (by omega)).trans
      ((h.same i m).trans (f.same i m))), l.field.trans (s.field.trans (h.field.trans f.field)),
    l.res.trans (s.res.trans (h.res.trans f.res)),?_,?_⟩
  · intro i m
    rw [l.vals _ (by omega),s.vals _ (by omega),h.val,f.val]
  rintro j (rfl|rfl)
  · refine Eq.trans ?_ (Eq.trans s.copy ?_)
    · unfold key
      rw [l.vals _ (by omega),l.vals _ (by omega)]
    unfold PortRefresh.scale key PortShadow.base
    rw [h.val,f.val]
    rfl
  rw [show ptr (base (vault u.n R) (physical u.n)) (2*k+1)=
      ptr (base (vault u.n R) (physical u.n)) (2*k)+2 by unfold ptr;omega,l.copy,
      show ptr (PortShadow.base u.n R) (2*k+1)=ptr (R+282*physical u.n) (2*k)+2 by
        unfold PortShadow.base ptr;omega]
  unfold PortRefresh.scale key
  rw [s.vals _ (by unfold base ptr; omega),s.vals _ (by unfold base ptr;omega),h.val,f.val]
  rfl
#print axioms installRun

end PortDeep
