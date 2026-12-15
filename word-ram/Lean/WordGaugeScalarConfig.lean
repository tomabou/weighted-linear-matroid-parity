import WordGaugeScalarCapture
import WordGaugeScalarShape
namespace WordRAM.Native.Low32.Flat.Main
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open Reopen Reopen.Gauge
open PortController (span grand)
open WordRelative.Source
open Ingest (dir)
open WordWide (lit)
open WordSize (mainAxis)
open Ordinary
set_option linter.unusedSectionVars false
set_option maxRecDepth 6400
set_option maxHeartbeats 2000000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {w : Books P} {r t i j b n m k B K A D : Nat}
  {c : Cursor sc u} {T : TensorBlocks.Table}
  {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {file : File b} {code : List Code}
  {x : Sheet F P} {old h y z : Mem b} {ρ : Env b} {X Y : ParityPrice.Lex P} {s : Int}

open WordSize (maxPrice)
open WordGlobalWidth (bits reserve)

variable {d W cold : Nat}

open WordBootGate (captureAt ownEnv captured save)
open WordBootWeightInit (litAt)
open WordBootWeightAbs (compAt)
open WordBootAuxCPU (atPC)
open Probe (index)
variable {header : Nat}

open WordRAM.FieldCPU.Gift (Charged)
open WordRoll.Buckets (shiftEnd)
variable {a q:File b} {L:Nat→Nat→Int} {R width:Nat}

/-- Populate all thirteen scalars used by the drive and classifier passes.
The only dimension reads are literal IX16 and the fixed field header.
The K bias depends on the fixed degree, never on the input weight bound W. -/
theorem configure (re:Reach T sc u (after c)) (legal:u.Legal) (weights:W≤(u.n+2)^d)
    (s:Charged c a q L R width (WordRenewRoom.cap u W))
    (front tail:List Code) (pc:Small b (front.length+11))
    (nword:index σ header=PortBill.physical u.n) (gword:index σ 16=grand u)
    (room:Small b (2*offset d u.n)) :
    ∃ H, Run C I (front++settings header d++tail) (atPC σ q front.length)
      (.step (atPC σ H (front.length+12))) (58+8*degree d) ∧
      Config H.env (after c) (WordRenewRoom.cap u W) (PortBill.physical u.n+1) (grand u) (offset d u.n) ∧
      atReg H.env .inner (grand u+1:Nat) ∧
      atReg H.env .hit (shiftEnd (contactAt c).x.harvest u) ∧ H.main=q.main ∧ H.aux=q.aux := by
  have fit:=room.down (show offset d u.n≤2*offset d u.n by omega)
  have seed:Small b factor:=fit.down (Nat.le_mul_of_pos_right factor
    (show 0<(u.n+2)^degree d from Nat.pow_pos (by omega)))
  have top:=s.reg.src
  rw [←WordRoll.size re] at top
  have ready:=re.authorized.1
  have eq:(axes (after c)).length=2*(grand u+(after c).book.cs.length) :=
    RoundState.countAxes ready.state.mounted.st ready.state.even
  have e := captureCore (C:=C) (I:=I) (e:=times (degree d)) (cost:=1+8*degree d)
    front (finish++tail) (pc.down (by omega)) nword gword s.reg.fixed top s.reg.dst seed fit
    (fun p z l b=>scaleCost p z l b fit (Nat.le_refl _))
  obtain ⟨G,step,reg,hg,ag⟩:=e
  change Run C I (front++kickoff header d++(finish++tail)) _ _ _ at step
  have len : (front++kickoff header d).length=front.length+6 := by rw [List.length_append];rfl
  obtain ⟨H,next,cfg,inner,hit,main,aux⟩:= setRegisters (C:=C) (I:=I) (σ:=σ)
    (front++kickoff header d) tail (pc.down (by rw [len]))
    reg eq (physSize re legal room) (pricing re legal weights) room
  rw [len,List.append_assoc] at next
  refine ⟨H,?_,cfg,inner,hit,main.trans hg,aux.trans ag⟩
  rw [settings,←List.append_assoc front,List.append_assoc (front++kickoff header d),
    show 58+8*degree d=15+(1+8*degree d)+42 by omega]
  exact step.append next

#print axioms configure
end WordRAM.Native.Low32.Flat.Main
