import WordGaugeScalarSettings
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
set_option maxHeartbeats 520000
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

def seedCode (header z:Nat) (e:Expr):List Code:=
  [.compute false .terms (.add (.reg .old) (.reg .scale)),
   .capture .width (.reg 16), .capture .outer (.reg header),
   .lit .ti 64, .lit .old z, .compute false .old e]

theorem captureCore {g z cost:Nat} {e:Expr} (front tail:List Code) (pc:Small b (front.length+5))
    (nword:index σ header=PortBill.physical n) (gword:index σ 16=g)
    (cfg:Const file.env) (axis:atReg file.env .old (t+1:Nat)) (hit:atReg file.env .hit m)
    (zf:Small b z) (fit:Small b K)
    (build:∀ {ρ:Env b},atReg ρ .outer (PortBill.physical n) → atReg ρ .ti 64 →
      atReg ρ .labels 1 → atReg ρ .old z → Eval file.main ρ e K cost) :
    ∃ H, Run C I (front++seedCode header z e++tail) (atPC σ file front.length)
      (.step (atPC σ H (front.length+6))) (15+cost) ∧
      Primed H.env n t g (K) m ∧ H.main=file.main ∧ H.aux=file.aux := by
  let J := save file .terms t
  let L := save J .width g
  let G := save L .outer (PortBill.physical n)
  let U := save G .ti 64
  let E := save U .old z
  let H := save E .old (K)
  have ok (j:Nat) (hj:j<6) := pc.down (show front.length+j≤front.length+5 by omega)
  have ent (j:Nat) (hj:j<6) := WordBootCell.embedded front (seedCode header z e) tail j hj
  have ft : Fits b (t:Int) := nat_fits (axis.small.down (Nat.le_succ _))
  have decr : Eval file.main file.env (.add (.reg .old) (.reg .scale)) t 3 := by
    have eq : (((t+1:Nat):Int)+(-1))=t:=by omega
    have e := Eval.add (h:=file.main) (var_read axis) (var_read cfg.neg) (by rw [eq];exact ft)
    rwa [eq] at e
  have t0 := compAt (C:=C) (I:=I) (σ:=σ) (H:=file) (r:=.terms)
    (ok 0 (by decide)) (ent 0 (by decide)) decr ft
  have t1 := captureAt (C:=C) (I:=I) (σ:=σ) (H:=J) (dst:=.width) (a:=.reg 16)
    (ok 1 (by decide)) (ent 1 (by decide))
  have t2 := captureAt (C:=C) (I:=I) (σ:=σ) (H:=L) (dst:=.outer) (a:=.reg header)
    (ok 2 (by decide)) (ent 2 (by decide))
  have fw := captured σ (.reg 16)
  have fo := captured σ (.reg header)
  change labelAt σ (.reg header)=_ at nword
  change labelAt σ (.reg 16)=_ at gword
  rw [gword] at fw t1
  rw [nword] at fo t2
  have f64 : Fits b 64 := cfg.space.down (by decide)
  have ff : Fits b (z:Int) := nat_fits zf
  have t3:=litAt (C:=C) (I:=I) (σ:=σ) (H:=G) (dst:=.ti)
    (ok 3 (by decide)) (ent 3 (by decide)) f64
  have t4:=litAt (C:=C) (I:=I) (σ:=σ) (H:=U) (dst:=.old)
    (ok 4 (by decide)) (ent 4 (by decide)) ff
  have out : atReg E.env .outer (PortBill.physical n) := ownEnv L .outer fo
  have num : atReg E.env .ti 64 := ownEnv G .ti f64
  have seed : atReg E.env .old z := ownEnv U .old ff
  have t5:=compAt (C:=C) (I:=I) (σ:=σ) (H:=E) (r:=.old)
    (ok 5 (by decide)) (ent 5 (by decide))
    (build out num cfg.one seed) (nat_fits fit)
  rw [show 15+cost = (3+2)+(3+(3+(1+(1+(cost+2))))) by omega]
  exact ⟨H,.more t0 (.more t1 (.more t2 (.more t3 (.more t4 (.one t5))))),
    ⟨⟨cfg.one,cfg.neg,cfg.space⟩,ownEnv file .terms ft,ownEnv J .width fw,out,
      ownEnv E .old (nat_fits fit),hit⟩,rfl,rfl⟩

#print axioms captureCore
end WordRAM.Native.Low32.Flat.Main
