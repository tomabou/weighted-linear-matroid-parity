import WordAuditManifest
import WordGaugeTint
namespace WordAudit.Pairs.Build
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open PortEpoch.Physical.Sparse (bitReal doorBits)
open WordAudit.Foreign.Weave (response)
open WordAudit.Foreign.Notify (entry)
open WordOrbit.Address (axes)
open WordRAM WordRAM.Native WordRAM.Native.Low32
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {bill : Bill} {D E : Record}
  {b k d i j l N:Nat} {name:Nat→Nat} {M h:Mem b} {t:WordAudit.Tick F P} {δ:ParityPrice.Lex P}
local notation "Q" => (qtile u x k)

open WordWide (lit)
open WordRAM.Native.Low32.Ingest (bit)
open WordRAM.Native.Low32.Chrono.Tint (Reads load)
open WordAudit.Nest (Tabs Axis Output shield)
variable {ρ:Env b} {a' y' z':Mem b} {xs:List Nat} {g top p l₀ n q:Nat} {e e₁:Expr} {v:Int}

open BoardWalk
variable {s:Frontline F P} {pred pred':Nat→Prop} {q₀:Tiles}

def tagged (h:Mem b) (s:Frontline F P) (name:Nat→Nat) (i:Nat) (B:Bool):=
  put h .gram 8 26 (name i) (if B then mark s i else 0)

def toggle (pred:Nat→Prop) (i:Nat) (B:Bool):Nat→Prop:=fun j=>if j=i then B=true else pred j

theorem retag (a:Flags h N s name pred) (eq:∀i,pred i ↔ pred' i):Flags h N s name pred':=by
  rw [show pred'=pred from funext fun i=>(propext (eq i)).symm]
  exact a

theorem first (empty:∀i<N,get h .gram 8 26 i=0):Flags h N s name (fun _=>False):=by
  constructor;intro p hp v ne
  rw [empty _ hp]
  simp [Ne.symm ne]

theorem carry (a:Flags h N s name pred) (eq:∀i<N,get a' .gram 8 26 i=get h .gram 8 26 i):
    Flags a' N s name pred:=by
  constructor;intro p hp v ne
  rw [eq _ hp]
  exact a.property p hp v ne

theorem tagged_ok (B:Bool) (a:Flags h N s name pred) (mi:i∈s.desk.shelf.axes)
    (sm:Small b 66) (sn:Small b N)
    (decode:∀j∈s.desk.shelf.axes,Chrono.Decode.Data h s name j):
    Flags (tagged h s name i B) N s name (toggle pred i B):=by
  have fit:Fits b (if B then mark s i else 0):=by
    unfold mark; split_ifs <;> exact sm.down (by decide)
  constructor
  intro p lt v ne
  rw [tagged, read_put _ _ _ (sm.down (by decide)) (sm.down (by decide)) (sn.down (by omega))
      _ _ _ fit]
  by_cases e:p=name i
  · subst p
    rw [ite_eq_left (by simp)]
    constructor
    · intro eq
      cases B
      · exact False.elim (ne eq.symm)
      exact ⟨i,mi,rfl,by simp [toggle],eq⟩
    rintro ⟨j,mj,eq,ok,val⟩
    have hit: j=i :=by
      have inv := (decode j mj).inv
      rw [eq,(decode i mi).inv] at inv
      omega
    subst j
    simp [toggle] at ok
    rwa [ite_eq_left ok]
  rw [ite_eq_right (by simp [e]),a.property _ lt _ ne]
  exact exists_congr fun j=>and_congr_right fun _=>and_congr_right fun eh=>
    and_congr_left fun _=>by rw [toggle,ite_eq_right (show j≠i from fun h=>e (eh.symm.trans (congrArg name h)))]

#print axioms tagged_ok
end WordAudit.Pairs.Build
