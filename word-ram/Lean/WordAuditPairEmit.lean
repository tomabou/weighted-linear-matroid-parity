import WordAuditPairStamp
import WordAuditBuckets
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

variable {e₂:Expr} {G:ParityBR.Graph Nat} {L:List Nat}

def touch (q:Tiles) (ds:List Nat) (i:Nat):Prop:=∃d∈ds, i=q.base d ∨ i=q.port d

theorem Draft.equiv (r:Draft M h N s name q₀ g pred) (eq:∀i,pred i ↔ pred' i):
    Draft M h N s name q₀ g pred':=by
  rw [show pred'=pred from funext fun i=>(propext (eq i)).symm]
  exact r

def emit (i j d:Expr):Cmd:=.both (stamp i j d) (stamp j i d)

theorem emitted (c:Const ρ) (a:Aim h s name N) (lay:q₀.Layout G)
    (live:∀i∈q₀.ports,i∈s.desk.shelf.axes)
    (old:Draft M h N s name q₀ g (touch q₀ L)) (m:d∈q₀.units)
    (x₁:Gets h ρ e (q₀.base d)) (x₂:Gets h ρ e₁ (q₀.port d))
    (x₃:Gets h ρ e₂ (g+d+1)) (sz:Small b (g+d+1)):
    ∃y n,Exec h ρ (emit e e₁ e₂) y n ∧ Frame h y ∧
      Draft M y N s name q₀ g (touch q₀ (L++[d])) ∧
      n≤480+5*load e+5*load e₁+2*load e₂:=by
  obtain ⟨⟨mi,_,ki,pi⟩,⟨mj,_,kj,pj⟩,_⟩:=endpoints lay m
  have li:=live _ mi
  have lj:=live _ mj
  obtain ⟨n,rx,px⟩:=stamped c a li x₁ x₂ x₃
  obtain ⟨fx,dx⟩:=posted a old li (by rw [ki]) pi (a.low.down (Nat.le_of_lt (a.live _ lj))) sz
  obtain ⟨p,ry,py⟩:=stamped c (a.shift fx) lj (x₂.shift fx) (x₁.shift fx) (x₃.shift fx)
  obtain ⟨fy,dy⟩:=posted (a.shift fx) dx lj (by rw [kj]) pj (a.low.down (Nat.le_of_lt (a.live _ li))) sz
  refine ⟨_,_,.both rx ry,fx.trans fy,dy.equiv ?_,by omega⟩
  intro i
  simp only [touch,List.mem_append,List.mem_singleton]
  constructor
  · rintro (h|h|⟨l,m,w⟩)
    · exact ⟨d,.inr rfl,.inr h⟩
    · exact ⟨d,.inr rfl,.inl h⟩
    exact ⟨l,.inl m,w⟩
  rintro ⟨l,h,w⟩
  rcases h with h|rfl
  · exact .inr (.inr ⟨l,h,w⟩)
  exact w.symm.imp_right Or.inl

#print axioms emitted
end WordAudit.Pairs.Build
