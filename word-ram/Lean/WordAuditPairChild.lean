import WordAuditPairPack
import WordAuditPairEmit
import WordAuditPairBuds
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

theorem physical (r:Realized sc u x k t) (m:i∈(Q).ports): i∈x.pre.line.desk.shelf.axes:=
  r.pre.state.mounted.st.rowOrder.mem_iff.mpr (r.sites.door.reach _ (Tiles.listed.mp m).1).1


theorem gate_live (r:Realized sc u x k t) : (Q).g∈x.pre.line.desk.shelf.axes:=
  r.pre.state.mounted.st.rowOrder.mem_iff.mpr (r.sites.door.reach _ r.sites.lay.gate).1

structure Base (ρ:Env b) (u:Input F P) (g:Nat):Prop extends Const ρ where
  funds:atReg ρ .terms (grand u)
  fee:atReg ρ .blocks g

def onChild:=at8 23 (.reg .inner)
def backed:=at8 25 onChild
def keyExpr (d:Expr):Expr:=.add (.add (.reg .blocks) d) (.reg .labels)
def childExpr:=keyExpr (.add (.reg .terms) onChild)
def portExpr:=at8 12 (back backed)
def childCmd:=emit (pickLive onChild true) portExpr childExpr

theorem Gets.register {r:Reg} (p:atReg ρ r v):Gets h ρ (.reg r) v:=fun _ _=>.reg p

theorem Gets.key (c:Base ρ u g) (r:Gets h ρ e d) (sz:Small b (g+d+1)):
    Gets h ρ (keyExpr e) (g+d+1:Nat):=
  ((Gets.register c.fee).lift r (sz.down (by omega))).lift (i:=g+d) (j:=1) (.register c.one) sz

theorem child_seen (c:Const ρ) (v:Pack h N u x k t name)
    (slot:atReg ρ .inner i) (hit:t.children.reverse[i]?=some j):
    Gets h ρ onChild j ∧ Gets h ρ backed (Nest.encode (response u x j k t name)):=by
  have mj:t.children.reverse[i]?=some j:=hit
  have first:Gets h ρ onChild j:=(Gets.register slot).lane c (by decide) (by decide)
    (v.stack.values _ _ mj)
  exact ⟨first,first.lane c (by decide) (by decide) (v.data j (List.mem_reverse.mp (List.mem_of_getElem? hit)))⟩

theorem triggered (c:Base ρ u g) (a:Aim h x.pre.line name N) (v:Pack h N u x k t name)
    (r:Realized sc u x k t) (fj:Frame h a')
    (slot:atReg ρ .inner i) (hit:t.children.reverse[i]?=some j)
    (sz:Small b (g+(grand u+j)+1)) (unit:grand u+j∈(Q).units)
    (old:Draft M a' N x.pre.line name Q g (touch Q L)):
    ∃y n,Exec a' ρ childCmd y n ∧ Frame a' y ∧
      Draft M y N x.pre.line name Q g (touch Q (L++[grand u+j])) ∧ n≤4500:=by
  obtain ⟨child,same⟩:=r.large unit
  obtain ⟨axis,reported⟩:=child_seen c.toConst v slot hit
  have mem:j∈x.book.cs:=by
    rw [r.children] at child
    exact List.mem_reverse.mp (List.mem_filter.mp child).1
  have first:Gets h ρ (pickLive onChild true) ((Q).base (grand u+j)):=by
    rw [same]
    exact axis.link c.toConst v.clock mem true
  have mi:=physical r (endpoints (q:=Q) r.sites.lay unit).2.1.1
  have right:Gets h ρ portExpr ((Q).port (grand u+j)):=by
    simp only [response,r.unit,ite_eq_left unit,Nest.encode,Option.map_some,Option.getD_some] at reported
    exact (reported.down c.toConst).lane c.toConst (by decide) (by decide) (a.decode _ mi).inv
  have cost:Gets h ρ childExpr (g+(grand u+j)+1:Nat):=
    ((Gets.register c.funds).lift axis (sz.down (by omega))).key c sz
  obtain ⟨y,n,z,f,d,l⟩:=emitted c.toConst (a.shift fj) (q₀:=Q) r.sites.lay
    (fun _ m=>physical r m) old unit (first.shift fj) (right.shift fj) (cost.shift fj) sz
  exact ⟨_,_,z,f,d,l.trans (by decide)⟩

#print axioms triggered
end WordAudit.Pairs.Build
