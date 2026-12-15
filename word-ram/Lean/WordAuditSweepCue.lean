import WordAuditPairRead
import WordAuditCampus
import WordFieldCommands
namespace WordAudit.Sweep
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor PortChart.Exit.Sweeper
open WordRAM WordRAM.Native WordRAM.Native.Low32
open Chrono.Tint (Reads load iteE eq)
open WordWide (lit)
open Ingest (bit)
open WordAudit.Pairs.Build (at8)
open WordAudit.Schur (field)
set_option maxHeartbeats 1200000
set_option maxRecDepth 6900
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u:Input F P} {sc:Scalars P} {s z:Frontline F P} {w:Books P}
  {N b d i j r:Nat} {name:Nat→Nat} {ρ:Env b} {h:Mem b} {e:Expr}

def zone (e:Expr):=at8 0 e
def prev (e:Expr):=at8 4 (zone e)
def entry (e:Expr):=at8 19 (zone e)
def mark (e:Expr):=at8 18 (zone e)
def marked (e:Expr):Expr:= .add (mark e) (.reg .scale)
def compare (e:Expr):=eq (at8 14 e) (at8 14 (entry e))
def select (e:Expr):=
  iteE (at8 15 e)
    (iteE (eq (prev e) (.reg .terms)) .zero
      (.test (mark e) .zero (iteE (eq (marked e) (entry e)) (compare e) .zero)))
    .zero

def positive (h:Mem b) (s:Frontline F P):=
  ∀i∈s.desk.shelf.axes,get h .gram 8 15 i=bit (decide (s.desk.s.g.role i=.plus))

structure Installed (h:Mem b) (N:Nat) (s:Frontline F P) (name:Nat→Nat):Prop where
  live:Chrono.Relay.Live h N s.desk.s
  wired:Chrono.Tint.Entry.Wired h s.desk.s
  keys:Chrono.Tint.Marker.Stored h s
  plus:positive h s
  size:∀i∈s.desk.shelf.axes,i<N
  block:∀i∈s.desk.shelf.axes,get h .gram 8 0 i=(s.desk.s.g.block i+1:Nat)
  view:∀i∈s.desk.shelf.axes,Chrono.Decode.Data h s name i

theorem Installed.after (a:Installed h N s name) (v:Visit sc u w s i z):Installed h N z name:=by
  cases v <;> exact ⟨a.live,a.wired,a.keys,a.plus,a.size,a.block,fun i m=>
    ⟨(a.view i m).inv,(a.view i m).fwd,(a.view i m).row⟩⟩

theorem ofSurface {x:Sheet F P} (a:Foreign.Weave.Surface h N x name)
    (l:Chrono.Relay.Live h N x.line.desk.s) (k:Chrono.Tint.Marker.Stored h x.line)
    (p:positive h x.line) (n:∀i∈x.line.desk.shelf.axes,i<N):Installed h N x.line name:=
  ⟨l,a.gates,k,p,n,a.blocks,a.ledger.view⟩

theorem side (o:s.desk.Oriented) (mi:i∈s.desk.shelf.axes):
    Chrono.Decode.side s i = if s.desk.s.g.pos i then 0 else 1:=by
  unfold Chrono.Decode.side
  by_cases z:i∈s.desk.shelf.rows
  · simp only [z, o.1 _ z, ite_true]
  have w:=(List.mem_append.mp mi).resolve_left z
  simp only [ite_eq_right z,o.2 _ w,Bool.false_eq_true,ite_false]

theorem small (q:Reads h ρ e i):Small b i:=q.choose_spec.1.fits

theorem Installed.previous (a:Installed h N s name) (c:Const ρ) (read:Reads h ρ e i)
    (mi:i∈s.desk.shelf.axes) (pl:s.desk.s.g.role i=.plus):
    Reads h ρ (prev e) ((s.desk.s.prev (s.desk.s.g.block i)).getD N):=by
  have g:=a.live.valid _ pl
  exact field c 4 (by decide) (field c 0 (by decide) read (a.block i mi))
    ((a.live.toTable.read (a.live.room i pl)).trans (congrArg Nat.cast g))

theorem Installed.seated (a:Installed h N s name) (c:Const ρ) (read:Reads h ρ e i)
    (mi:i∈s.desk.shelf.axes) (pl:s.desk.s.g.role i=.plus):
    Reads h ρ (entry e) (s.desk.s.entry i):=
  field c 19 (by decide) (field c 0 (by decide) read (a.block i mi)) (a.wired _ pl)

#print axioms ofSurface
end WordAudit.Sweep
