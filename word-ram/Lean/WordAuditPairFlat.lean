import WordAuditPairChild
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

variable {A:Mem b}
def amount (A:Mem b) (name:Nat→Nat) (x:Sheet F P) (k d:Nat):Int:=
  get A .digit (name (entry x k)) d 0 - get A .digit (name (x.book.tip k)) d 0

def signal:Expr:=.add (.load .digit (.reg .outer) (.reg .ti) .zero)
  (.mul (.reg .scale) (.load .digit (.reg .tj) (.reg .ti) .zero))

def left:Expr:=.add (.reg .ti) (.reg .ti)
def right:Expr:=.add left (.reg .labels)
def ifFree:Expr:=.test (.reg .seen) .zero (.test (at8 22 left) (.reg .labels) .zero)
def flatCmd:=Cmd.loop .old ifFree (emit left right (keyExpr (.reg .ti)))
def flats (A:Mem b) (name:Nat→Nat) (x:Sheet F P) (k d:Nat):=
  (List.range d).filter (free A name x k)

structure Lit (ρ:Env b) (u:Input F P) (x:Sheet F P) (k:Nat) (name:Nat→Nat) (g:Nat):Prop
    extends Base ρ u g where
  ap:atReg ρ .outer (name (entry x k))
  tp:atReg ρ .tj (name (x.book.tip k))
  key:atReg ρ .dig k
  gl:atReg ρ .hit (entry x k)

theorem measured (r:Realized sc u x k t) (w:Anchor.Witness sc u x k A name)
    (st:Lit ρ u x k name g) (tr:atReg ρ .ti d) (lo:d<grand u):
    Eval A ρ signal (amount A name x k d) 11:=by
  have ap:=Eval.load (a:=.digit) (h:=A) (var_read st.ap) (var_read tr) (k:=0) zero_read
  have tp:=Eval.load (a:=.digit) (h:=A) (var_read st.tp) (var_read tr) (k:=0) zero_read
  have space:=st.space
  have fit:=tp.fits
  have le:=(Anchor.pulse (x:=x) (k:=k) r.pre r.sites).1 d
  have eq:=w.price d lo
  unfold Fits at fit
  unfold Small at space
  unfold amount
  rw [show ∀l m:Int,l-m=l+ -1*m from by intros; omega]
  exact .add ap (.mul (var_read st.neg) tp (by unfold Fits;omega)) (by unfold Fits;omega)

theorem double (c:Const ρ) (tr:atReg ρ .ti d) (sz:Small b (2*d+1)):
    Gets h ρ left (2*d:Nat) ∧ Gets h ρ right (2*d+1:Nat):=by
  have a:Gets h ρ left (2*d:Nat):=by
    rw [show 2*d=d+d by omega]
    exact (Gets.register tr).lift (.register tr) (sz.down (by omega))
  exact ⟨a,a.lift (j:=1) (.register c.one) sz⟩

theorem sensed (c:Const ρ) (v:Pack h N u x k t name) (fj:Frame h a')
    (tr:atReg ρ .ti d) (amt:atReg ρ .seen (amount A name x k d))
    (lo:2*d<N) (sz:Small b (2*d+1)):
    Reads a' ρ ifFree (bit (free A name x k d)):=by
  have fst:Gets h ρ left (2*d:Nat):=(double c tr sz).1
  have stage:=((fst.lane c (by decide) (by decide) (v.flags _ lo)) _ fj)
  have raw:Reads a' ρ (.reg .seen) (amount A name x k d):=.reg amt
  by_cases eq:amount A name x k d=0
  · rw [eq] at raw
    unfold amount at eq
    rw [Int.sub_eq_zero] at eq
    simp [free,eq]
    exact raw.yes .zero
  have on:get A .digit (name (entry x k)) d 0 ≠ get A .digit (name (x.book.tip k)) d 0:=
    fun e=>eq (Int.sub_eq_zero.mpr e)
  rw [free,decide_eq_true on,Bool.true_and]
  apply raw.no eq
  cases hz:shield x.book k x.book.cs (2*d)
  · rw [hz] at stage;exact stage.yes (.reg c.one)
  rw [hz] at stage
  exact stage.no (by decide) .zero

#print axioms measured
#print axioms sensed
end WordAudit.Pairs.Build
