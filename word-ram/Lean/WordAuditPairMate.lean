import WordAuditPairVisible
import WordGaugeNarrow
namespace WordAudit.Pairs.Reply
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

open WordRAM.Ordinary
open WordRAM.Native.Low32.Flat
open Freeze (passage gap advance setReg)
open Probe (Lines)
variable {f pc:Nat} {C:Codec F f} {I:InputROM b f} {σ:State b f}
  {prog:List Code} {S U:File b} {A:Mem b}

open WordAudit.Pairs.Build (Aim Half)
open WordBootAuxCPU (atPC inst leAt jumpAt)
open WordBootGate (captureAt save captured)
open WordBootCursor (bump addAt bump_other bump_read write_other write_read write)
open Probe (index)
open StencilPivotQueue (Pairs)
variable {Y V:File b} {τ υ:State b f} {ps:StencilPivotQueue.Pairs}

structure Residue (h a:Mem b) (s:Frontline F P) (q:Tiles):Prop where
  other:∀r,r≠.gram→a r=h r
  cells:Nest.unchanged h a 10
  kept:∀i∈s.desk.shelf.axes,get a .gram 8 10 i=get h .gram 8 10 i ∨ get a .gram 8 10 i=q.mate i

theorem Residue.refl (h:Mem b) (s:Frontline F P) (q:Tiles):Residue h h s q:=
  ⟨fun _ _=>rfl,fun _ _ _ _ _ _=>rfl,fun _ _=>.inl rfl⟩
theorem Residue.retain (a:Residue h a' s q₀) (mi:i∈s.desk.shelf.axes)
    (ok:get h .gram 8 10 i=q₀.mate i):get a' .gram 8 10 i=q₀.mate i:=
  (a.kept i mi).elim (fun h=>h.trans ok) id
theorem Residue.trans (a:Residue h a' s q₀) (f:Residue a' y' s q₀):Residue h y' s q₀:=by
  refine ⟨fun r ne=>(f.other r ne).trans (a.other r ne),
    fun _ sx _ sy ne i=>(f.cells _ sx _ sy ne i).trans (a.cells _ sx _ sy ne i),?_⟩
  intro i mi
  rcases f.kept i mi with e|e
  · rw [e];exact a.kept _ mi
  exact .inr e

theorem Residue.aim (a:Residue h a' s q₀) (w:Aim h s name N):Aim a' s name N:=by
  refine ⟨w.low,w.lit,w.live,w.dest,?_⟩
  intro i mi
  exact ⟨(a.cells 8 (w.lit.down (by decide)) 12 (w.lit.down (by decide)) (by decide) _).trans (w.decode _ mi).inv,
    (a.cells 8 (w.lit.down (by decide)) 13 (w.lit.down (by decide)) (by decide) _).trans (w.decode _ mi).fwd,
    (a.cells 8 (w.lit.down (by decide)) 14 (w.lit.down (by decide)) (by decide) _).trans (w.decode _ mi).row⟩

def trace (h:Mem b) (i j:Nat):=put h .gram 8 10 i j

theorem put_once (r:Aim h s name N) (mi:i∈s.desk.shelf.axes)
    (mj:j∈s.desk.shelf.axes) (pair:q₀.mate i=j):
    Residue h (trace h i j) s q₀ ∧ get (trace h i j) .gram 8 10 i=q₀.mate i:=by
  have sm:=r.lit
  have fit:Fits b j:=r.low.down (Nat.le_of_lt (r.live _ mj))
  refine ⟨⟨?_,Nest.outside _ _ _,?_⟩,?_⟩
  · intro l ne
    funext x y z
    simp [trace,put,ne]
  · intro l ml
    unfold trace
    rw [read_put _ _ _ (sm.down (by decide)) (sm.down (by decide))
      (r.low.down (Nat.le_of_lt (r.live _ ml))) _ _ _ fit]
    split
    · right;congr 1; simp_all
    exact .inl rfl
  rw [pair]
  exact written (sm.down (by decide)) (sm.down (by decide))
    (r.low.down (Nat.le_of_lt (r.live _ mi))) fit

def inverse (r:Reg):Expr:=.load .gram (lit 8) (lit 12) (.reg r)
def assign (a b:Reg):Cmd:=.store .gram (lit 8) (lit 10) (inverse a) (inverse b)
def mutualPair:=Cmd.both (assign .ti .tj) (assign .tj .ti)

theorem execute (c:Const ρ) (r:Aim h s name N) (mi:i∈s.desk.shelf.axes)
    (mj:j∈s.desk.shelf.axes) (pair:q₀.mate i=j) (rev:q₀.mate j=i)
    (ri:atReg ρ .ti (name i)) (rj:atReg ρ .tj (name j)):
    ∃a,Exec h ρ mutualPair a 254 ∧ Residue h a s q₀ ∧
      get a .gram 8 10 i=q₀.mate i ∧ get a .gram 8 10 j=q₀.mate j:=by
  have inv {r₀:Reg} {l:Nat} {m:Mem b} (a:Aim m s name N) (ok:l∈s.desk.shelf.axes)
      (z:atReg ρ r₀ (name l)):Eval m ρ (inverse r₀) l 44:=by
    rw [←(a.decode _ ok).inv]
    exact .load (c.literal _ (by decide)) (c.literal _ (by decide)) (var_read z)
  obtain ⟨x,u⟩:=put_once r mi mj pair
  have w:=x.aim r
  obtain ⟨y,v⟩:=put_once w mj mi rev
  exact ⟨_,.both (.store (c.literal _ (by decide)) (c.literal _ (by decide)) (inv r mi ri) (inv r mj rj))
    (.store (c.literal _ (by decide)) (c.literal _ (by decide)) (inv w mj rj) (inv w mi ri)),
    x.trans y,y.retain mi u,v⟩

#print axioms execute
end WordAudit.Pairs.Reply
