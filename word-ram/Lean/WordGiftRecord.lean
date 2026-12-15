import WordThreadAlias
import WordGiftClean

/-! Exactly one load on sender hit: current-table label IDs need not
be the stable physical metadata addresses of their live axes. -/
namespace WordRAM.Native.Consult.Cross
open Ordinary Probe ParityCode Lean.Grind FieldCPU Threaded Mixed
open ForestLine.Executable WordFredman
open PortChart.Exit.RoundState.Rotor ParityGuard
open StencilRelink (Frame Buffer)
open RollCode (Tape pack)
open PortBill (physical)
open FiveBound (width)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f pc n k D ret top i j hit miss emptyPc m d u A R w addr base : Nat}
  {inp : Input F P} {x : Ctrl F P} {X : Tape F}
  {C : Codec F f} {σ τ : State b f} {H : File b} {weights : Ix b → Word b}
  {S : FiveStore.Store F} {prog : List Code} {a : RollKernel.Recipe .rect (2*k) (4*k+1)}
  {s : Sheet F P} {name : Nat → Nat} {sc : Scalars P} {T : TensorBlocks.Table}
  {h : Enabled T sc inp s} {role : Role} {o vv : Nat → Int}
  {xs : List Cell} {owner : Cell → Nat} {dec : Coord → Option Nat}
  {M : Nat → Int} {V : Store}




open WordRAM.Native.Consult.Alias (AliasHeader readHeader fetchHeader)
open WordBootGate (captureAt ownEnv captured)
open WordBootAuxCPU (atPC)

def pins : List Code:=[.capture .inner (.ptr 4),.capture .outer (.ptr 7)]

def Roots (H : File b) (s : Sheet F P) (v : Option (Nat×Nat)) :=
  ∀i j,v=some (i,j)→atReg H.env .inner (s.line.desk.s.g.block i) ∧
    atReg H.env .outer (s.line.desk.s.g.block j)

theorem fenced (L : Exact.Placed b pc miss hit prog) :
    Exact.Placed b pc miss hit (Scratch.fence prog):=by
  refine ⟨L.room,L.exit,L.yes,?_⟩
  intro j lt
  rw [Scratch.line,L.code j lt]
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12:=by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem record (I : InputROM b f) (H : File b)
    (cur : Cursor C x X σ n base addr)
    (a₁ : Header b n X s.line name i base) (a₂ : Header b n X s.line name j addr)
    (site : Lines b pc pins prog) (p : Banks H m R w u A M V) :
    ∃G,Run C I prog (atPC σ H pc) (.step (atPC σ G (pc+2))) 6 ∧
      Banks G m R w u A M V ∧ G.main .gram=H.main .gram ∧
      atReg G.env .inner (s.line.desk.s.g.block i) ∧ atReg G.env .outer (s.line.desk.s.g.block j):=by
  have x₁:= (cur.read (z:=base) (.inl rfl) rfl a₁.base (a₁.cap.down (by omega))).trans a₁.block
  have x₂:= (cur.read (z:=addr) (.inr rfl) rfl a₂.base (a₂.cap.down (by omega))).trans a₂.block
  have cap : Small b (pc+2):=site.cap
  let B:=WordBootGate.save H .inner (labelAt σ (.ptr 4))
  let G:=WordBootGate.save B .outer (labelAt σ (.ptr 7))
  have t₁:=captureAt (C:=C) (I:=I) (σ:=σ) (H:=H) (dst:=.inner) (a:=.ptr 4)
    (cap.down (show pc≤pc+2 by omega)) (site.line 0 (by decide))
  have t₂:=captureAt (C:=C) (I:=I) (σ:=σ) (H:=B) (dst:=.outer) (a:=.ptr 7)
    (cap.down (show pc+1≤pc+2 by omega)) (site.line 1 (by decide))
  refine ⟨G,.more t₁ (.one t₂),
    ⟨p.blocks,p.width,p.table,p.main,p.mb,p.vb,p.cap,p.four,p.room⟩,rfl,?_,?_⟩
  · rw [←x₁];exact ownEnv H .inner (captured σ (.ptr 4))
  rw [←x₂];exact ownEnv B .outer (captured σ (.ptr 7))

#print axioms record
end WordRAM.Native.Consult.Cross
