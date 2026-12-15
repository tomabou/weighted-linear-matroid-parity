import WordGaugeBitmapIntact
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
set_option maxRecDepth 7600
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat→Nat} {g : Birth F P}

namespace Tint
open Ordinary WordRelative.Source WordOrbit.Stamp.Color
variable {f₀ : Nat} {codec : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code} {T : TensorBlocks.Table}
    {G : Book P} {s : Frontline F P}
    {e e₁ e₂ : Expr} {x₁ x₂ z₁ z₂ : Int}


namespace Alumni
open Salary.Roster
open WordOrbit.Packed (previous back)
open PortBill (physical)
open Flat (atAxis baseBook fromAxis fromCut)
open Ingest (Same)
variable {c:Cursor sc u} {U:Harvest F P} {B H:File b} {L₀:Nat→Nat→Int} {K R₀ w₀:Nat}
variable {xs:List Nat}

open WordRAM.Native.Low32.Chrono.Tint.Archive (count size)
local notation "totalC" => WordRAM.Native.Low32.Chrono.Tint.Archive.count
local notation "totalT" => WordRAM.Native.Low32.Chrono.Tint.Archive.size
open Ingest (addr sw)
open WordRAM.FieldCPU.Gift (Charged Trail)
open Salary.Carry (turns)
namespace Flag
open PortEpoch.Physical.Sparse (hitCuts expand complete rearrange)
variable {name:Nat→Nat} {col:Bool} {l:Nat}

open WordBootAuxCPU (atPC)
open WordBootGate (save)
open WordRAM.FieldCPU.DonorScan.Deck (read Site Pad)
open WordRAM.FieldCPU.DonorScan.Deck.Bits (loader transfer Stable)
set_option maxHeartbeats 2000000
variable {d₀ M:Nat} {τ:Ordinary.State b f₀}
open WordRAM.FieldCPU.DonorScan.Deck.Issue (cmds len putIx Provides perform frame)
open WordRAM.FieldCPU.DonorScan.Deck (Ink compute)
open WordBootCursor (write write_read write_other)
open WordBootGate (ownEnv captureAt)
open StencilPort (header)
open PortChart (queueBase)
local notation "nodes" => ParityPriceDigits.count

variable {Y:File b}

structure CopyKeeps (H B:File b):Prop where
  low : ∀p,p≤15∧p≠8→∀i j,get B.main .gram p i j=get H.main .gram p i j
  names : ∀i j,get B.main .gram 8 i j=get H.main .gram 8 i j
  digit : B.main .digit=H.main .digit
  aux : B.aux=H.aux
  env : ∀r,r∈([.old,.hit,.blk,.dig,.labels,.scale,.blocks,.width] : List Reg)→B.env r=H.env r

theorem CopyKeeps.fixed (p : CopyKeeps B Y) (v : atReg B.env R x₁)
    (keep : R∈([.old,.hit,.blk,.dig,.labels,.scale,.blocks,.width] : List Reg)) :
    atReg Y.env R x₁ := by unfold atReg;rw [p.env _ keep];exact v

theorem CopyKeeps.full (e:CopyKeeps B Y) (w:Charged c H B L₀ R₀ w₀ K) :
    Charged c Y Y L₀ R₀ w₀ K:=by
  have space:=w.reg.fixed.space
  have cop:=e.low
  have has (i : Nat) (a : ParityPrice.Lex P) (v : Has sc B.main (grand u) i a) :
      Has sc Y.main (grand u) i a:=by
    obtain ⟨f,p,w⟩:=v.present
    exact ⟨_,⟨p.addr,fun _ mi=>(cop 0 (by decide) _ _).trans (p.read _ mi),p.bound⟩,w⟩
  refine ⟨⟨fun i mi=>⟨(w.prices.base i mi).1,has _ _ (w.prices.base i mi).2⟩,
    w.prices.zero.1,has _ _ w.prices.zero.2⟩,
    ⟨w.index.dim,
     fun _ mj=>(cop 2 (by decide) _ _).trans (w.index.lhs _ mj),
     fun _ mj=>(cop 2 (by decide) _ _).trans (w.index.rhs _ mj),
     fun _ mj=>(cop 2 (by decide) _ _).trans (w.index.tipAt _ mj),
     fun _ mj=>(cop 3 (by decide) _ _).trans (w.index.ptr _ mj),
     fun _ mj _ mi=>(cop 4 (by decide) _ _).trans (w.index.mask _ mj _ mi)⟩,
    fun _ mi=>(cop 5 (by decide) _ _).trans (w.prev _ mi),
    fun _ mj=>(cop 5 (by decide) _ _).trans (w.labels _ mj),
    fun _ mj=>(cop 5 (by decide) _ _).trans (w.turns _ mj),
    fun _ mj=>(cop 5 (by decide) _ _).trans (w.roster _ mj),

    fun _ _ _ _=>rfl,?_,⟨w.dir.zero,w.dir.addr,
      fun _ mi=>(cop 13 (by decide) _ _).trans (w.dir.row _ mi),w.dir.bound⟩,w.raw,
      (cop 13 (by decide) _ _).trans w.address,w.source,w.align,?_⟩
  · exact ⟨⟨e.fixed w.reg.src (by decide),
       e.fixed w.reg.dst (by decide),
       e.fixed w.reg.blk (by decide),
       e.fixed w.reg.dig (by decide)⟩,
       e.fixed w.reg.fixed.one (by decide),
       e.fixed w.reg.fixed.neg (by decide),space⟩
  obtain ⟨V,M,tb,slots⟩:=w.slots
  exact ⟨V,M,⟨e.fixed tb.br (by decide),
    e.fixed tb.bw (by decide),
    by rw [e.aux];exact tb.aux,by unfold get;rw [show Y.main .digit=B.main .digit from e.digit];exact tb.main,
    tb.norm,tb.size⟩,slots⟩



theorem CopyKeeps.routed (e : CopyKeeps B Y) (m : Hints B.main (src c))
    (r : Record.Data B.main (physical u.n) (contactAt c).x) :
    Hints Y.main (src c) ∧ Record.Data Y.main (physical u.n) (contactAt c).x :=
  ⟨fun k mk=>(e.low 15 (by decide) k 0).trans (m k mk),
   fun k mk i mi=>(e.low 15 (by decide) k (dir i)).trans (r k mk i mi)⟩

theorem CopyKeeps.panels (e : CopyKeeps B Y) (p : Panels B.main c name) : Panels Y.main c name := by
  refine ⟨⟨fun i hi=>(e.low 15 (by decide) _ _).trans (p.old.anchors i hi),
     fun i hi=>(e.low 5 (by decide) _ _).trans (p.old.key i hi),
     fun i hi=>(e.low 5 (by decide) _ _).trans (p.old.turn i hi),
     fun i hi=>(e.low 5 (by decide) _ _).trans (p.old.copy i hi),
     fun i hi=>(e.low 5 (by decide) _ _).trans (p.old.roster i hi)⟩,
     fun i hi=>(e.low 11 (by decide) _ _).trans (p.turn i hi),?_⟩
  intro i hi
  have a := p.decoder i hi
  exact ⟨(e.names _ _).trans a.inv,(e.names _ _).trans a.fwd,(e.names _ _).trans a.row⟩

#print axioms CopyKeeps.full
end Flag
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
