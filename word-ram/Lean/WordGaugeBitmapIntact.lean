import WordGaugeDeckIssue
import WordGaugeBitmapEmit
import WordGaugeGiftKeep
import WordGiftWarmScan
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

structure Intact (B Y:File b):Prop where
  main:Decode.Pad B.main Y.main
  aux:Y.aux=B.aux
  reg:∀ r : Reg, r ≠ .ti → r ≠ .tj → r ≠ .terms → r ≠ .inner → r ≠ .outer → r ≠ .seen →
      (Y.env r).val=(B.env r).val

theorem whole (s:Decode.Pad old h) (space:Small b 66) (p:Nat) (m:p≤15∧p≠8) (i j:Nat):
    get h .gram p i j=get old .gram p i j:=by
  simpa only [get,show idx b (idx b i).val=idx b i from Fin.ext (idx_eq (idx b i).isLt)]
    using s.gr p (space.down (by omega)) (idx b i).val (idx b i).isLt (.inl m.2) j

theorem Intact.fix (e:Intact B Y) (ok:atReg B.env R x₁)
    (i:R≠.ti) (j:R≠.tj) (v:R≠.terms) (z:R≠.inner) (l:R≠.outer) (t:R≠.seen):atReg Y.env R x₁:=by
  unfold atReg;rw [e.reg _ i j v z l t];exact ok

theorem Intact.full (e:Intact B Y) (w:Charged c H B L₀ R₀ w₀ K) :
    Charged c Y Y L₀ R₀ w₀ K:=by
  have space:=w.reg.fixed.space
  have cop:=whole e.main space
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
  · exact ⟨⟨e.fix w.reg.src (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
       e.fix w.reg.dst (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
       e.fix w.reg.blk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
       e.fix w.reg.dig (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩,
       e.fix w.reg.fixed.one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
       e.fix w.reg.fixed.neg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),space⟩
  obtain ⟨V,M,tb,slots⟩:=w.slots
  exact ⟨V,M,⟨e.fix tb.br (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    e.fix tb.bw (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    by rw [e.aux];exact tb.aux,by unfold get;rw [show Y.main .digit=B.main .digit from e.main.other _ (by decide)];exact tb.main,
    tb.norm,tb.size⟩,slots⟩



theorem Intact.routed (e:Intact B Y) (w:Charged c B B L₀ R₀ w₀ K)
    (m:Hints B.main (src c)) (r:Record.Data B.main (physical u.n) (contactAt c).x):
    Hints Y.main (src c) ∧ Record.Data Y.main (physical u.n) (contactAt c).x:=
  ⟨fun k mk=>(whole e.main w.reg.fixed.space 15 (by decide) k 0).trans (m k mk),
   fun k mk i mi=>(whole e.main w.reg.fixed.space 15 (by decide) k (dir i)).trans (r k mk i mi)⟩

theorem installPanels (legal:u.Legal) (re:Reach T sc u (contactAt c).x)
    (w:Charged c B B L₀ R₀ w₀ K) (m:Hints B.main (src c)) (g:Trail c H B)
    (d:Prescan.Progress file Y (physical u.n) (physical u.n) (contactAt c).x.line name)
    (same:file.main=B.main):Panels Y.main c name:=by
  have o:=d.same
  rw [same] at o
  have e:=whole o w.reg.fixed.space
  have j:=found w m
  exact ⟨⟨fun _ i=>(e 15 (by decide) _ _).trans (j.anchors _ i),
     fun _ i=>(e 5 (by decide) _ _).trans (j.key _ i),
     fun _ i=>(e 5 (by decide) _ _).trans (j.turn _ i),
     fun _ i=>(e 5 (by decide) _ _).trans (j.copy _ i),
     fun _ i=>(e 5 (by decide) _ _).trans (j.roster _ i)⟩,
     fun _ mi=>(e 11 (by decide) _ _).trans (g.runs _ mi),
     fun i mi=>d.partials i ((WordOrbit.Packed.high legal re).2 _ mi) mi⟩
#print axioms installPanels
#print axioms Intact.full

end Flag
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
