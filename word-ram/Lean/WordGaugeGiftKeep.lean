import WordGaugeGiftSend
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
namespace Signals

structure Kept (B Y:File b) : Prop where
  main:Same B.main Y.main 15 0 1
  aux:Y.aux=B.aux
  reg:∀ r : Reg, r ≠ .ti → r ≠ .tj → r ≠ .terms → r ≠ .inner→Y.env r=B.env r

variable {Y:File b}

theorem Kept.fix (e:Kept B Y) (ok:atReg B.env R x₁)
    (i:R≠.ti) (j:R≠.tj) (v:R≠.terms) (z:R≠.inner):atReg Y.env R x₁:=by
  unfold atReg;rw [e.reg _ i j v z];exact ok

theorem Kept.full (e:Kept B Y) (w:Charged c H B L₀ R₀ w₀ K) :
    Charged c Y Y L₀ R₀ w₀ K:=by
  have space:=w.reg.fixed.space
  have cop:=other e.main space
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
  · exact ⟨⟨e.fix w.reg.src (by decide) (by decide) (by decide) (by decide),
       e.fix w.reg.dst (by decide) (by decide) (by decide) (by decide),
       e.fix w.reg.blk (by decide) (by decide) (by decide) (by decide),
       e.fix w.reg.dig (by decide) (by decide) (by decide) (by decide)⟩,
       e.fix w.reg.fixed.one (by decide) (by decide) (by decide) (by decide),
       e.fix w.reg.fixed.neg (by decide) (by decide) (by decide) (by decide),space⟩
  obtain ⟨V,M,tb,slots⟩:=w.slots
  exact ⟨V,M,⟨e.fix tb.br (by decide) (by decide) (by decide) (by decide),
    e.fix tb.bw (by decide) (by decide) (by decide) (by decide),
    by rw [e.aux];exact tb.aux,by unfold get;rw [show Y.main .digit=B.main .digit from e.main.other _ (by decide)];exact tb.main,
    tb.norm,tb.size⟩,slots⟩

theorem Kept.routes (e:Kept B Y) (w:Charged c H B L₀ R₀ w₀ K) (n:Small b (physical u.n))
    (r:Record.Data H.main (physical u.n) (contactAt c).x):
    Record.Data Y.main (physical u.n) (contactAt c).x:=by
  intro k mk i mi
  exact (e.main.gr 15 (w.reg.fixed.space.down (by decide)) k (dir i) (n.down mi)
      (.inr (.inr (by unfold dir;omega)))).trans
    ((w.history 15 (.inr rfl) k (dir i)).trans (r k mk i mi))

#print axioms Kept.full
#print axioms Kept.routes

end Signals
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
