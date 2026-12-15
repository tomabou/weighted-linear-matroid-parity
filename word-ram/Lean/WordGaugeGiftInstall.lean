import WordGaugeGiftKeep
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

open WordRAM.FieldCPU.Gift (sizes sizesCode)
open WordBootAuxCPU (atPC)
open WordBootGate (save captureAt ownEnv)
open StencilPort (header)

def code (T:TensorBlocks.Table):List Code:=
  sizesCode++[.capture .terms (.reg (header T)),.capture .inner (.reg 16),.execute false send]
theorem length (T:TensorBlocks.Table):(code T).length=6:=rfl

def cap (c:Cursor sc u):=32+time (physical u.n) (span u)*totalC c

theorem install (front tail:List Code) (sp:Small b (front.length+5))
    (legal:u.Legal) (re:Reach T sc u (contactAt c).x) (w:Charged c H B L₀ R₀ w₀ K)
    (e:Trail c H B) (a:tracks H.main 0 (physical u.n) (number (contactAt c).x.line.desk))
    (z:Chrono.Index H.main (physical u.n) (contactAt c).x.book)
    (r:Record.Data H.main (physical u.n) (contactAt c).x)
    (here:labelAt σ (.reg 16)=grand u) (phys:labelAt σ (.reg (header T))=physical u.n):
    ∃Y n,Run codec I (front++code T++tail) (atPC σ B front.length)
      (.step (atPC σ Y (front.length+6))) n ∧ n≤cap c ∧
      Kept B Y ∧ Charged c Y Y L₀ R₀ w₀ K ∧ Hints Y.main (src c) ∧
      Record.Data Y.main (physical u.n) (contactAt c).x:=by
  let segment:List Code:=[.capture .terms (.reg (header T)),.capture .inner (.reg 16),.execute false send]
  let pr:=front++code T++tail
  have even:=(WordRelative.Source.cycle c).1.restart.present.even
  obtain ⟨G,pre,_,num,fr,main,aux⟩:=sizes (C:=codec) (I:=I) front (segment++tail)
    (sp.down (by omega)) w even here
  rw [←List.append_assoc,List.append_assoc front] at pre
  have first:Run codec I pr (atPC σ B front.length) (.step (atPC σ G (front.length+3))) 21:=pre
  have fetch (i:Nat) (hi:i<6):=WordBootCell.embedded front (code T) tail i hi
  let A:=save G .terms (physical u.n)
  let D:=save A .inner (grand u)
  have begin₀:=captureAt (C:=codec) (I:=I) (σ:=σ) (H:=G) (dst:=.terms) (a:=.reg (header T))
    (sp.down (show front.length+3≤front.length+5 by omega)) (fetch 3 (by decide))
  have gm:=captureAt (C:=codec) (I:=I) (σ:=σ) (H:=A) (dst:=.inner) (a:=.reg 16)
    (sp.down (show front.length+4≤front.length+5 by omega)) (fetch 4 (by decide))
  rw [phys] at begin₀
  rw [here] at gm
  have small:Small b (physical u.n):=by rw [←phys];exact (σ.ix _).isLt
  have sg:Small b (grand u):=by rw [←here];exact (σ.ix _).isLt
  have env (r:Reg) (i:r ≠ .ti) (j:r ≠ .tj) (l:r ≠ .terms) (k:r ≠ .inner):D.env r=B.env r:=by
    simp only [D,A,save,WordRAM.bind,ite_eq_right l,ite_eq_right k,fr r i j]
  have consts:Const D.env:=
    ⟨by unfold atReg;rw [env .labels (by decide) (by decide) (by decide) (by decide)];exact w.reg.fixed.one,
     by unfold atReg;rw [env .scale (by decide) (by decide) (by decide) (by decide)];exact w.reg.fixed.neg,
     w.reg.fixed.space⟩
  have prior:Feed D.main c:=by change Feed G.main c;rw [main];exact Feed.make w e a z
  have cmd:Native.fetch pr (go σ (front.length+5))=.execute false send:=by
    simp only [Native.fetch,go,idx_eq sp];exact fetch 5 (by decide)
  obtain ⟨v,n,u₀,vfee,f,h⟩:=sendAll (codec:=codec) (I:=I) (file:=D) consts prior
    (ownEnv G .terms (nat_fits small)) (ownEnv A .inner (nat_fits sg)) num legal re cmd
  have nx:Ordinary.next (go σ (front.length+5))=go σ (front.length+6):=by
    simp only [Ordinary.next,go,idx_eq sp]
  rw [nx] at u₀
  let Y:File b:={D with main:=v}
  have same:Kept B Y:=⟨main ▸ (show Same G.main v 15 0 1 from f),aux,env⟩
  exact ⟨Y,_,first.append (.more begin₀ (.more gm u₀)),by unfold cap;omega,
    same,same.full w,h,same.routes w small r⟩
#print axioms install

end Signals
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
