import WordGaugeBitmapExpand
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
open WordRAM.Native.Consult (Display lowerDisplay)
open StencilStartup (directory)
open StencilRelink (Buffer)
open RollCode (Tape pack)
open WordRAM.FieldCPU (state Start)
open WordRAM.FieldCPU.Arena (Shown liftTape)
variable {ctrl:Ctrl F P} {X:RollCode.Tape F} {S:FiveStore.Store F} {Z:File b}
   {front back:List Code} {logical:Bool} {fuel top:Nat}
open WordRAM.FieldCPU

open WordRAM.FieldCPU.DonorScan (stateIndex)
open WordRAM.FieldCPU.Gift.Restore (raiseDir)

namespace Fresh
structure Printed (τ:Ordinary.State b f₀) (c:Cursor sc u) (p:Nat):Prop where
  row:∀i<physical u.n,read τ (p+i)=bitAt c false i
  col:∀i<physical u.n,read τ (p+physical u.n+i)=bitAt c true i
def emitFee (c:Cursor sc u):=10+2*((17+tariff c)*physical u.n)
def emit (n:Nat):List Code:=loader (choose false) n ++ loader (choose true) (n+14)
theorem writeBoth (legal:u.Legal) (re:Reach T sc u (contactAt c).x) (plan:Plan file.env c) (s:Panels file.main c name)
    (loc:Site prog b n (emit n))
    (base:read σ 27=M) (zero:read σ 29=0) (ptr:read σ 30=p) (count:read σ 36=physical u.n)
    (low:37≤p) (fit:Small b (p+2*physical u.n)):
    ∃τ Y q, Run codec I prog (atPC σ file n) (.step (atPC τ Y (n+28))) q ∧
      Printed τ c p ∧ Pad σ τ p (2*physical u.n) ∧ Stable file Y ∧ q≤emitFee c:=by
  obtain ⟨g,A,j,one,r,cells,f,u₀,k₀⟩:=transfer (C:=codec) (I:=I) (H:=file) loc.left 
    (source legal re plan s false) base zero ptr count low (fit.down (by omega))
  have next:Plan A.env c:=by
    refine ⟨⟨?_,?_,plan.space⟩,?_,?_,plan.wide⟩
    · unfold atReg;rw [←u₀.2.2 .labels (by decide) (by decide)];exact plan.one
    · unfold atReg;rw [←u₀.2.2 .scale (by decide) (by decide)];exact plan.neg
    · unfold atReg;rw [←u₀.2.2 .ti (by decide) (by decide)];exact plan.size
    · unfold atReg;rw [←u₀.2.2 .tj (by decide) (by decide)];exact plan.cuts
  obtain ⟨τ,Y,q,two,_,more,fr,u₁,k₁⟩:=transfer (C:=codec) (I:=I) (H:=A) loc.right
    (source legal re next (show Panels A.main c name by rw [←u₀.1];exact s) true)
    r.base r.zero r.ptr r.count (by omega) (fit.down (by omega))
  refine ⟨_,_,_,one.append two,⟨?_,?_⟩,⟨?_,fr.data.trans f.data,fr.out.trans f.out⟩,
    ⟨u₀.1.trans u₁.1,u₀.2.1.trans u₁.2.1,fun r a b=>(u₀.2.2 r a b).trans (u₁.2.2 r a b)⟩,
    by unfold emitFee;omega⟩
  · intro i hi
    have z:=cells i hi
    rw [Nat.zero_add] at z
    exact (fr.other _ (fit.down (by omega)) (by omega) (by omega)).trans (z 0 (by simp))
  · intro i hi
    have z:=more i hi
    rw [Nat.zero_add] at z
    exact z 0 (by simp)
  intro i si ok free
  exact (fr.other _ si ok (by omega)).trans (f.other _ si ok (by omega))


def second (T:TensorBlocks.Table) (n:Nat) :List Code:=
  warm T ++ (activate (n+2) ++ (emit (n+33) ++ cool))
theorem secondLength (T:TensorBlocks.Table) (n:Nat):(second T n).length=64:=by
  rfl
structure Issued (σ τ:Ordinary.State b f₀) (T:TensorBlocks.Table) (c:Cursor sc u)
:Prop where
  mark:Printed τ c (queueBase T u)
  count:read τ (register T u)=nodes u
  keep:∀i,Small b i→(i<27∨36<i)→i≠register T u→(i<queueBase T u∨limit T u≤i)→ read τ i=read σ i
  data:τ.data=σ.data
  out:τ.out=σ.out

theorem printFlags (legal:u.Legal) (re:Reach T sc u (contactAt c).x) (w:Charged c B B L₀ R₀ w₀ K)
    (a:Saved B.env file.env c) (s:Panels file.main c name)
    (same:Decode.Pad B.main file.main) (aux:file.aux=B.aux)
    (cap:Small b (limit T u)) (loc:Site prog b n (second T n)):
    ∃τ Y j,Run codec I prog (atPC σ file n) (.step (atPC τ Y (n+64))) j ∧
        j≤13+activeFee T u+emitFee c ∧ Issued σ τ T c ∧
        Intact B Y ∧ Y.main=file.main:=by
  have o:Site prog b (n+33) (emit (n+33) ++ cool):=loc.right.right
  have last:Site prog b (n+61) cool:=by
    have e:=o.right;rw [show (emit (n+33)).length=28 from rfl] at e;exact e
  obtain ⟨A,one,v,p,z,g,d⟩:=warming (codec:=codec) (I:=I) (σ:=σ) a legal cap loc.left
  obtain ⟨η,i,two,l₁,l₂,l₃,l₄,l₅,l₆,d₁,o₁,f₁⟩:=place (codec:=codec) (I:=I) (σ:=σ) p z loc.right.left
  have lt:register T u<queueBase T u:=by unfold register queueBase PortChart.flags PortChart.archive physical;omega
  have lo:=p.low
  obtain ⟨τ,L,k,three,r,fr,e,f₂⟩:=writeBoth (codec:=codec) (I:=I) legal re p.toPlan
    (show Panels A.main c name by rw [g];exact s) o.left l₁ l₂ l₃ l₄ (by omega) cap
  have done:Saved B.env L.env c:=v.keep (fun r _ _ h m=>(e.2.2 r m h).symm)
  have main:L.main=file.main:=e.1.symm.trans g
  obtain ⟨Y,four,f,hmain⟩:=cooling (codec:=codec) (I:=I) (σ:=τ) done w.reg.blk w.reg.fixed
    (by rw [main];exact same) (e.2.1.symm.trans (d.trans aux)) last
  refine ⟨_,_,_,one.append (two.append (three.append four)),by omega,
    ⟨r,?_,?_,fr.data.trans d₁,fr.out.trans o₁⟩,f,?_⟩
  · have ky:=cap.down (show register T u≤limit T u by unfold limit;omega)
    exact (fr.other _ ky (by omega) (.inl lt)).trans l₅
  · intro i si a b d
    exact (fr.other _ si (by omega) d).trans (l₆ _ si a b)
  exact hmain.trans main

#print axioms printFlags
end Fresh

end Flag
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
