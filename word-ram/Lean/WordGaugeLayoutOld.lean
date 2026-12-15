import WordGaugeLayoutRaw
import WordFieldContactDeckOrder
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
namespace Layout
open WordRAM.FieldCPU.ContactSeed

open PortGauge.Reroll (control)
open StencilStartup (directory)

def oldStep:=Expr.test baseE (inc .dig) (.reg .dig)
def oldCount:=Expr.fold .outer .dig (.reg .tj) oldStep

theorem older (p:Plan ρ c) (f:Found h c) (k:Nat) (mk:k≤totalC c):
    ∃t,Iter h ρ .outer .dig oldStep k ((k-(src c).board.new.length:Nat):Int) t ∧ t≤1+80*k:=by
  induction k with
  | zero=>
    rw [Nat.zero_sub];exact ⟨_,.start,by decide⟩
  | succ k ih=>
    obtain ⟨_,iter,fee⟩:=ih (by omega)
    let z:=k-(src c).board.new.length
    let ξ:=bind2 ρ .outer .dig k z
    have a:Const ξ:=⟨saved p.one (by decide) (by decide),saved p.neg (by decide) (by decide),p.space⟩
    have sp:=p.cuts.small.down (show k≤totalC c by omega)
    have idx:atReg ξ .outer k:=counter sp (by decide)
    have small:=nat_fits (sp.down (show z≤k from Nat.sub_le ..))
    have v:atReg ξ .dig z:=accumulator small
    have key:=Ingest.addrAt (h:=h) a _ idx (p.cuts.small.down mk) 5 (by decide)
    rw [f.key _ mk] at key
    have q:=Eval.load (a:=.gram) (a.literal 15 (by decide)) key zero_read
    rw [f.anchors _ mk] at q
    have g:Reads h ξ baseE (baseRow c k):=.raw q (by decide)
    have r:Reads h ξ oldStep ((k+1-(src c).board.new.length:Nat):Int):=by
      by_cases n:baseRow c k=0
      · rw [n,Int.natCast_zero] at g
        apply g.yes
        have m₀:=(CardWords.freshPosition (c:=c) (j:=k) mk).mpr
        have t₀:(src c).board.new.length≤k:=by by_contra a₀;exact m₀ (by omega) n
        have eq:((k+1-(src c).board.new.length:Nat):Int)=z+1:=by unfold z;omega
        have fit:=nat_fits (p.cuts.small.down (show k+1-(src c).board.new.length≤totalC c by omega))
        rw [eq] at fit ⊢
        exact (Reads.reg v).added (.reg a.one) fit
      have t₀:=CardWords.freshPosition mk |>.mp n
      rw [show k+1-(src c).board.new.length=z by unfold z;omega]
      exact g.no (by omega) (.reg v)
    obtain ⟨_,e,cost⟩:=r
    have bound:load oldStep≤75:=by decide
    exact ⟨_,.step iter sp small e,by omega⟩

theorem tally (p:Plan ρ c) (f:Found h c):
    ∃t,Eval h ρ oldCount (src c).board.old.length t ∧ t≤4+80*totalC c:=by
  obtain ⟨_,r,fee⟩:=older p f (totalC c) (Nat.le_refl _)
  rw [show totalC c-(src c).board.new.length=(src c).board.old.length by rw [CardWords.total];omega] at r
  exact ⟨_,.fold (var_read p.cuts) r,by omega⟩


theorem totalLen (c:Cursor sc u):
    (rack (src c).board).rows.length+(rack (src c).board).cols.length=totalT c:=by
  have a:=congrArg List.length (rackEq c)
  rw [←List.length_append]
  rw [List.length_map,dimensions] at a
  exact a.symm

theorem large (legal:u.Legal):128≤physical u.n:=by
  have a:=legal.1;have l:=legal.2.1;unfold physical Input.n at *;omega

theorem extent (legal:u.Legal) (next:Reach T sc u (after c)) :
    (region T u (src c)).S≤directory T u.n+physical u.n*physical u.n:=by
  have a:=totalLen c
  have s:=(WordAudit.sizes legal).2.1
  obtain ⟨D,n,p⟩:=next
  have r:=p.valid.1
  obtain ⟨_,tr⟩:=p.valid.2.1
  have z:(Flat.axes (after c)).length≤6*grand u:=(r.state.bounded tr).2
  rw [dimensions] at z
  have e:span u=2*grand u:=by
    have even:=(WordRelative.Source.cycle c).1.restart.present.even
    unfold span grand ParityPriceDigits.count Input.n;omega
  have q:span u+2*totalC c=totalT c:=rfl
  rw [CardWords.total] at q
  let N:=physical u.n
  let M:=(src c).board.old.length+(src c).board.new.length
  have cm:16*M≤N:=by unfold M N;omega
  have prod:=Nat.mul_le_mul_left N cm
  rw [show N*(16*M)=16*(N*M) by ring] at prod
  have largeN:=large legal
  have bound:=Nat.mul_le_mul_right N (large legal)
  have eq:control T u.n=directory T u.n+41*N:=by unfold PortGauge.Reroll.control PortGauge.Deck.key N;omega
  simp only [region,eq,List.length_append]
  unfold M N at *
  omega
#print axioms extent
#print axioms tally
end Layout

end Flag
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
