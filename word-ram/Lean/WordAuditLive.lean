import WordAuditStowed
import WordAuditConduit
import WordGaugeHeader
/-! The caller supplies a live-axis directory, not the chosen set or the answer. -/
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open ParityPriceRead (Enc)
open WordRAM
open WordGram (Terms combination)
variable {m k j i r w b v:Nat} {mem:Mem b} {ρ:Env b}

namespace Foreign.Weave
open WordAudit.Foreign.Select (Resident)
open WordAudit.Foreign.Merge
open WordRAM.Native WordRAM.Ordinary
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:ParityPrice.Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}


open WordOrbit.Address (axes)

open WordAudit.Anchor (Pinned matrix bid)
open WordOrbit.Raw (LowBank)
open PortChart.Exit.Doorway (Sites)
open FiveIndexCost (depth)
variable {buf:Nat→Nat→Int} {Y:File b} {cursor p miss front:Nat}


open WordRAM.FieldCPU (Driver Start env)
open WordRAM.FieldCPU.Arena (Shown)
open WordRAM.FieldCPU.Portal (Holes dest)
open WordRAM.FieldCPU.Portal.Loop (Armed enter complete Doors)
open WordRAM.FieldCPU.Joined (Exits)
open StencilRelink (Buffer)
open RollCode (Tape pack)
variable {X:Tape F} {ctrl:Ctrl F P} {seed:Nat} {out:Exits}
   {recipe:RollKernel.Recipe .rect (2*seed) (4*seed+1)} {S:FiveStore.Store F}
   {N W ptr:Nat} {weights : Ix b→Word b}
   {es : List (FiveStore.Op F)} {bills reads host : Nat} {post : Machine b f→Prop}


open WordRAM.Native.Pane (Directory address order)
open RollCode (Tape)
variable {R B A:Nat}

/-- Physical header range, deliberately not inferred from Shown:
ordinary field runs do not promise to preserve this range. -/
def OnHeader (σ:State b f) (X:Tape F) (R N:Nat) :=
  ∀i,R+11*N≤i→i<R+16*N→index σ i=X.ix i

theorem collect (dir:Pane.Directory b n R N X x.line name) (live:OnHeader σ X R N)
    (below:∀i∈axes x,name i<N) (length:(axes x).length≤N)
    (dest:R+16*N≤p) :
    Catalog (index σ) (R+15*N) p name (axes x):=by
  have lo:=dir.lo
  refine ⟨by omega,by omega,?_⟩
  intro j i hit
  have lt:j<(axes x).length:=(List.getElem?_eq_some_iff.mp hit).choose
  have mem:=List.mem_of_getElem? hit
  have small:=below i mem
  have deref:index σ (R+15*N+j)=address R N (name i):=
    (live _ (by omega) (by omega)).trans (dir.list j i hit)
  rw [deref]
  have read: X.ix (address R N (name i)+2)=name i:=(dir.hdr i mem).label
  unfold address at read ⊢
  exact ⟨by omega,by omega,(live _ (by omega) (by omega)).trans read⟩

variable {budget:Nat}

theorem liveDeck (dir:Pane.Directory b n R N X x.line name) (live:OnHeader σ X R N)
    (below:∀i∈axes x,name i<N) (length:(axes x).length≤N)
    (dest:R+16*N≤index σ 25)
    (clean:index σ 25+(axes x).length≤cursor ∧ index σ 25+(axes x).length≤base ∧
      index σ 25+(axes x).length≤p ∧ index σ 25+(axes x).length≤q)
    (src:index σ 26=R+15*N) (count:index σ 24=(axes x).length)
    (park:Stowed σ cursor base p q d v)
    (L:Lines b pc (emit copyDeck pc) prog) (start:σ.pc.val=pc)
    (size:Capped (index σ) budget) (sm:Small b (budget+(11*(axes x).length+4))) :
    ∃τ fee,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) fee ∧ fee≤11*(axes x).length+4 ∧
      τ.pc.val=pc+width copyDeck ∧ Corridor τ name (axes x) ∧
      index τ 24≤p ∧ index τ 24≤q ∧ Stowed τ cursor base p q d v ∧
      OnHeader τ X R N ∧
      (∀i,Small b i→Safe i→(i<index σ 25 ∨ index σ 25+(axes x).length≤i)→index τ i=index σ i) ∧
      τ.data=σ.data ∧ τ.out=σ.out := by
  have lo:=dir.lo
  have cap:Small b (index σ 25+(axes x).length):=sm.down (by have:=size 25;omega)
  have reg(i:Nat)(h:i≤26):Small b i:=cap.down (by omega)
  have entries:=collect dir live below length dest
  obtain ⟨t,body,first,last,data,held⟩:=copy_run entries src rfl count
  obtain ⟨τ,fee,path,pay,finish,exactState,out,ans⟩:=
    realize (C:=C) (I:=I) (H:=H) body L (reg _ (by decide)) start size sm
  have head: index τ 25=index σ 25:=(exactState _ (reg 25 (by decide))).trans first
  have endAt:index τ 24=index σ 25+(axes x).length:=(exactState _ (reg 24 (by decide))).trans last
  have keep (i:Nat) (si:Small b i) (ok:Safe i) (off:i<index σ 25 ∨ index σ 25+(axes x).length≤i):
      index τ i=index σ i:=(exactState i si).trans (held i ok off)
  have next:Stowed τ cursor base p q d v:=by
    refine park.keep ?_
    intro i si ok _ _
    exact keep i si (by unfold Safe Quiet;omega) (by omega)
  refine ⟨τ,fee,path,pay,finish,⟨by omega,by omega,?_,?_⟩,by omega,by omega,next,?_,keep,out,ans⟩
  · obtain ⟨ρ,temp,same⟩:=next
    have bound:=same 8 (reg 8 (by decide)) (by omega) (by omega) (by omega)
    have e:=temp.shape.dest
    have f:=Select.either d p q
    exact .inl (by omega)
  · intro j i hit
    have ht:j<(axes x).length:=(List.getElem?_eq_some_iff.mp hit).choose
    rw [head,exactState _ (cap.down (by omega))]
    exact data j i hit
  intro i low high
  exact (keep i (cap.down (by omega)) (by unfold Safe Quiet;omega) (.inl (by omega))).trans
    (live i low high)

#print axioms liveDeck
end Foreign.Weave
end WordAudit
