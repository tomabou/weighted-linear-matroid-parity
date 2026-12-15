import WordFieldWrap
/-! Actual release child with one contiguous program: the 6 instruction
prologue, 60-word filter+release body and 5 instruction epilogue.
The primary field store survives both destructive sorts. -/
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

namespace Foreign.Select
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
open WordRAM.FieldCPU.Portal (Armed Holes enter dest complete Doors)
open WordRAM.FieldCPU.Joined (Exits)
open StencilRelink (Buffer)
open RollCode (Tape pack)
variable {X:Tape F} {ctrl:Ctrl F P} {seed:Nat} {out:Exits}
   {recipe:RollKernel.Recipe .rect (2*seed) (4*seed+1)} {S:FiveStore.Store F}
   {N W ptr:Nat} {weights : Ix b→Word b}
   {es : List (FiveStore.Op F)} {bills reads host : Nat} {post : Machine b f→Prop}

def due (u:Input F P) (x:Sheet F P) (j r w:Nat) :=
  186*grand u+12+Notify.price (grand u) r w (depth (6*grand u)) (chosen x j).length

def response (u:Input F P) (x:Sheet F P) (j k:Nat) (t:WordAudit.Tick F P) (name:Nat→Nat) :=
  if grand u+j∈t.units then some (name ((qtile u x k).port (grand u+j))) else none

theorem issueDriver {bill:Bill} {t:WordAudit.Tick F P}
    (track:Tracked u x D) (paid:Debit a D y E bill) (issue:Issued u x bill D E t)
    (mj:j∈t.children) (L:Doors b pc out prog) (atPc:σ.pc.val=pc+2)
    (finish:Small b out.found) (absent:Small b out.absent)
    (pre:Start prog u (pack ctrl X (pc+2)) n)
    (shown:Shown C ctrl recipe.tab N ptr X σ n)
    (buffer:Buffer recipe.tab S N W ptr X)
    (holes:Holes recipe.tab N ptr X p q (chosen x j).length)
    (bank:LowBank sc (grand u) z.book buf) (pin:Pinned z x name top)
    (orig:Ready sc u z)
    (decks:∀τ,Armed σ τ→Deck τ 6 name (axes x) (axes x).length ∧
      Small b (index τ 8+(axes x).length) ∧
      Shape τ cursor p q base g (grand u) (depth (6*grand u)) (chosen x j).length)
    (resident:∀k δ,t.key=some (k,δ)→Resident sc u z x buf k j H name mapping c g top r w ∧
      index σ 16=name (Notify.entry x k))
    (tail:∀k δ,t.key=some (k,δ)→∀ (υ : State b f) (Y : File b),
      υ.pc.val=dest out (response u x j k t name)→
      (∀ i,response u x j k t name=some i→index υ 20=i)→
      Shown C ctrl recipe.tab N ptr X υ (n+due u x j r w)→
      Driver recipe C u weights prog post S es bills ⟨υ,Y⟩ reads host) :
    Driver recipe C u weights prog post S es bills ⟨σ,H⟩ reads (due u x j r w+host) := by
  obtain ⟨ρ,push,pos,saved⟩:=enter (C:=C) (I:=env C u weights) (H:=H) L atPc
  obtain ⟨deck,hi,shape⟩:=decks _ saved
  obtain ⟨k,δ,key,execute⟩:=on_issue (C:=C) (I:=env C u weights) (H:=H)
    (mapping:=mapping) (c:=c) (r:=r) (w:=w) track paid issue mj L.process pos
    (L.hit.cap.down (Nat.le_add_right _ _)) (L.miss.cap.down (Nat.le_add_right _ _))
    deck hi bank pin orig shape
  obtain ⟨loaded,entry⟩:=resident k δ key
  obtain ⟨τ,Y,cost,run,ans,frame,le⟩:=execute loaded
    ((saved.keep 16 (L.low.down (by decide)) (by decide) (by decide) (by decide) (by decide)).trans entry)
  obtain ⟨υ,path,pc',result,ok⟩:=complete L finish absent pre shown buffer holes push saved run ans frame
  have credit : 6+cost+5≤due u x j r w := by unfold due;omega
  refine Driver.pad (Nat.le_refl reads) (Nat.add_le_add_right credit host)
    (.host path (tail k δ key υ Y pc' result ?_))
  exact ⟨ok.keep,ok.data,ok.out,fun i h=>Nat.le_trans (ok.low i h) (Nat.add_le_add_left credit n)⟩

#print axioms issueDriver
end Foreign.Select
end WordAudit
