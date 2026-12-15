import WordAuditPairRunway
import WordAuditPairAcquire
import WordAuditPrime
import WordGaugeUnary
namespace WordAudit.Foreign.Weave
open WordRAM WordRAM.Native WordRAM.Ordinary
open Merge (Loaded)
open Agenda (agenda job seed)
open Bisect (tree)
open Probe (index set set_index setpc nextpc set_ok Lines)
open ParityCode Lean.Grind
set_option maxHeartbeats 1900000
set_option maxRecDepth 5700
variable {b f g a c e n h d p q t k i j m r u v w z X Y Z:Nat}
variable {xs ys zs:List Nat}

variable {s t' u':Slots} {c' d':Plot} {o:Atom} {pc:Nat}

variable {y:Slots} {l:Nat}

variable {D A T P Q:Nat}

variable {N:Nat}

variable {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F w} {I:InputROM b w}
    {σ τ υ:State b w} {H:File b} {prog:List Code} {charge slots:Nat}

open FiveIndexCost (depth)
open WordRAM.FieldCPU.Arena (Shown pinned)
open StencilPort (header)
open RollCode (Tape)
open ParityRectRun



open StencilRelink (Buffer)

variable {tab:TensorBlocks.Table} {X₀:Tape F} {P₀:Type} {ctrl:Ctrl F P₀} {ptr:Nat}
  {S:FiveStore.Store F} {W:Nat}


open PortController (grand)

open PortBill (physical)
variable {Q:Type} {u:Input F Q}


open WordRAM.FieldCPU.DonorScan.Deck (Site)
open WordAudit.Pairs.Build (getArms acquire Arms)
open WordBootAuxCPU (atPC)

def positions (h pc:Nat):List Code:=
  emit (recover h) pc++(emit (runway h) (pc+width (recover h))++getArms)

theorem atEnd (h pc:Nat):(positions h pc).length=width (recover h)+width (runway h)+5:=by
  rw [positions,List.length_append,List.length_append,span,span];simp [getArms,Nat.add_assoc]

local notation "N₀" => physical u.n
local notation "Tab" => header tab
theorem positioned (state:Shown C ctrl tab N₀ ptr X₀ σ slots)
    (buf:Buffer tab S N₀ W ptr X₀) (key:index σ 14=k)
    (legal:u.Legal) (even:u.m%2=0)
    (ix:index σ (ptr+63*N₀)=u.g)
    (tag:index σ (ptr+63*N₀+1)=ParityPriceDigits.count u)
    (narrow:27≤X₀.ix (Tab+1))
    (L:Lines b pc (positions Tab pc) prog) (start:σ.pc.val=pc)
    (sm:Small b (slots+cacheCost N₀+runwayCost N₀)) (headerSmall:Small b (Tab+5))
    (wide:Small b 66):
    ∃τ Y fee,Run C I prog ⟨σ,H⟩ (.step (atPC τ Y (pc+(positions Tab pc).length))) fee ∧
      fee≤cacheCost N₀+runwayCost N₀+11 ∧ index τ 19=N₀ ∧ index τ 26=ptr+60*N₀ ∧
      Shown C ctrl tab N₀ ptr X₀ τ (slots+cacheCost N₀+runwayCost N₀) ∧
      (∀i,Small b i→27≤i→index τ i=index σ i) ∧
      Arms Y.env N₀ k (grand u) ∧ Y.main=H.main ∧ Y.aux=H.aux:=by
  let q:=pc+width (recover Tab)
  let s:=q+width (runway Tab)
  have site:Site prog b pc (emit (recover Tab) pc++(emit (runway Tab) q++getArms)):=
    ⟨L.cap,L.line⟩
  have loc:Lines b pc (emit (recover Tab) pc) prog:=⟨site.left.cap,site.left.line⟩
  have next:=site.right
  rw [span] at next
  have loc':Lines b q (emit (runway Tab) q) prog:=⟨next.left.cap,next.left.line⟩
  have third:=next.right
  rw [span] at third
  have loc'':Lines b s getArms prog:=⟨third.cap,third.line⟩
  obtain ⟨τ,f₁,p₁,w₁,go,g,sh,k₁⟩:=loadGrand (H:=H) (I:=I) state buf legal even ix tag
    narrow loc start (sm.down (by omega)) headerSmall
  obtain ⟨υ,f₂,p₂,w₂,go',v,l,new,k₂⟩:=runwayArgs (H:=H) (I:=I) sh buf narrow
    loc' go sm headerSmall
  have old:index υ 14=k:=by
    rw [k₂ 14 (wide.down (by decide)) (by decide) (by decide) (by decide),
        k₁ 14 (wide.down (by decide)) (by decide) (by decide) (by decide) (by decide),key]
  have funds:index υ 16=grand u:=by
    rw [k₂ 16 (wide.down (by decide)) (by decide) (by decide) (by decide),g]
  obtain ⟨Y,path,arms,main,aux⟩:=acquire (S:=H) (C:=C) (I:=I) loc'' go' wide old v funds
  rw [atEnd,←Nat.add_assoc,←Nat.add_assoc]
  refine ⟨υ,Y,_,(p₁.append p₂).append path,by omega,v,l,new,?_,arms,main,aux⟩
  intro i si lo
  exact (k₂ i si (by omega) (by omega) (by omega)).trans (k₁ i si (by omega) (by omega) (by omega) (by omega))

#print axioms positioned
end WordAudit.Foreign.Weave
