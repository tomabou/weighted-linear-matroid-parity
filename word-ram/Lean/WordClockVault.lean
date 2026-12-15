import WordClockLabelsNative
import WordFieldBootExact
import WordClockAtlas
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

namespace Clock.Agenda
open WordAudit.Clock.Merge
open WordRAM.Native WordRAM.Ordinary
open WordRAM.Native.Alarm
variable {M : Nat→Int} {K : Nat} {lane sideBit : Bool}
variable {saved:Mem b}
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:ParityPrice.Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}

variable {ns:List Nat} {p:Nat}

open WordClockMin (task)

open WordRAM.FieldCPU
open WordAudit.Foreign.Weave (emit width)

namespace Shelf
open WordAudit.Foreign
open WordAudit.Foreign.Weave (Template)
variable {D₀ N G₀ ℓ T:Nat} {X Z:RollCode.Tape F} {tab:TensorBlocks.Table}


open WordRAM.FieldCPU.Repair.Reseat.LabelMap (publish retire fixed save restore Shadow)
open StencilStartup (directory)
open StencilPort (header)
open PortBill (physical)
open WordAudit.Foreign.Weave (Capped)

def vault (D N:Nat):=D+227*N
theorem funded (big:4≤u.m) (legal:u.Legal) (t:TensorBlocks.Table):
    let D:=directory t u.n
    let N:=physical u.n
    256≤N ∧ D+N*N≤Gauss.topAt t u ∧ vault D N+2*N≤D+N*N:=by
  have le:=legal.2.1
  have huge:256≤physical u.n:=by unfold physical;omega
  have:=Nat.mul_le_mul_right (physical u.n) huge
  have addr:directory t u.n=header t+8+3*physical u.n:=rfl
  dsimp only
  unfold Gauss.topAt vault
  dsimp only
  omega

structure Vault (τ:State b f) (D N g:Nat):Prop where
  saved:∃σ:State b f,Atlas σ D N g ∧ ∀i<2*N,index τ (vault D N+i)=index σ (cells D N+i)

theorem Vault.keep (h:Vault σ D₀ N G₀)
    (off:∀j,vault D₀ N≤j→j<vault D₀ N+2*N→index τ j=index σ j):Vault τ D₀ N G₀:=by
  obtain ⟨v,a,r⟩:=h.saved
  exact ⟨v,a,fun i hi=>(off _ (by omega) (by omega)).trans (r i hi)⟩

theorem Vault.relink (h:Vault σ D₀ N G₀)
    (current:∀j,vault D₀ N≤j→j<vault D₀ N+2*N→index σ j=X.ix j)
    (next:∀j,vault D₀ N≤j→j<vault D₀ N+2*N→index τ j=Z.ix j)
    (a:StencilRelink.Frame tab N D₀ X Z)
    (high:D₀+N*N≤X.ix (header tab+1)) (big:256≤N):Vault τ D₀ N G₀ ∧ D₀+N*N≤Z.ix (header tab+1):=by
  refine ⟨h.keep ?_,Nat.le_trans high a.base⟩
  intro j lo hi
  rw [next j lo hi,current j lo hi]
  unfold vault at lo hi
  have:=Nat.mul_le_mul_right N big
  exact a.free _ (by omega) (by omega)

theorem capture (a:Atlas σ D₀ N G₀)
    (lines:Lines b pc (emit save pc) prog) (pos:σ.pc.val=pc)
    (size:Capped (index σ) n) (room:Small b (n+(16*N+3)))
    (lo:26<cells D₀ N) (cap:Small b (vault D₀ N+2*N))
    (r24:index σ 24=cells D₀ N) (r25:index σ 25=vault D₀ N)
    (r26:index σ 26=cells D₀ N+2*N):
    ∃τ j,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) j ∧ j≤16*N+3 ∧ τ.pc.val=pc+width save ∧
      Vault τ D₀ N G₀ ∧ Shadow σ τ (cells D₀ N) (vault D₀ N) (index σ 13) (2*N):=by
  obtain ⟨τ,j,run,cost,fin,shadow⟩:=publish (C:=C) (I:=I) (H:=H) lines pos size
    (room.down (by omega)) lo (by unfold cells vault;omega) cap r24 r25 r26 rfl
  exact ⟨τ,j,run,by omega,fin,⟨σ,a,shadow.stored⟩,shadow⟩

theorem recover (a:Vault σ D₀ N G₀)
    (lines:Lines b pc (emit restore pc) prog) (pos:σ.pc.val=pc)
    (size:Capped (index σ) n) (room:Small b (n+(10*N+3)))
    (lo:26<cells D₀ N) (cap:Small b (vault D₀ N+2*N))
    (r24:index σ 24=cells D₀ N) (r25:index σ 25=vault D₀ N)
    (r26:index σ 26=cells D₀ N+2*N):
    ∃τ j,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) j ∧ j≤10*N+3 ∧ τ.pc.val=pc+width restore ∧
      Atlas τ D₀ N G₀ ∧ Vault τ D₀ N G₀ ∧ τ.data=σ.data ∧ τ.out=σ.out ∧
      ∀i,Small b i→fixed i→(i<cells D₀ N ∨ cells D₀ N+2*N≤i)→index τ i=index σ i:=by
  obtain ⟨v,atV,kept⟩:=a.saved
  obtain ⟨τ,j,run,cost,fin,eq,data,out⟩:=retire (C:=C) (I:=I) (H:=H) lines pos size
    (room.down (by omega)) lo (by unfold cells vault;omega) cap r24 r25 r26 kept
  have free (i:Nat) (si:Small b i) (k:fixed i) (d:i<cells D₀ N ∨ cells D₀ N+2*N≤i):index τ i=index σ i:=by
    rw [eq _ si k,ite_eq_right (by omega)]
  refine ⟨τ,j,run,by omega,fin,atV.keep ?_,a.keep ?_,data,out,free⟩
  · have:=atV.small
    have:=(small G₀ atV.okay).2.1
    intro i l h
    unfold links at h
    rw [eq i (cap.down (by unfold cells vault at *;omega)) (by unfold Repair.Reseat.LabelMap.fixed;omega),ite_eq_left (by omega)]
  intro i l h
  unfold vault at l h
  unfold cells at lo
  exact free _ (cap.down h.le) (by unfold Repair.Reseat.LabelMap.fixed;omega) (by unfold cells;omega)
#print axioms funded
#print axioms recover
end Shelf
end Clock.Agenda
end WordAudit
