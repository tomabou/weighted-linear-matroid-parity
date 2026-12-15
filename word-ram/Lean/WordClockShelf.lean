import WordClockLane
import WordAuditShape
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
open PortBill (physical)
open FiveIndexCost (depth)
open WordAudit.Foreign.Weave (Template Begin Capped)
variable {D₀ N G₀ ℓ T:Nat} {X Z:RollCode.Tape F} {tab:TensorBlocks.Table}

def height (g:Nat):=(6*g).log2+1
def span (g:Nat):=2^height g
def cells (D N:Nat):=D+42*N
def links (D N g:Nat):=cells D N+5*span g
def mark (D N g:Nat):=links D N g+3*height g+6*span g
def lbuf (D N g:Nat):=mark D N g+1
def rbuf (D N g:Nat):=lbuf D N g+span g

theorem small (g:Nat) (pos:0<g):
    6*g<span g ∧ span g≤12*g ∧ height g+1≤span g ∧ height g≤depth (6*g):=by
  have v:=Nat.log2_self_le (n:=6*g) (by omega)
  have h:=Nat.lt_log2_self (n:=6*g)
  have r:∀m:Nat,m+1≤2^m:=by
    intro m;induction m with
    | zero=>decide
    | succ m ih=>rw [Nat.pow_succ];omega
  refine ⟨h,?_,r _,?_⟩
  · unfold span height;rw [Nat.pow_succ];omega
  have:=FiveIndexCost.monotone (show 6*g≤2*(6*g) by omega)
  unfold depth height;omega

theorem deck (legal:u.Legal):0<grand u ∧ 32*grand u≤physical u.n:=by
  have g:=legal.1;have h:=legal.2.1
  unfold Input.n at h
  unfold grand physical ParityPriceDigits.count Input.n
  omega

theorem layout (pos:0<G₀) (narrow:32*G₀≤N):
    rbuf D₀ N G₀+span G₀≤D₀+48*N:=by
  have h:=small G₀ pos
  unfold rbuf lbuf mark links cells
  omega

theorem space (pos:0<G₀) (narrow:32*G₀≤N) (cap:Small b (D₀+48*N)):
    Weave.Space b (mark D₀ N G₀) (cells D₀ N) (links D₀ N G₀)
      (lbuf D₀ N G₀) (rbuf D₀ N G₀) (height G₀) (span G₀):=by
  have z:=layout (D₀:=D₀) pos narrow
  refine ⟨by unfold cells;omega,by unfold lbuf;omega,by unfold rbuf lbuf;omega,
    .inl (Nat.le_refl _),⟨cap.down (by unfold rbuf at z;omega),cap.down z⟩,
    by unfold links;omega,Nat.le_refl _,rfl⟩

theorem generate (G₀:Nat) (pos:0<G₀) (narrow:32*G₀≤N) (cap:Small b (D₀+48*N))
    (pre:Begin (index σ) (mark D₀ N G₀) (cells D₀ N) (links D₀ N G₀)
      (lbuf D₀ N G₀) (rbuf D₀ N G₀) (height G₀))
    (L:Lines b pc (emit Weave.program pc) prog) (entry:σ.pc.val=pc)
    (low:Arena.Low σ n) (sm:Small b (n+Weave.cost (span G₀) (height G₀))):
    ∃τ fee,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) fee ∧
      fee≤700000*(G₀*G₀) ∧ τ.pc.val=pc+width Weave.program ∧
      Template τ (cells D₀ N) (links D₀ N G₀) (lbuf D₀ N G₀) (rbuf D₀ N G₀) (height G₀) (span G₀) ∧
      (∀i,Small b i→26<i→(i<D₀+42*N∨D₀+48*N≤i)→index τ i=index σ i) ∧
      τ.data=σ.data ∧ τ.out=σ.out:=by
  have h:=small G₀ pos
  obtain ⟨τ,fee,ev,bill,exit,template,keep,data,out⟩:=Weave.construct (C:=C) (I:=I) (H:=H)
    (space pos narrow cap) pre L entry (slots:=n) (fun i=>low (idx _ i)) sm
  have high:=layout (D₀:=D₀) pos narrow
  unfold rbuf lbuf at high
  exact ⟨τ,fee,ev,Nat.le_trans bill (Weave.charge_bound pos (by omega) (by omega)),exit,template,
    fun i si l off=>keep i si l (by unfold cells;omega),data,out⟩

theorem invoice (pos:0<G₀) (bound:(task x).xs.length≤6*G₀):
    price x r w (height G₀)≤G₀*(depth (6*G₀)+1)*(600+12*unit r w):=by
  have h:=small G₀ pos
  let T:=G₀*(depth (6*G₀)+1)
  have larger:span G₀*height G₀≤12*T:=by
    unfold T;rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul h.2.1 (Nat.le.step h.2.2.2)
  have charges:=Nat.mul_le_mul_right (7+unit r w) larger
  rw [Nat.mul_comm 12 T,Nat.mul_assoc T,Nat.mul_add 12] at charges
  have key:G₀≤T:=by unfold T;rw [Nat.mul_add,Nat.mul_one];omega
  unfold price registerFee Gather.cost trimmedFee sortCharge
  change 16*(task x).xs.length+4*span G₀+5+1+
    (14*span G₀+span G₀*height G₀*(7+unit r w)+11*span G₀+5)≤_
  rw [Nat.mul_add T] at charges
  unfold T at charges
  rw [Nat.mul_add (G₀*(depth (6*G₀)+1))]
  omega

#print axioms generate
#print axioms invoice
end Shelf
end Clock.Agenda
end WordAudit
