import WordClockShelf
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

theorem pattern_eq (d p q n:Nat):
    Foreign.Agenda.agenda d p q n=agenda d p q n:=by
  induction d generalizing p q n with
  | zero=>rfl
  | succ d ih=>rw [Foreign.Agenda.agenda,agenda];rw [ih,ih];rfl

structure Atlas (σ:State b f) (D N g:Nat):Prop where
  okay:0<g
  small:32*g≤N
  room:Small b (D+48*N)
  data:∀j i,(agenda (height g) (lbuf D N g) (rbuf D N g) (span g))[j]?=some i→
    index σ (cells D N+j)=i

def Covers (σ τ:State b f) (D N g:Nat):Prop:=
  ∀j,cells D N≤j→j<links D N g→index τ j=index σ j

theorem toAtlas (pos:0<G₀) (narrow:32*G₀≤N) (cap:Small b (D₀+48*N))
    (h:Template σ (cells D₀ N) (links D₀ N G₀) (lbuf D₀ N G₀) (rbuf D₀ N G₀) (height G₀) (span G₀)):
    Atlas σ D₀ N G₀:=
  ⟨pos,narrow,cap,fun j i e=>h.shape.prepare.cells _ _ (by rw [pattern_eq];exact e)⟩

theorem Atlas.keep (h:Atlas σ D₀ N G₀) (c:Covers σ τ D₀ N G₀):Atlas τ D₀ N G₀:=by
  refine ⟨h.okay,h.small,h.room,?_⟩
  intro j i e
  have l:=(List.getElem?_eq_some_iff.mp e).choose
  have k:=agenda_size (height G₀) (lbuf D₀ N G₀) (rbuf D₀ N G₀) (span G₀)
  exact (c _ (by omega) (by unfold links;unfold span at *;omega)).trans (h.data _ _ e)

theorem relink (h:Atlas σ D₀ N G₀)
    (current:∀j,cells D₀ N≤j→j<links D₀ N G₀→index σ j=X.ix j)
    (next:∀j,cells D₀ N≤j→j<links D₀ N G₀→index τ j=Z.ix j)
    (a:StencilRelink.Frame tab N D₀ X Z)
    (high:D₀+48*N≤X.ix (StencilPort.header tab+1)):Atlas τ D₀ N G₀:=by
  have box:=layout (D₀:=D₀) h.okay h.small
  unfold rbuf lbuf mark at box
  apply h.keep
  intro j l u
  rw [next j l u,current j l u]
  unfold cells at l
  exact a.free _ (by omega) (by omega)

structure Ports (σ:State b f) (base d p q:Nat):Prop where
  cursor:index σ 11=base
  tail:index σ 12=base+(5*2^d-5)
  zero:index σ 2=0
  origin:index σ 8=seed d p q
  first:index σ 13=q
  last:index σ 14=q+2^d
  top:index σ 21=index σ 8
  bound:index σ 22=index σ 8+2^d

theorem pattern (h:Atlas σ D₀ N G₀)
    (v:Ports σ (cells D₀ N) (height G₀) (lbuf D₀ N G₀) (rbuf D₀ N G₀)):
    Pattern σ (cells D₀ N) (height G₀) (lbuf D₀ N G₀) (rbuf D₀ N G₀):=by
  let P:=lbuf D₀ N G₀;let Q:=rbuf D₀ N G₀
  have q:=agenda_size (height G₀) P Q (span G₀)
  have u:=space h.okay h.small h.room
  have lo:=u.low
  have r:cells D₀ N+(agenda (height G₀) P Q (span G₀)).length≤links D₀ N G₀:=by
    unfold links;unfold span at *;omega
  have g:=layout (D₀:=D₀) h.okay h.small
  unfold rbuf lbuf mark at g
  refine ⟨⟨by omega,h.room.down (Nat.le_trans r (by omega)),v.cursor,h.data⟩,
    v.tail.trans (congrArg _ ?_),⟨?_,?_,u.endpoints.1,u.endpoints.2,u.separation⟩,by omega,
    v.zero,v.origin,v.first,v.last,v.top,v.bound⟩
  · change 5*2^height G₀-5=(agenda (height G₀) P Q (span G₀)).length;omega
  · exact Nat.le_trans r (by unfold lbuf mark;omega)
  exact Nat.le_trans r (by unfold rbuf lbuf mark;omega)

#print axioms pattern
#print axioms relink
end Shelf
end Clock.Agenda
end WordAudit
