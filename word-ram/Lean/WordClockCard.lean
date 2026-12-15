import WordClockLane
import WordFieldDeckShape
import WordAuditLive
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

open Pane (address order)
open WordAudit.Foreign.Weave (OnHeader)
open Low32.Deck (flag)
variable {D₀ N shift limit:Nat} {X:RollCode.Tape F}

def codeFlag (lane sideBit:Bool):Nat:=if lane then (if sideBit then 4 else 3)
    else (if sideBit then 2 else 1)

theorem flag_eq (x:Sheet F P):
    flag x.line i=codeFlag lane sideBit ↔ admitted x lane sideBit i=true:=by
  simp only [admitted,FiveScan.high,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  change flag x.line i=codeFlag lane sideBit ↔
    (decide (i∈x.line.desk.shelf.rows)=sideBit ∧ (x.line.desk.s.g.role i=.plus ∨ x.line.desk.s.g.role i=.idle)) ∧
    decide (x.line.desk.s.g.role i=.plus)=lane
  unfold codeFlag flag
  by_cases h:i∈x.line.desk.shelf.rows <;>cases lane <;>cases sideBit <;>
    cases x.line.desk.s.g.role i <;> simp [h]

structure Card (σ:State b f) (D N shift:Nat) (x:Sheet F P) (name:Nat→Nat):Prop where
  low:26<D+11*N
  cap:Small b (D+60*N)
  size:(task x).xs.length≤N
  pos:26<shift
  bound:∀i∈(task x).xs,name i<N
  inject:∀i∈(task x).xs,∀j∈(task x).xs,name i=name j→i=j
  addr:∀j i,(task x).xs[j]?=some i→index σ (D+15*N+j)=address D N (name i)
  slot:∀i∈(task x).xs,index σ (address D N (name i)+1)=flag x.line i ∧
    index σ (address D N (name i)+2)=D+57*N+2*name i ∧
    index σ (D+57*N+2*name i)=address D N (name i) ∧
    index σ (D+57*N+2*name i+1)=shift+name i ∧
    index σ (address D N (name i))=x.line.desk.s.g.block i

theorem fromDeck (h:Low32.Deck.Result σ τ D₀ N shift x.line name)
    (a:Low32.Deck.Given σ H D₀ N x.line name) (dir:Pane.Directory b limit D₀ N X x.line name)
    (hdr:OnHeader σ X D₀ N) (sz:(task x).xs.length≤N) (lo:26<shift):
    Card τ D₀ N shift x name:=by
  have low:=a.low
  refine ⟨low,a.extent,sz,lo,a.bound,?_,?_,?_⟩
  · intro i mi j mj eq
    have v:=(a.ready i mi).1.inv
    rw [eq,(a.ready j mj).1.inv] at v
    omega
  · intro j i m
    have lj:j<(task x).xs.length:=(List.getElem?_eq_some_iff.mp m).choose
    have p:=h.same (D₀+15*N+j) (a.extent.down (by omega))
      (by unfold Low32.Deck.Clear Low32.Deck.away;omega)
    exact p.trans ((hdr _ (by omega) (by omega)).trans (dir.list j i m))
  intro i m
  have l:=a.bound i m
  have e:=h.live i m
  have z:=h.slots _ l
  refine ⟨e.1,e.2.1,z.1,z.2,(h.heads _ l).trans ((hdr _ ?_ ?_).trans ?_)⟩
  · unfold address;omega
  · unfold address;omega
  exact (dir.hdr _ m).block

theorem Card.inputs (c:Card σ D₀ N shift x name) 
    (r6:index σ 6=D₀+15*N) (r7:index σ 7=D₀+15*N+(task x).xs.length)
    (r15:index σ 15=codeFlag lane sideBit)
    (room:D₀+16*N≤index σ 8) (high:index σ 8+2^d≤D₀+57*N)
    (length:(task x).xs.length≤2^d):
    Roster σ x lane sideBit d (fun i=>shift+name i):=by
  have sl:(raw x lane sideBit).length≤2^d:=Nat.le_trans (List.length_filter_le _ _) length
  refine ⟨?_,by rw [r6,r7],sl,?_,?_⟩
  · intro j i m
    have low:=c.low
    have member:=List.mem_of_getElem? m
    have y:=c.slot _ member
    have r:=c.bound _ member
    have t:=c.size
    have oj:j<(task x).xs.length:=(List.getElem?_eq_some_iff.mp m).choose
    rw [r6]
    refine ⟨address D₀ N (name i),D₀+57*N+2*name i,by omega,by unfold address;omega,
      by omega,c.addr _ _ m,by rw [y.1,r15];exact flag_eq x,y.2.1,y.2.2.2.1,?_⟩
    intro z left right
    change z<index σ 8+(raw x lane sideBit).length at right
    unfold address;omega
  · intro i mi j mj eq
    exact c.inject i (List.mem_filter.mp mi).1 j (List.mem_filter.mp mj).1 (Nat.add_left_cancel eq)
  intro i _
  have:=c.pos;omega

#print axioms fromDeck
#print axioms Card.inputs
end Clock.Agenda
end WordAudit
