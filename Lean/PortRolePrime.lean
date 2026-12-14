import PortRoleRebuild
import PortDiscoveryWake

/-! Launch the second real four-bank query panel from a physical
discovery. The actual first contact, trigger labels, word lease, fresh
queue, archived chart and logical sample are all retained. -/
namespace PortRole
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open TensorBlocks (Table)
open PortScanArena (Arena Protected mark)
open StencilPort (header)
open ForestLine.Executable (Desk Frontline)
open PortClip (Risen AfterWake born risingDesk)
open PortPriorityWitness (Seen)
open PortLaunch.Records (ptr base)
open PortClockShift (code)
open PortScanTariff (packet)
open ParityPrice (Lex)
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v w orig : Ctrl F P} {t : Table}
  [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {D : Job F P} {cost : Cmd} {δ : Lex P} {prior : PortRosterBootPC.Ready t cost D orig}
  {i j R : Nat}
open PortRecordStart (original output roles Sources Payload Banks)
open PortRecordBank (Trees labels)
open PortLaunch (orderedR orderedC)
open PortRoster (Encoded Shows)
variable {a : Desk F P} {trees : Trees}
open PortPriorityDecode (Captured)
open PortDiscoveryWake (Lit)

def prime (t : Table) := boot t ;;ₚ rebuild t

abbrev afterDesk (prior : PortRosterBootPC.Ready t cost D orig) (δ : Lex P) (i j : Nat) :=
  (risingDesk prior δ i j).desk

structure Primed (prior : PortRosterBootPC.Ready t cost D orig)
    (δ : Lex P) (y : Ctrl F P) (i j : Nat) (trees : Trees) : Prop where
  circuit : AfterWake prior δ y i j
  words : Words D.u.n (orig.index 2) y ((born prior δ).rising i j).desk
  pair : PortClockShift.pair y=(i,j)
  signed : Signed D y
  high : y.index 97=orig.index 2+24*D.N
  dim : y.index 1=D.N
  heap : Banks y D.u.n (orig.index 2) (base t D) (task D (afterDesk prior δ i j)) trees
  first : y.index 27=output t D.u
  last : y.index 30≤roles t D.u

theorem Powered.panel (p : Powered prior δ y z i j)
    (h : Captured prior δ x i j) (r : Risen prior δ x y i j) :
    Plan t D (orig.index 2) (afterDesk prior δ i j) z := by
  have b := p.circuit.prepared
  refine ⟨p.circuit.arena,b.loaded.space,b.resident.buffer.live.factors.dim,
    b.resident.data,prior.toSorted.sample.perm,p.words,
    ⟨h.payload.small,fun k m=>?_⟩⟩
  obtain ⟨lo,hi⟩ := h.payload.small k m
  have keep (l : Nat) (low : 100≤l) (high : l<orig.index 2) : z.index l=x.index l :=
    (p.frame.keep l (by omega) (.inl (by unfold bank;omega))).trans
      (r.frame.same l (by omega) (.inl (by unfold mark;omega)))
  unfold PortLaunch.Records.Item
  rw [keep _ lo (by omega),keep _ (by omega) hi,p.frame.val,r.frame.val]
  exact h.payload.read k m

theorem Primed.panel (h : Primed prior δ x i j trees) :
    Plan t D (orig.index 2) (afterDesk prior δ i j) x :=
  ⟨h.circuit.arena,h.circuit.prepared.loaded.space,h.dim,h.circuit.prepared.resident.data,
    prior.toSorted.sample.perm,h.words,h.heap.words⟩

theorem Primed.relocate (h : Primed prior δ y i j trees) (dest : Nat) :
    Primed prior δ (jump y dest) i j trees := by
  have held (r : Nat) : PortRecordBank.Fixed r y (jump y dest) :=
    ⟨fun _ _ => rfl,fun _ _ => rfl,rfl,rfl⟩
  have b := h.heap
  have e := h.heap.send
  refine ⟨h.circuit.keep ⟨fun _ _ _ _=>rfl,fun _ _=>rfl,fun _ _ _=>rfl,rfl⟩ (fun _ _ _=>rfl),
    fun k m=>h.words k m,h.pair,h.signed.move rfl,h.high,h.dim,
    ⟨b.pointer,b.high,⟨e.low,e.high,e.rows,e.cols,e.data,e.link,e.mid,e.stop,e.count⟩,
      b.words.next (held _),fun r s => ?_⟩,h.first,h.last⟩
  have v := b.bank r s
  exact ⟨v.toStable.next (held _) (Nat.le_refl _),v.exactOrder⟩

theorem primeRun (h : Lit prior δ x i j) (wide : 128≤header t) :
    ∃ y trees, Runs D.sc D.u (prime t) x y (38*D.N*packet t D.u.n) ∧
      Primed prior δ y i j trees ∧
      ∀ k, orig.index 2+24*D.N≤k →
        k<orig.index 2+280*D.N ∨ orig.index 2+281*D.N≤k → y.index k=x.index k := by
  obtain ⟨u,w,r⟩ := h
  obtain ⟨v,b,p⟩ := bootRun w.seen r wide
  have panel := p.panel w r
  obtain ⟨y,trees,s,g,k,q,l⟩ := panel.rebuildRun wide
  have next := panel.after wide g k
  have ma := g.protect wide
  have c := p.circuit
  refine ⟨y,trees,(b.seq s).mono ?_,
    ⟨c.stays ma (g.stays wide panel.arena),next.words,(g.pair wide panel.arena).trans p.pair,
    ma.signed panel.arena p.signed,k.high,next.dim,k,q,l⟩,?_⟩
  · have low := Nat.mul_le_mul_left D.N (show 68≤packet t D.u.n by unfold packet;omega)
    have many : 64≤D.N := by unfold Job.N;have := D.positive;omega
    rw [Nat.mul_assoc 20,Nat.mul_assoc 38]
    omega
  intro m lb high
  have span := panel.span wide
  have N : D.N=physical D.u.n := rfl
  exact (g.high wide panel.arena m lb).trans (p.frame.keep m (by omega) (by unfold bank;omega))

#print axioms Powered.panel
#print axioms Primed.panel
#print axioms Primed.relocate
#print axioms primeRun

end PortRole
