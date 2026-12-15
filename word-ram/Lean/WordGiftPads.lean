import WordGiftRegisters
namespace WordRAM.FieldCPU.Gift.Restore
open Ordinary Native ParityCode Lean.Grind
open Native.Probe (index set set_index set_ok Lines)
open WordBootAuxCPU (atPC inst jumpAt)
open WordBootGate (save captureAt ownEnv sameEnv)
open WordBootWeightInit (litAt)
set_option maxHeartbeats 1600000
set_option maxRecDepth 6400
set_option linter.unusedSectionVars false
variable {F : Type} [Lean.Grind.Field F] [DecidableEq F] {b f n i j k p t : Nat}
  {C : Codec F f} {I : InputROM b f} {σ τ : State b f} {H G L : File b}
  {prog : List Code}

open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open StencilRelink (Buffer)
open RollCode (Tape pack)
open StencilPort (header)
open StencilStartup (directory)
open PortBill (physical)
open PortController (grand)
open WordOrbit (Contact)
open WordOrbit.Address (axes)
open Native.Pane (Directory)
open Native.Low32
open Native.Low32.Salary
open Native.Low32.Salary.Gather (desc)
open Native.Consult.Roster (Common Slot Slots)
open WordRelative.Source (contactAt after)
open WordFredman (Cell)
open WordAudit.Foreign.Weave (emit recover cacheCost width OnHeader)
open Arena (Shown liftTape)
variable {P : Type} [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {T : TensorBlocks.Table} {s : Sheet F P}
  {V : Store} {M : Nat→Int} {Q : Slots} {m R w K W top : Nat}
  {x : Ctrl F P} {X : Tape F} {S : FiveStore.Store F} {name : Nat→Nat}
  {c : Cursor sc u} {D : Nat→Nat} {L₀ : Nat→Nat→Int}
  {front back : List Code} {weights : Ix b→Word b}

structure Pads (H : File b) (sc : Scalars P) (u : Input F P) (s : Sheet F P)
    (V : Store) (M : Nat→Int) (m R w K : Nat) (Q : Slots) (D : Nat→Nat) : Prop where
  store : TripleTable H V M m R w K
  keys : Registers sc u s V M Q m w
  saved : get H.main .gram 13 0 1=(Q.origin:Nat)
  ptr : ∀i∈axes s,get H.main .gram 13 (i+1) 0=D i
  prices : ∀i∈axes s,Entry sc u V M m w (D i) (s.book.p i)
  ordered : Roster.Journal.Placed H.main s
  mask : Chrono.Index H.main (physical u.n) s.book

theorem Pads.restore (r : Pads H sc u s V M m R w K Q D)
    (fr : Keeps H G) : Pads G sc u s V M m R w K Q D:=by
  have a:=r.store
  refine ⟨⟨?_,?_,by rw [fr.aux];exact a.aux,by rw [fr.main];exact a.main,a.norm,a.size⟩,r.keys,?_,?_,
    r.prices,?_,?_⟩
  · unfold atReg;rw [fr.br];exact a.br
  · unfold atReg;rw [fr.bw];exact a.bw
  · rw [fr.main];exact r.saved
  · rw [fr.main];exact r.ptr
  · rw [fr.main];exact r.ordered
  rw [fr.main];exact r.mask

theorem Pads.prepare (r : Pads H sc u s V M m R w K Q D)
    (labels : Small b m) (blocks : Small b (2*R)) :
    ∃L₀,AtContact H sc u s D L₀ V M m R w:=by
  classical
  have all (i : Nat) : ∃l : Nat→Int,i∈axes s→
      WordRelative.Tagged sc (List.range (grand u)) (s.book.p i) l ∧
      (∀j,-16≤l j ∧ l j≤16) ∧ V (D i)=fill (desc w (grand u)) l:=by
    by_cases mi : i∈axes s
    · obtain ⟨a,k⟩:=(r.prices _ mi).aux
      exact ⟨a,fun _=>k⟩
    exact ⟨fun _=>0,fun m=>False.elim (mi m)⟩
  choose l spec using all
  have positive : 0<m:=Nat.lt_of_le_of_lt (Nat.zero_le _) r.keys.orig.live
  refine ⟨l,r.ordered,r.mask,⟨labels,blocks,⟨positive,r.ptr,fun i mi=>(r.prices i mi).live⟩,?_⟩,
    fun i mi=>(spec i mi).1,?_⟩
  · intro i mi
    refine ⟨(r.prices i mi).live,(r.prices i mi).main,?_⟩
    rw [(spec i mi).2.2];exact fun _=>rfl
  intro i mi j _
  have:= (spec i mi).2.1 j;omega

#print axioms Pads.restore
#print axioms Pads.prepare
end WordRAM.FieldCPU.Gift.Restore
