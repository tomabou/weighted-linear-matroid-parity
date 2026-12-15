import WordHighUnpack
import WordBiasSource
namespace WordRAM.Native.Reentry
open Lean.Grind ParityCode ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open WordRelative.Source
open WordWide (lit)
open Ordinary WordGram
open WordBootAuxCPU (atPC)
open WordBootGate (save ownEnv)
open FieldCPU.Gift (Charged)
open Low32 (Const)
open WordRoll.Buckets (shiftEnd shiftStart)
open Low32.Salary.Carry (remaining)
set_option linter.unusedSectionVars false
set_option maxRecDepth 6400
set_option maxHeartbeats 1500000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {r w b m k K : Nat}
  {c : Cursor sc u} {T : TensorBlocks.Table}
  {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {prog : List Code}
  {V : Store} {M : Nat→Int} {A H B G : File b} {L : Nat→Nat→Int}


open WordOrbit.Address (axes)
open Low32.Salary.Gather (desc)
open Consult.Roster (Slot)
open Alarm (Label Ground)
open WordRelative (Tagged)
open Repack (clear clearAt clearStore flagsAt)

theorem unroll {i:Nat} {X:ParityPrice.Lex P} {g:Nat→Int}
    (s:Slot sc M V (desc w (grand u)) m i X g) (tag:Tagged sc (Ground u) X g)
    (bound:∀j<grand u,(g j).natAbs≤16) :
    Stitch.Resident sc (Ground u) V M (desc w (grand u)) m i X := by
  let f:Nat→Int:=fun j=>if j<grand u then g j else 0
  have eq (ls:List Nat) (lim:∀j∈ls,j<grand u) : ParityRoute.code f ls=ParityRoute.code g ls:=by
    induction ls with
    | nil=>rfl
    | cons j js ih=>
      have a:=lim j (.head _)
      have z:=ih (fun j hj=>lim j (.tail _ hj))
      simp only [ParityRoute.code,z,show f j=g j from ite_eq_left a]
  refine ⟨s.live,s.main,f,?_,?_,?_⟩
  · unfold Tagged
    rw [eq _ (fun _ h=>List.mem_range.mp h)]
    exact tag
  · intro j;unfold f;split
    · have:=bound j ‹_›;omega
    omega
  funext z
  rw [s.dig];unfold fill desc
  split
  · simp [f,show grand u-1-(z.1*w+z.2)<grand u by omega]
  rfl

abbrev size (c:Cursor sc u) := shiftEnd (contactAt c).x.harvest u
abbrev source (c:Cursor sc u) := shiftStart (contactAt c).x.harvest u
abbrev origin (c:Cursor sc u) := remaining (contactAt c).x.harvest u+1

structure Restarted (c:Cursor sc u) (B:File b) (r w K:Nat) (V:Store) (M:Nat→Int) : Prop where
  env : ReadyFile B (size c)
  reset : Virtual.StateOf B V M (size c) r w K (fun _=>0) (fun _=>0) 1
  counter : atReg B.env .old 1
  terms : atReg B.env .terms 4
  dir : Repack.Active.Directory B.main (fun i=>source c+i) (axes (after c)) (size c)
  pin : get B.main .gram 13 0 1=origin c
  focus : Bias.Focused sc u (after c) V M (desc w (grand u)) (size c) (origin c)
  zero : Slot sc M V (desc w (grand u)) (size c) 0 0 (fun _=>0)
  prices : ∀i∈axes (after c),Label sc (Ground u) V M (desc w (grand u)) (size c)
    (source c+i) ((after c).book.p i)

def restart : List Code := unpack++flagsAt

theorem resumeAt (front tail:List Code) (pc:Small b (front.length+10))
    (s:Charged c A H L r w K) (parked:Saved H.aux r w (size c)) (frame:Frame H B) :
    ∃D V M, Run C I (front++restart++tail) (atPC σ B front.length) (.step (atPC σ D (front.length+11))) 346 ∧
      Restarted c D r w K V M ∧ D.main .gram=B.main .gram ∧ D.main .digit=B.main .digit ∧
      D.aux .gram=B.aux .gram ∧ D.aux .digit=B.aux .digit := by
  obtain ⟨V,M,tab,z,o,p⟩:=s.slots
  have room:=s.reg.fixed.space
  obtain ⟨D,run,td,rd,e,f⟩:=unpackAt (C:=C) (I:=I) (σ:=σ) front (flagsAt++tail) (pc.down (by omega))
    room tab frame parked
  have len:(front++unpack).length=front.length+7:=by rw [List.length_append];rfl
  have u₁:=clearAt (C:=C) (I:=I) (σ:=σ) (H:=D) (front++unpack) tail
    (pc.down (by rw [len])) (room.down (by decide))
  rw [len] at u₁
  simp only [restart,List.append_assoc] at u₁ run ⊢
  have high:(clear D).main .gram=B.main .gram:=by rw [←e];rfl
  have stay (i j:Nat) : get (clear D).main .gram 13 i j=get H.main .gram 13 i j := by
    rw [←frame.high];unfold get;rw [high]
  refine ⟨clear D,V,M,run.append u₁,⟨⟨rd.hit,rd.blk,rd.dig,rd.constants.one,rd.constants.neg,room⟩,
    clearStore td (room.down (by decide)),decode (room.down (by decide)),decode (room.down (by decide)),
    ⟨s.dir.zero,s.dir.addr,fun _ mi=>(stay _ _).trans (s.dir.row _ mi),s.dir.bound⟩,
    (stay _ _).trans s.address,⟨o.live,_,⟨s.source,o.main⟩,funext o.dig,s.align⟩,z,?_⟩,high,?_,?_,?_⟩
  · intro i mi
    exact ⟨unroll (p i mi) (s.raw.tag _ mi) (s.raw.bounded _ mi),
      by unfold source shiftStart;omega⟩
  · rw [←e];rfl
  · rw [←f];rfl
  · rw [←f];rfl

#print axioms resumeAt
end WordRAM.Native.Reentry
