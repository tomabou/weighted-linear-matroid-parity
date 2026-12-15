import WordClockFrame
import WordGiftPads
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

open WordAudit (blockWidth blockCount blockDims)
open WordAudit.Foreign.Weave (loadDims)
open Seal (slot)

theorem Pads.banks (s0 : Pads H sc u s V M m R w K Q D)
    (tab : TripleTable G V M m R w K) (eq : G.main .gram=H.main .gram) :
    Pads G sc u s V M m R w K Q D:=by
  have getEq (i j k : Nat) : get G.main .gram i j k=get H.main .gram i j k:=by
    unfold get;rw [eq]
  have r:=s0.ordered
  have k:=s0.mask
  exact ⟨tab,s0.keys,(getEq ..).trans s0.saved,
    fun _ mi=>(getEq ..).trans (s0.ptr _ mi),s0.prices,
    ⟨fun _ mi=>(getEq ..).trans (r.left _ mi),fun _ mi=>(getEq ..).trans (r.right _ mi),
      fun _ mi=>(getEq ..).trans (r.keys _ mi),(getEq ..).trans r.count⟩,
    ⟨fun _ mi=>(getEq ..).trans (k.first _ mi),fun _ mi=>(getEq ..).trans (k.last _ mi),
      fun _ mi _ mj=>(getEq ..).trans (k.bits _ mi _ mj)⟩⟩

theorem Pads.clean (z : Pads H sc u s V M m R w K Q D)
    (p : Scratch.Clean H G) : Pads G sc u s V M m R w K Q D:=by
  have a (lane : Bool) : (G.bank lane) .gram=(H.bank lane) .gram:=by
    funext i j k
    exact p.bank lane .gram i j k (fun h=>by cases h.1 <;> contradiction)
  have d (lane : Bool) : (G.bank lane) .digit=(H.bank lane) .digit:=by
    funext i j k
    exact p.bank lane .digit i j k (fun h=>by cases h.1 <;> contradiction)
  have k:=z.store
  refine z.banks ⟨?_,?_,⟨?_,?_⟩,?_,k.norm,k.size⟩ (a false)
  · unfold atReg;rw [p.env _ (by decide) (by decide) (by decide)];exact k.br
  · unfold atReg;rw [p.env _ (by decide) (by decide) (by decide)];exact k.bw
  · intro t ht i hi j hj
    have e : G.aux .digit=H.aux .digit:=d true
    unfold get;rw [e];exact k.aux.digits _ ht _ hi _ hj
  · intro t ht i hi j hj
    have e : G.aux .gram=H.aux .gram:=a true
    unfold get;rw [e];exact k.aux.matrix _ ht _ hi _ hj
  intro i hi
  have e : G.main .digit=H.main .digit:=d false
  unfold get;rw [e];exact k.main i hi

#print axioms Pads.clean
end WordRAM.FieldCPU.Gift.Restore
