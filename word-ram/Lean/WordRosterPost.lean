import WordRosterRetain
namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {P F : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} 
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}


namespace Salary
open PortController (span totalColumns)
open WordOrbit
open WordSize (now)
open WordOrbit.Address (axes)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
open ParityGuard (Role move)
variable {x y z : Sheet F P} {a : Ready sc u x} {D E G : PortLedger.Record} {bill : Bill}
    {T : TensorBlocks.Table}

variable {dir send : Nat→Nat} {w : Books P} {L : List Nat}
    {o : Nat} {h' : Mem b}
open WordOrbit.Raw (changed)





namespace Carry.Switch
open Ingest (Same bit)

open PortEpoch.Physical.Sparse (reals)
open WordBootAuxCPU (atPC)

variable {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f}
    {file : File b} {prog : List Code} {pc p R w a d K : Nat}
    {V : Store} {M : Nat→Int}


open Consult.Roster (Common Slots)
open WordFredman (Cell)
open Gather (Setup desc)
open WordBootGate (save ownEnv)
open WordBootWeightAbs (compAt)
variable {en : Enabled T sc u x} {Q : Slots} {owner : Cell→Nat}
  {ot : Nat→Int} {role : ParityGuard.Role}

namespace Residual

open Ingest (Config Incoming)
open RenewWrite (Header)
variable {H : Harvest F P}

open Source (contactAt)
variable {c : Cursor sc u}

theorem reviveMore (en : Enabled T sc u (contactAt c).x)
    (source : Source.Reach T sc u (Source.after c))
    (s : Incoming file.main (contactAt c).x.harvest (axes (Source.after c)))
    (p : Config file.env (span u) (Source.after c).book.cs.length (axes (Source.after c)).length)
    (hdr : Header file.env (grand u) (axes (Source.after c)).length)
    (flags : Dues file.main (contactAt c).x.harvest u)
    (dir0 : Cash.Dir file.main (axes (contactAt c).x) dir)
    (high : ∀i∈axes (contactAt c).x,(axes (Source.after c)).length<dir i)
    (raw : InputAt sc (grand u) (contactAt c).x file.main dir r 0)
    (load : fetch prog σ=.execute false complete)
    (inst : fetch prog (next σ)=.execute false refresh) :
    ∃h cost,Run C I prog ⟨σ,file⟩ (.step ⟨next (next σ),{file with main:=h}⟩) cost ∧
      Flat.Index h (Source.after c).book (axes (Source.after c)) Ingest.dir (PortBill.physical u.n+1) ∧
      InputAt sc (grand u) (Source.after c) h Ingest.dir (PortBill.physical u.n+1) 0 ∧
      h .digit=file.main .digit ∧ Viewer h (contactAt c).x.harvest u dir ∧ Reserved file.main h ∧ cost≤fee (span u) (Source.after c).book.cs.length + 1 + Carry.fee u (Source.after c).book.cs.length (axes (Source.after c)).length := by
  let a := (contactAt c).x.harvest
  let z := Source.after c
  have eq : z.book.cs.length=(reserve a.board).cs.length := List.length_map _
  have reg : Config file.env (span u) (reserve a.board).cs.length (axes z).length := by rw [←eq];exact p
  obtain ⟨h,e,stable,q⟩:=close reg en.even flags
  obtain ⟨s',d',raw'⟩:=preserve p.toConst stable s dir0 raw
  have step : Tick C I prog ⟨σ,file⟩ (.step ⟨next σ,{file with main:=h}⟩)
      (fee (span u) z.book.cs.length+1) := by
    unfold Tick;rw [load,eq];exact .execute e
  obtain ⟨y,k,v,ix,inp,dg,view,keep,le⟩:=installMore (C:=C) (I:=I) (file:={file with main:=h}) en source
    s' p hdr q d' high raw' inst
  refine ⟨_,_,.more step v,ix,inp,dg.trans (stable.other _ (by decide)),view,⟨?_,?_⟩,Nat.add_le_add_left le _⟩
  · intro i si high j l
    rw [keep.pages i si high]
    simpa only [get,show idx b (idx b l).val=idx b l from Fin.ext (idx_eq (idx b l).isLt)]
      using stable.gr i si j (idx b l).val (idx b l).isLt (.inl (by omega))
  intro j l sl pos
  exact (keep.cells j l sl pos).trans (stable.gr 5 (p.space.down (by decide)) _ _ sl (.inl (by decide)))

#print axioms reviveMore
end Residual

end Carry.Switch
end Salary
end WordRAM.Native.Low32


