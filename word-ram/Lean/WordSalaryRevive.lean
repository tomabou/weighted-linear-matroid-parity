import WordSalaryGrant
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

theorem Outside.pass (s : Const ρ) (q : Outside old h n d)
    (l : Incoming old H L) (a : Cash.Dir old (axes x) dir)
    (base : InputAt sc n x old dir r 0) (pre : r≤d) :
    Incoming h H L ∧ Cash.Dir h (axes x) dir ∧ InputAt sc n x h dir r 0 := by
  have f₅:=q.pages 5 (s.space.down (by decide)) (by decide) (by decide) (by decide)
  have f₂:=q.pages 2 (s.space.down (by decide)) (by decide) (by decide) (by decide)
  have f₇:=q.pages 7 (s.space.down (by decide)) (by decide) (by decide) (by decide)
  have f₁₀:=q.pages 10 (s.space.down (by decide)) (by decide) (by decide) (by decide)
  have low (i : Nat) (lt : i<r) (X : ParityPrice.Lex P) (u : Has sc old n i X) : Has sc h n i X := by
    obtain ⟨f,z,sh⟩:=u.present
    exact ⟨f,⟨z.addr,fun k mk=>(q.data i (by omega) k mk).trans (z.read _ mk),z.bound⟩,sh⟩
  exact ⟨⟨⟨fun _ mj=>(f₅ _ _).trans (l.labels _ mj),fun _ mj=>(f₅ _ _).trans (l.turns _ mj),
      fun _ mj=>(f₂ _ _).trans (l.fst _ mj),fun _ mj=>(f₂ _ _).trans (l.snd _ mj)⟩,
      fun _ mj=>(f₅ _ _).trans (l.roster _ mj),fun _ mk _ mi=>(f₇ _ _).trans (l.masks _ mk _ mi)⟩,
    fun _ mi=>(f₁₀ _ _).trans (a _ mi),
    ⟨fun i mi=>⟨(base.base i mi).1,low _ (base.base i mi).1 _ (base.base i mi).2⟩,
      base.zero.1,low _ base.zero.1 _ base.zero.2⟩⟩

theorem revive (en : Enabled T sc u (contactAt c).x)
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
      h .digit=file.main .digit ∧ cost≤fee (span u) (Source.after c).book.cs.length + 1 + Carry.fee u (Source.after c).book.cs.length (axes (Source.after c)).length := by
  let a := (contactAt c).x.harvest
  let z := Source.after c
  have eq : z.book.cs.length=(reserve a.board).cs.length := List.length_map _
  have reg : Config file.env (span u) (reserve a.board).cs.length (axes z).length := by rw [←eq];exact p
  obtain ⟨h,e,stable,q⟩:=close reg en.even flags
  obtain ⟨s',d',raw'⟩:=preserve p.toConst stable s dir0 raw
  have step : Tick C I prog ⟨σ,file⟩ (.step ⟨next σ,{file with main:=h}⟩)
      (fee (span u) z.book.cs.length+1) := by
    unfold Tick;rw [load,eq];exact .execute e
  obtain ⟨y,k,v,ix,inp,dg,le⟩:=install (C:=C) (I:=I) (file:={file with main:=h}) en source
    s' p hdr q d' high raw' inst
  exact ⟨_,_,.more step v,ix,inp,dg.trans (stable.other _ (by decide)),Nat.add_le_add_left le _⟩

#print axioms revive
end Residual

end Carry.Switch
end Salary
end WordRAM.Native.Low32

