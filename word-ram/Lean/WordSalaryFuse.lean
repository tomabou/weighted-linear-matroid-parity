import WordSalarySwitch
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

variable {P F : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {X Y : Lex P}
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


namespace Carry
open WordOrbit.Packed (previous back priorAxis maskBack onReal)
open Signed (Tiny tipTag)
open ParityBud (ends)
open Reopen.Gauge.Heritage
open Reopen.Gauge.Word (pad delta lowCode)
variable {H : Harvest F P} {routes : Nat→List Nat}
    {l d : Nat} {c : Cursor sc u}

open Source (contactAt)
open Ingest (Incoming Config aliases arranged assemble)
open WordOrbit.Packed (renew bound)
open RenewWrite
variable {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f}
    {file : File b} {prog : List Code} {pc p : Nat}
    {out : Mem b}


namespace Switch
open Ingest (Same bit inc lhs rhs)
variable {j : Nat} {e : Expr}

theorem away (s : Same old h 6 0 3) (sp : Small b p) (ne : p≠6) (j k : Nat) :
    get h .gram p j k=get old .gram p j k := by
  have e:=s.gr p sp j (idx b k).val (idx b k).isLt (.inl ne)
  simpa only [get,show idx b (idx b k).val=idx b k from Fin.ext (idx_eq (idx b k).isLt)] using e

theorem preserve (p : Const ρ) (s : Same old h 6 0 3)
    (a : Incoming old H L) (d : Cash.Dir old (axes x) dir)
    (r₀ : InputAt sc n x old dir r 0) :
    Incoming h H L ∧ Cash.Dir h (axes x) dir ∧ InputAt sc n x h dir r 0 := by
  have plane (k : Nat) (sm : k≤66) (ne : k≠6):=away s (p.space.down sm) ne
  have a₂:=plane 2 (by decide) (by decide)
  have a₅:=plane 5 (by decide) (by decide)
  have a₇:=plane 7 (by decide) (by decide)
  have a₁₀:=plane 10 (by decide) (by decide)
  have keep (i : Nat) (X : Lex P) (u : Has sc old n i X) : Has sc h n i X := by
    obtain ⟨f,z,sh⟩:=u.present
    exact ⟨f,⟨z.addr,fun k mk=>(plane 0 (by decide) (by decide) i k).trans (z.read _ mk),z.bound⟩,sh⟩
  exact ⟨⟨⟨fun _ mj=>(a₅ _ _).trans (a.labels _ mj),fun _ mj=>(a₅ _ _).trans (a.turns _ mj),
      fun _ mj=>(a₂ _ _).trans (a.fst _ mj),fun _ mj=>(a₂ _ _).trans (a.snd _ mj)⟩,
      fun _ mj=>(a₅ _ _).trans (a.roster _ mj),fun _ mk _ mi=>(a₇ _ _).trans (a.masks _ mk _ mi)⟩,
    fun _ mi=>(a₁₀ _ _).trans (d _ mi),
    ⟨fun i mi=>⟨(r₀.base i mi).1,keep _ _ (r₀.base i mi).2⟩,r₀.zero.1,keep _ _ r₀.zero.2⟩⟩

theorem fuse (en : Enabled T sc u (contactAt c).x)
    (source : Source.Reach T sc u (Source.after c))
    (s : Incoming file.main (contactAt c).x.harvest (axes (Source.after c)))
    (p : Config file.env (span u) (Source.after c).book.cs.length (axes (Source.after c)).length)
    (hdr : Header file.env (grand u) (axes (Source.after c)).length)
    (flags : Flags file.main (contactAt c).x.harvest u)
    (dir0 : Cash.Dir file.main (axes (contactAt c).x) dir)
    (high : ∀i∈axes (contactAt c).x,(axes (Source.after c)).length<dir i)
    (raw : InputAt sc (grand u) (contactAt c).x file.main dir r 0)
    (load : fetch prog σ=.execute false setup)
    (inst : fetch prog (next σ)=.execute false refresh) :
    ∃h cost,Run C I prog ⟨σ,file⟩ (.step ⟨next (next σ),{file with main:=h}⟩) cost ∧
      Flat.Index h (Source.after c).book (axes (Source.after c)) Ingest.dir (PortBill.physical u.n+1) ∧
      InputAt sc (grand u) (Source.after c) h Ingest.dir (PortBill.physical u.n+1) 0 ∧
      h .digit=file.main .digit ∧ cost≤budget (span u) (Source.after c).book.cs.length + 1 + fee u (Source.after c).book.cs.length (axes (Source.after c)).length := by
  let a := (contactAt c).x.harvest
  let z := Source.after c
  have eq : z.book.cs.length=(reserve a.board).cs.length := List.length_map _
  have reg : Config file.env (span u) (reserve a.board).cs.length (axes z).length := by rw [←eq];exact p
  obtain ⟨h,e,stable,q⟩:=prepare reg en.even flags
  obtain ⟨s',d',raw'⟩:=preserve p.toConst stable s dir0 raw
  have step : Tick C I prog ⟨σ,file⟩ (.step ⟨next σ,{file with main:=h}⟩)
      (budget (span u) z.book.cs.length+1) := by
    unfold Tick;rw [load,eq];exact .execute e
  obtain ⟨y,k,v,ix,inp,dg,le⟩:=install (C:=C) (I:=I) (file:={file with main:=h}) en source
    s' p hdr q d' high raw' inst
  exact ⟨_,_,.more step v,ix,inp,dg.trans (stable.other _ (by decide)),Nat.add_le_add_left le _⟩

#print axioms fuse

end Switch
end Carry
end Salary
end WordRAM.Native.Low32

