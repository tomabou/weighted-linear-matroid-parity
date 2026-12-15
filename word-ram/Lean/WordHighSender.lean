import WordHighResume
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
open WordRelative.Signed (Tiny)
open PortController (span)
open WordClockMin (hgt)
open Low32.Salary.Carry (tight renewal shiftedP)
open ParityPrice

theorem afterPrice (x:(after c).line.desk.s.Sender) :
    x.val<span u ∧ hgt (after c) x.val=(after c).book.p x.val := by
  have a:=Reopen.plus.mp x.property
  exact ⟨by have h:=a.2.1;rw [←PortController.totalColumns u (cycle c).2.2.2.2.1.state.even];omega,Reopen.barePrice a.1⟩

theorem newTiny (x:(after c).line.desk.s.Sender)
    (e:Enabled T sc u (contactAt c).x) : Tiny sc u 12 (hgt (after c) x.val) := by
  obtain ⟨real,p⟩:=afterPrice x
  rw [p]
  have rst := (cycle c).1.restart
  have mi : x.val<span u+2*(reserve (contactAt c).x.harvest.board).cs.length := by omega
  have a:=tight e rst (WordOrbit.Packed.priorAxis rst mi)
  change Tiny _ _ _ ((Compact.accounts _ _).p x.val)
  rw [renewal rst mi,shiftedP,ite_eq_left real]
  split
  · exact a.neg
  exact a

theorem sender (x:(after c).line.desk.s.Sender)
    (e:Enabled T sc u (contactAt c).x)
    (s:Restarted c B r w K V M) :
    Bias.Supply sc u (after c) x V M (desc w (grand u)) (size c) (source c+x.val) 0 (origin c) := by
  have hi:= (cycle c).2.2.2.2.1.state.mounted.st.armed.ready.live.live x.property
  have p:=s.prices _ hi
  rw [←(afterPrice x).2] at p
  obtain ⟨f,t,g⟩:=newTiny x e
  have d:=p.toResident.exactAux (α:=f) ⟨t,fun i=>by have:=g i;omega⟩ (by
    intro z i h
    unfold desc at h;split at h
    · simp only [Option.some.injEq] at h
      exact List.mem_range.mpr (by omega)
    contradiction)
  have q: Piece sc (Ground u) (0:ParityPrice.Lex P) (M 0) (fun _=>0) :=by
    refine ⟨?_,s.zero.main⟩
    rw [Tagged,ParityChain.code_zero _ _ (fun _ _ => rfl),ParityPriceRead.Enc,IntModule.zero_zsmul]
    change ((0:P)+0)+(0+0)=0
    grind
  have v : Piece sc (Ground u) (hgt (after c) x.val) (M (source c+x.val)) f:=⟨t,p.main⟩
  have w₀:=v.add q
  rw [show hgt (after c) x.val+0=hgt (after c) x.val by grind] at w₀
  refine Bias.fromPair p.live s.zero.live w₀ ?_ ?_ s.focus
  · intro j;rw [d,s.zero.dig];cases e:desc w (grand u) j <;> simp [fill,e]
  intro i;have:=g i;omega

#print axioms sender
end WordRAM.Native.Reentry
