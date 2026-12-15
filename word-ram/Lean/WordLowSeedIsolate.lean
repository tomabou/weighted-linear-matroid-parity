import WordLowSeedStage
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



namespace Seed.Gate.Serial.Attach
open PortController (span totalColumns loc)
open WordBootAuxCPU (atPC)
open WordBootGate (sample save)
open WordBootCursor (write write_read write_other)
open WordBootWinner (WinnerAt)
open ParityPriceDigits (count)
variable {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {file : File b} {code : List Code}
    {p q B : Nat} {x : Ctrl F P} {T : TensorBlocks.Table} {d : PortPivot.Bid}

def hit (r : Nat) := r=1 ∨ r=2 ∨ r=8 ∨ r=11 ∨ r=12
instance (r : Nat) : Decidable (hit r) := by unfold hit;infer_instance
def legal : Code→Bool
  | .ordinary (.inc (.reg r) _) | .ordinary (.lit (.reg r) _) => decide (hit r)
  | .ordinary (.jump _) | .ordinary (.iszero _ _) | .ordinary (.le _ _ _)
  | .capture .. | .execute .. | .branch .. => true
  | _ => false

def Stable (σ τ : State b f) := ∀ i : Ix b,¬hit i.val → τ.ix i=σ.ix i

theorem step (reg : Small b 12) {op : Code} {y : Machine b f}
    (ok : legal op=true) (d : Do C I σ file op (.step y) q) : Stable σ y.cpu := by
  have st (r v : Nat) (h : hit r) : Stable σ (si σ (.reg r) v) := by
    intro i ne
    have sm : Small b r := reg.down (by unfold hit at h;omega)
    have e : i≠idx b r := by intro t;rw [t,idx_eq sm] at ne;exact ne h
    simp only [si,socket,Ordinary.next,go,ParityMachine.put,ite_eq_right e]
  generalize out : Out.step y=o at d
  cases d with
  | core op =>
    cases op <;> try contradiction
    all_goals simp only [dispatch,lift] at out
    all_goals first
      | rename_i a v;cases a <;> simp [legal] at ok;cases out;exact st _ _ ok
      | split at out <;> cases out <;> exact fun _ _=>rfl
      | cases out;exact fun _ _=>rfl
  | capture | execute => cases out;exact fun _ _=>rfl
  | branch => unfold chosen at out;split at out <;> cases out <;> exact fun _ _=>rfl
  | lit | compute | weight | prepare => contradiction

def isolated (p : Nat) := List.replicate p (Code.ordinary .abort) ++ full p

theorem transfer (front back : List Code) (r : Small b 12) {a y : Machine b f}
    (t : Tick C I (isolated front.length) a (.step y) q) :
    Tick C I (front++full front.length++back) a (.step y) q ∧ Stable a.cpu y.cpu := by
  have dead : fetch (isolated front.length) a.cpu≠.ordinary .abort := by
    intro h;unfold Tick at t;rw [h] at t
    generalize eq : Out.step y=o at t
    cases t;contradiction
  have here : ∃ i,i<(full front.length).length ∧ a.cpu.pc.val=front.length+i := by
    have high : a.cpu.pc.val < front.length + (full front.length).length := by
      by_contra h
      apply dead
      unfold Native.fetch isolated List.getD
      rw [List.getElem?_eq_none (by simp;omega)];rfl
    have low : front.length≤a.cpu.pc.val := by
      by_contra h
      apply dead
      unfold Native.fetch isolated List.getD
      rw [List.getElem?_append_left (by simp;omega),List.getElem?_replicate,ite_eq_left (by omega)]
      rfl
    exact ⟨a.cpu.pc.val-front.length,by omega,by omega⟩
  obtain ⟨i,hi,v⟩:=here
  have eq : fetch (isolated front.length) a.cpu= (full front.length)[i] := by
    unfold Native.fetch isolated List.getD
    rw [v,List.getElem?_append_right (by simp),List.length_replicate,Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem hi]
    rfl
  have eq' : fetch (front++full front.length++back) a.cpu=(full front.length)[i] := by
    unfold Native.fetch
    rw [v,WordBootCell.embedded front (full front.length) back i hi]
    simp [List.getD,hi]
  have all : (full front.length).all legal=true:=by rfl
  constructor
  · unfold Tick;rw [eq',←eq];exact t
  · refine step r ?_ t
    rw [eq]
    exact List.all_eq_true.mp all _ (List.getElem_mem hi)

theorem recover (front back : List Code) (r : Small b 12) {a y : Machine b f}
    (t : Run C I (isolated front.length) a (.step y) q) :
    Run C I (front++full front.length++back) a (.step y) q ∧ Stable a.cpu y.cpu := by
  generalize eq : Out.step y=o at t
  induction t with
  | one op =>
    cases eq
    have v:=transfer front back r op
    exact ⟨.one v.1,v.2⟩
  | more op _ ih =>
    specialize ih eq
    have v:=transfer front back r op
    exact ⟨.more v.1 ih.1,fun i hi=>(ih.2 i hi).trans (v.2 i hi)⟩

#print axioms recover

end Seed.Gate.Serial.Attach
end WordRAM.Native.Low32

