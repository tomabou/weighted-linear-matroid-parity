import PortLaunchReached

/-! A purely syntactic check on the emitted decoder proves preservation
of every high index and price cell, independent of what metadata any
particular caller places there. -/
namespace PortLaunch
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart
open TensorBlocks (Table)

def lowI : Adr → Bool
  | .reg k => decide (10 ≤ k ∧ k < 27)
  | _ => false
def lowP : Adr → Bool
  | .reg k => decide (k < 16)
  | _ => false
def safe : Inst → Bool
  | .lit d _ | .mov d _ | .inc d _ | .dec d _ => lowI d
  | .unitW d | .addW d _ _ | .subW d _ _ | .half d _ => lowP d
  | .le .. | .leW .. | .jump .. => true
  | _ => false

variable {F P : Type} {x y : Ctrl F P} {op : Inst} {pc : Nat}

theorem lowIndex (x : Ctrl F P) (d : Adr) (v pc : Nat) (ok : lowI d = true) :
    Low x (idx x pc (d.atReg x.index) v) := by
  cases d <;> simp only [lowI,decide_eq_true_eq,Bool.false_eq_true] at ok
  have m := ((Still.refl x).set ok.1 ok.2 v).low
  exact ⟨m.ix,m.field,m.value,m.result⟩

theorem lowValue (x : Ctrl F P) (d : Adr) (v : P) (pc : Nat) (ok : lowP d = true) :
    Low x (val x pc (d.atReg x.index) v) := by
  cases d <;> simp only [lowP,decide_eq_true_eq,Bool.false_eq_true] at ok
  have m := Low.price x ok v
  exact ⟨m.ix,m.field,m.value,m.result⟩

theorem lowJump (x : Ctrl F P) (pc : Nat) : Low x (jump x pc) :=
  ⟨fun _ _ => rfl,rfl,fun _ _ => rfl,rfl⟩

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {t : Table}

theorem lowStep (ok : safe op = true) (h : ParityCode.decode sc u x op = .step y) :
    Low x y := by
  cases op <;> simp only [safe,Bool.false_eq_true] at ok
  all_goals first | contradiction | skip
  all_goals
    simp only [ParityCode.decode,Op.step.injEq] at h
    subst y
    first
      | exact lowIndex _ _ _ _ ok
      | exact lowValue _ _ _ _ ok
      | exact lowJump _ _
      | split <;> exact lowJump _ _

theorem lowSegment {p : Program} {i : Nat} (ok : p.all safe = true)
    (r : Segment (ParityCode.code p sc u) x y i) : Low x y := by
  induction r with
  | stay => exact Low.refl _
  | @go a b c n e _ ih =>
    apply Low.trans _ ih
    apply lowStep _ e
    rw [List.getD_eq_getElem?_getD]
    cases q : p[a.pc]? with
    | some k =>
      exact List.all_eq_true.mp ok k (List.mem_of_getElem? q)
    | none =>
      rw [ParityCode.code,List.getD_eq_getElem?_getD,q] at e
      contradiction

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1800000 in
theorem fence (t : Table) : ((decoder t).emit 0).all safe = true := by rfl

theorem decoderLow {i : Nat} (h : Runs sc u (decoder t) x y i) : Low x y := by
  obtain ⟨j,_,r⟩ := h [] []
  simp only [List.length_nil,List.nil_append,List.append_nil] at r
  have f := lowSegment (fence t) r
  exact ⟨f.ix,f.field,f.value,f.result⟩

#print axioms lowIndex
#print axioms lowValue
#print axioms lowJump
#print axioms lowStep
#print axioms lowSegment
#print axioms fence
#print axioms decoderLow

end PortLaunch
