import PeelImage
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Realization of one support query. The conditional increment or
decrement is guarded by ParityCode.Inst.iszero, never by proof input. -/
namespace PeelProbe
open Lean.Grind PeelCode PeelImage ParityCode ParityRectRun
open RollCode (Tape pack)
open TensorBlocks (Table)
open FiveStore (Store eval)

def sense (t : Table) := StencilShearScalar.readCell t false 22
def span (t : Table) := StencilCode.size (sense t)+2
def fee (t : Table) (w : Nat) := 2 + StencilRawRead.cost t w + 2
def block (t : Table) (up : Bool) (d pc : Nat) :=
  StencilCode.emit (sense t) pc ++
    [Inst.iszero (.reg 1) (pc+span t),instr (adjust up d)]

theorem length (t : Table) (up : Bool) (d pc : Nat) :
    (block t up d pc).length=span t := by
  simp [block,span,StencilCode.length]

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  (sc : Scalars P) (u : Input F P) (ctrl : Ctrl F P) (front back : Program)
  {x y : Tape F} {t : Table} {s : Store F} {N w D p q d : Nat} {b : State}

theorem atomic (y : Tape F) (a : PeelCode.Op) :
    code (front ++ instr a :: back) sc u (pack ctrl y front.length) =
      .step (pack ctrl (move y a) (front.length+1)) := by
  rw [code,QuadDetCompiler.fetch (by rfl)];cases a <;> rfl

theorem zero (a : PeelCode.Op) (h : y.mem 1=0) :
    Segment (code (front ++ [Inst.iszero (.reg 1) (front.length+2),instr a] ++ back) sc u)
      (pack ctrl y front.length) (pack ctrl y (front.length+2)) 1 := by
  apply Segment.go _ (.stay _)
  simp only [List.append_assoc,List.cons_append,List.nil_append]
  rw [code,QuadDetCompiler.fetch (by rfl)]
  simp only [decode,Adr.atReg,pack,h,if_true]

theorem nz (a : PeelCode.Op) (h : y.mem 1≠0) :
    Segment (code (front ++ [Inst.iszero (.reg 1) (front.length+2),instr a] ++ back) sc u)
      (pack ctrl y front.length) (pack ctrl (move y a) (front.length+2)) 2 := by
  have r := atomic sc u ctrl (front++[Inst.iszero (.reg 1) (front.length+2)]) back y a
  simp only [List.append_assoc,List.cons_append,List.nil_append,List.length_append,
    List.length_cons,List.length_nil] at r ⊢
  apply Segment.go _ (.go r (.stay _))
  rw [code,QuadDetCompiler.fetch (by rfl)]
  simp only [decode,Adr.atReg,pack,h,if_false]

theorem probe (up : Bool) (im : Image t s N w D p q x y b)
    (cap : N≤64*w*w) (h : d<27) (l : b.r 0<N) (r : b.r 1<N) :
    ∃ z j, Segment (code (front ++ block t up d front.length ++ back) sc u)
      (pack ctrl y front.length) (pack ctrl z (front.length+span t)) j ∧
      j≤fee t w ∧ Image t s N w D p q x z (tested (scope s N p q) b up d) := by
  obtain ⟨z,run,pr,cell,field⟩ := StencilShearScalar.read false im.live cap
    (by decide : 22≤22) (im.reg 0 (by decide)) (im.reg 1 (by decide)) l r
  change z.mem 1=eval s (b.r 0) (b.r 1) at cell
  have im' := im.read pr field
  let a := adjust up d
  let start := front ++ StencilCode.emit (sense t) front.length
  let branch := Inst.iszero (.reg 1) (front.length+span t)
  obtain ⟨i,e,m⟩ := StencilCode.bounded sc u run ctrl front ([branch,instr a]++back)
  have len : start.length=front.length+StencilCode.size (sense t) := by
    rw [List.length_append,StencilCode.length]
  have endAt : start.length+2=front.length+span t := by rw [len,span,Nat.add_assoc]
  change StencilCode.Runs (sense t) y z _ at run
  change Segment (code (start ++ ([branch,instr a]++back)) sc u) _
    (pack ctrl z (front.length+StencilCode.size (sense t))) i at e
  rw [←len] at e
  have eq : front ++ block t up d front.length ++ back = start ++ ([branch,instr a]++back) := by
    simp only [start,block,branch,a,List.append_assoc]
  rw [eq,←endAt]
  by_cases f : eval s (b.r 0) (b.r 1)=0
  · have last := zero sc u ctrl start back a (cell.trans f)
    rw [List.append_assoc,endAt] at last
    rw [endAt]
    refine ⟨z,_,QuadDetCompiler.join e last,by unfold fee;omega,?_⟩
    simpa [tested,scope,PortForcedMatch.lit,f] using im'
  have last := nz sc u ctrl start back a (show z.mem 1≠0 from fun z0 => f (cell.symm.trans z0))
  rw [List.append_assoc,endAt] at last
  rw [endAt]
  have ok : a.ok=true := by cases up <;> simp [a,adjust,PeelCode.Op.ok,h]
  have safe : a.safe (scope s N p q) b := by cases up <;> exact trivial
  refine ⟨_,_,QuadDetCompiler.join e last,by unfold fee;omega,?_⟩
  simpa [tested,scope,PortForcedMatch.lit,f,a] using im'.move ok safe

#print axioms probe
end PeelProbe
