import PortEpochTraverse
/-! A temporary bitmap for the union of selected real labels. Each bit
requires one linear walk over the *joint* list, not over each cut. -/

namespace PortEpoch.Physical.Reader
open Lean.Grind ParityCode ParityPrice ParityMachine
open PortChart hiding physical
open PortBill (physical)
open PeelArray (Block)
open PortChart.Exit (Harvest)
open ParityBud (ends)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P}
  {i j k r N n A B T R g q p : Nat} {L M : List Nat}

open PortChart.Replay (hop)
open PortController (grand)
open ForestLine.Executable (Desk)
open PortEpoch.Physical.Sparse
open PortArm (slot owner pointer Directory)
variable {a : Desk F P}

structure Quiet (x y : Ctrl F P) (A B : Nat) : Prop where
  vals : y.value=x.value
  field : y.field=x.field
  res : y.result=x.result
  same : ∀ i,i<A ∨ B≤i → y.index i=x.index i

theorem Quiet.refl (x : Ctrl F P) (A B : Nat) : Quiet x x A B :=
  ⟨rfl,rfl,rfl,fun _ _=>rfl⟩

theorem Quiet.trans (h : Quiet x y A B) (k : Quiet y z A B) : Quiet x z A B :=
  ⟨k.vals.trans h.vals,k.field.trans h.field,k.res.trans h.res,
    fun i v=>(k.same i v).trans (h.same i v)⟩

theorem Quiet.local (h : Quiet x y A B) (bounds : B≤22) : Print x y [] A B :=
  Print.empty ⟨h.field,h.res,fun _ _=>congrFun h.vals _⟩
    (fun i m=>h.same i (by omega))

def flag := equal 13 15 (block [.lit 14 1]) skip
def probe := block [.get 13 12,.inc 12] ;;ₚ flag
def trace := loop (.le 23 12) probe
def member := block [.mov 12 41,.lit 14 0] ;;ₚ trace

theorem probeRun (sc : Scalars P) (u : Input F P) (x : Ctrl F P) :
    ∃ y, Runs sc u probe x y 5 ∧ Quiet x y 12 15 ∧
    y.index 12=x.index 12+1 ∧
    y.index 14=(if x.index (x.index 12)=x.index 15 then 1 else x.index 14) := by
  let z:=after sc x [.get 13 12,.inc 12]
  have r : Runs sc u (block [.get 13 12,.inc 12]) x z 2:=straight sc u _ _
  have q : Quiet x z 12 15:=by
    refine ⟨rfl,rfl,rfl,?_⟩
    intro i h
    simp only [z,after,act]
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega)]
  by_cases e : x.index (x.index 12)=x.index 15
  · rw [ite_eq_left e]
    have sig : z.index 13=z.index 15:=e
    refine ⟨_,r.seq (Runs.eq sig (straight sc u z [.lit 14 1]) _),q.trans ?_,rfl,rfl⟩
    exact ⟨rfl,rfl,rfl,fun _ _=>set_ne _ _ (by omega)⟩
  · rw [ite_eq_right e]
    have sig : z.index 13≠z.index 15:=e
    exact ⟨_,r.seq (Runs.ne sig (Runs.skip _ _ _) _),q,rfl,rfl⟩

theorem traceRun (sc : Scalars P) (u : Input F P) (data : Block x.index (x.index 12) L)
    (low : 128≤x.index 12) (last : x.index 23=x.index 12+L.length) :
    ∃ y, Runs sc u trace x y (7*L.length+1) ∧ Quiet x y 12 15 ∧
    y.index 14=(if x.index 15∈L then 1 else x.index 14) := by
  induction L generalizing x with
  | nil =>
    have e : test x (.le 23 12):=by rw [test,last];simp
    refine ⟨_,Runs.stop sc u e _,Quiet.refl _ _ _,?_⟩
    simp
  | cons i L ih =>
    have e : ¬test x (.le 23 12):=by rw [test,last,List.length_cons];omega
    obtain ⟨z,r,q,d,h⟩:=probeRun sc u x
    rw [data.1] at h
    have res : Block z.index (z.index 12) L:=by
      rw [d]
      exact data.2.copy (fun j l _=>q.same j (by omega))
    obtain ⟨y,t,k,g⟩:=ih res (by omega) (by rw [q.same _ (by decide),last,d,List.length_cons];omega)
    refine ⟨_,(Runs.again e r t).mono (by rw [List.length_cons];omega),q.trans k,?_⟩
    rw [g,h,q.same _ (by decide)]
    simp only [List.mem_cons]
    grind only

theorem memberRun (sc : Scalars P) (u : Input F P) (data : Block x.index (x.index 41) L)
    (low : 128≤x.index 41) (last : x.index 23=x.index 41+L.length) :
    ∃ y, Runs sc u member x y (7*L.length+3) ∧ Quiet x y 12 15 ∧
    y.index 14=(decide (x.index 15∈L)).toNat := by
  let z:=after sc x [.mov 12 41,.lit 14 0]
  have q : Quiet x z 12 15:=by
    refine ⟨rfl,rfl,rfl,?_⟩
    intro i h
    simp only [z,after,act]
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega)]
  have b : z.index 12=x.index 41:=rfl
  have d : Block z.index (z.index 12) L:=by
    rw [b]
    exact data.copy (fun j l _=>q.same j (by omega))
  obtain ⟨y,t,k,g⟩:=traceRun sc u d low last
  refine ⟨_,((straight sc u x [.mov 12 41,.lit 14 0]).seq t).mono ?_,q.trans k,?_⟩
  · change 2+(7*L.length+1)≤_;omega
  rw [g,q.same _ (by decide),show z.index 14=0 from rfl]
  split <;> simp_all

#print axioms memberRun

end PortEpoch.Physical.Reader

