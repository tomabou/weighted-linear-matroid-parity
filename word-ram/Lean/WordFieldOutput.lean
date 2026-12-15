import WordFieldLink
import WordCPUSource
import PortOutput

/-! Transfer a completed ordinary output walk including the final termination
instruction, preserving its exact ordered answer and instruction count. -/
namespace WordRAM.FieldCPU.Terminal
open Ordinary Native ParityCode Lean.Grind ParityRectRun
open Address (price static Bounded)
open PortController (answer checked kept selected mark)
open ParitySquare (Walk)
set_option maxHeartbeats 1500000
set_option maxRecDepth 7300
set_option linter.unusedSectionVars false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {b f n j k pc : Nat} {sc : Scalars P} {u : Input F P}
  {C : Codec F f} {H : File b} {weights : Ix b→ Word b}
  {x y z : Ctrl F P} {q : List Code} {o : Answer}

theorem finish (p : ParityCode.code (erase q) sc u x=.finish o)
    (size : Size b u x) (fit : Small b (static (erase q))) :
    Tick C ⟨image b C u,weights⟩ q (state C H x) (.finish (o.map (·.map (row b)))) 1 := by
  unfold ParityCode.code at p
  have e:=p
  rw [erased] at e
  have which {v : Code} (s : ParityCode.decode sc u x (plain v)=.finish o) :
      v=.ordinary (plain v) ∧ price (plain v)=false := by
    cases v <;> try contradiction
    next op =>
      simp only [plain] at *
      cases g : price op with
      | true => rw [g] at s;contradiction
      | false => simp [g]
  obtain ⟨op,no⟩:=which e
  have a := Address.ok _ (fit.down (Address.static_ok (erase q) x.pc)) (by rw [erased];exact no)
  have g:=simulate sc C size _ a
  rw [p] at g
  have eq : fetch q (lower b C x)=.ordinary ((erase q).getD x.pc .abort) := by
    rw [erased]
    simpa only [fetch,lower,idx_eq size.pc] using op
  change Do C _ _ _ (fetch q (lower b C x)) _ _
  rw [eq]
  have step:=Do.core (C:=C) (I:=InputROM.mk (image b C u) weights) (σ:=lower b C x)
    (H:=H) ((erase q).getD x.pc .abort)
  dsimp only at step
  rw [g] at step
  exact step

theorem complete (p : Walk (ParityCode.code (erase q) sc u) x j o)
    (pre : Start q u x n) (space : Small b (n+j)) :
    Run C ⟨image b C u,weights⟩ q (state C H x) (.finish (o.map (·.map (row b)))) j := by
  induction p generalizing n with
  | finish step =>
    have sm:=space.down (Nat.le_add_right _ _)
    exact .one (finish step ⟨sm.down pre.rows,sm.down pre.pairs,sm.down pre.columns,sm.down pre.moves.1,
        fun i=>sm.down (pre.moves.2 i)⟩ (sm.down pre.prog))
  | @step x y t o step _ ih =>
    rw [show t+1=1+t by omega]
    have sm:=space.down (Nat.le_add_right _ _)
    have size : Size b u x :=
      ⟨sm.down pre.rows,sm.down pre.pairs,sm.down pre.columns,sm.down pre.moves.1,
        fun i=>sm.down (pre.moves.2 i)⟩
    have nxt : Start q u y (n+1) :=
      ⟨Address.growth pre.moves (Nat.le_trans (Address.static_ok _ _) pre.prog) step,
        Nat.le_succ_of_le pre.prog,Nat.le_succ_of_le pre.rows,
        Nat.le_succ_of_le pre.pairs,Nat.le_succ_of_le pre.columns⟩
    rw [show n+(t+1)=n+1+t by omega] at space
    exact .more (single step size (sm.down pre.prog)) (ih nxt space)

theorem reveals {g : Nat→F} (small : Small b u.n) :
    reveal ((answer u g j).map (·.map (row b)))=answer u g j := by
  unfold answer
  split
  · simp only [reveal,Option.map_some,List.map_map]
    apply congrArg some
    conv => rhs;rw [←List.map_id (kept g u.g)]
    apply List.map_congr_left
    intro i hi
    obtain ⟨k,mk,rfl⟩:=List.mem_map.mp (List.mem_filter.mp hi).1
    have hk:=List.mem_range.mp mk
    have r : 2*k+1≤u.n := by unfold Input.n;omega
    have l : 2*k≤u.n := by omega
    simp only [Function.comp_apply,id,row,pair,idx_eq (small.down l),idx_eq (small.down r)]
  rfl

open SinglePortStart ParityPad ParityLayout ParityBud PortController
variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

/-- This is a pure decoding identity. It neither requires nor proves optimality. -/
theorem decode_all (g : Nat→F) :
    ParityPenalty.decode u.G (extra u) u.w (penalty u sc) (selected u g) =
      answer u g (u.m/2) := by
  unfold answer ParityPenalty.decode
  by_cases pass : checked g u.g (u.m/2) = true
  · obtain ⟨same,low⟩ := ParityPenalty.upper u.G (extra u) u.w (penalty u sc)
      (disjoint u) _ (List.filter_sublist (p:=mark g))
    rw [ite_eq_left pass, onlyOriginal _ pass, same, ite_eq_left low]
    rfl
  · have part := (List.filter_append_perm (mark g) (ordinary u)).symm
    have notCheap : ¬ ParityBud.price (ParityPenalty.extend (extra u) u.w (penalty u sc))
        (selected u g) ≤ ParityPenalty.radius u.G u.w :=
      fun cheap => pass (noPenalty _ (ParityPenalty.real_only u.G (extra u) u.w
        (penalty u sc) (disjoint u) (high u sc) (selected u g) _ part cheap))
    rw [ite_eq_right pass,ite_eq_right notCheap]

#print axioms complete
#print axioms decode_all
end WordRAM.FieldCPU.Terminal
