import WordPriceLaunch
namespace WordSize
open Lean.Grind ParityCode ParityPrice ParityGuard ParityProgressWitness ParityShieldPort
  PortChart.Exit ForestLine.Executable
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
set_option linter.unusedSectionVars false
variable {F P : Type} [IntModule P] [LE P] [DecidableLE P] [DecidableEq F] [Field F]
  {sc : Scalars P} {u : Input F P} {a : Desk F P} {s : Frontline F P}
  {w : Books P} {mark : Nat → Option Nat}
  {i j k d t B S M A H n : Nat} {δ : Lex P} {π : Axis (Lex P)}

variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {z : Frontline F P} {v : Books P} {c : Cutout}

open ParityBud PortController SinglePortStart PortChart PortEvent PortPivot ParityMachine ParityRectRun
open ParityPriceDigits (count)
variable {y : Ctrl F P} {D : Job F P} {T : TensorBlocks.Table} {program : Cmd}


namespace Axis

def scalar (sc : Scalars P) : Axis P where
  R p z := p+p=z • sc.unitW
  zero := by rw [IntModule.zero_zsmul];grind
  add := by
    intro a b x y eq e
    rw [IntModule.add_zsmul,←eq,←e]
    grind only
  neg := by
    intro a x e
    rw [IntModule.neg_zsmul,←e]
    grind only
  half := by
    intro a x eq
    rw [IntModule.add_zsmul] at eq
    grind
  unique := by
    intro a x y eq e
    exact ParityPriceDigits.inject sc _ _ (eq.symm.trans e)

theorem ordered {x y : P} {i j : Int}
    (a : (scalar sc).R x i) (b : (scalar sc).R y j) : x≤y ↔ i≤j := by
  change x+x=i • sc.unitW at a
  change y+y=j • sc.unitW at b
  by_cases e : i<j
  · have := ParityPriceDigits.monotone sc i j e;grind
  by_cases g : j<i
  · have := ParityPriceDigits.monotone sc j i g;grind
  have q : i=j := by omega
  rw [q] at a ⊢
  grind

def Integers (sc : Scalars P) (u : Input F P) (W : Nat) :=
  ∀ i<u.g, (scalar sc).Whole W (u.weight i)

theorem Integers.of_eq {W : Nat}
    (h : ∀ i<u.g, ∃ z : Int,u.weight i=z • sc.unitW ∧ z.natAbs≤W) : Integers sc u W := by
  intro i m
  obtain ⟨v,e,b⟩ := h i m
  exact ⟨v,by change u.weight i+u.weight i=(v+v) • sc.unitW;rw [e,IntModule.add_zsmul],b⟩

theorem Whole.mono {α : Axis P} {p : P} (h : α.Whole A p) (le : A≤B) : α.Whole B p :=
  let ⟨z,a,b⟩ := h;⟨z,a,Nat.le_trans b le⟩

theorem Whole.total {α : Axis P} {ι : Type} (L : List ι) (p : ι → P)
    (h : ∀ i∈L, α.Whole B (p i)) : α.Whole (L.length*B) (L.map p).sum := by
  induction L with
  | nil => exact ⟨0,α.zero,Nat.zero_le _⟩
  | cons i L ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm,List.map_cons,List.sum_cons]
    exact (h i List.mem_cons_self).add (ih fun j m => h j (List.mem_cons_of_mem _ m))

def limit (g W : Nat) := W + (g*W+1)+(g*W+1)
open ParityPenalty
variable {W : Nat}

theorem Integers.radius (h : Integers sc u W) :
    (scalar sc).Whole (u.g*W) (ParityPenalty.radius u.G u.w) := by
  have eq : u.G.length=u.g := by simp [Input.G]
  rw [←eq]
  apply Whole.total
  intro e m
  obtain ⟨j,mj,rfl⟩ := List.mem_map.mp m
  have f := h j (List.mem_range.mp mj)
  change (scalar sc).Whole W (magnitude (u.weight (2*j/2)))
  rw [show 2*j/2=j by omega]
  unfold ParityPenalty.magnitude
  split
  · exact f
  exact f.neg

theorem unit : (scalar sc).Whole 1 sc.unitW := by
  refine ⟨1,?_,by decide⟩
  change sc.unitW+sc.unitW=((1:Int)+1) • sc.unitW
  rw [IntModule.add_zsmul,IntModule.one_zsmul]

theorem Integers.quotes (h : Integers sc u W) (i : Nat) :
    (scalar sc).Whole (limit u.g W) (PortController.quote sc u i) := by
  unfold PortController.quote limit
  split
  · exact (h _ (by assumption)).mono (by omega)
  split
  · exact ((h.radius.add h.radius).add unit).mono (by omega)
  exact ((h.radius.add unit).add (h.radius.add unit)).neg.mono (by omega)

theorem pair_eq (m : i<grand D.u) :
    (pairPrice D.x i).main+(pairPrice D.x i).main=PortController.quote D.sc D.u i := by
  change D.x.value (slot i)+D.x.value (slot i)=_
  rw [(D.stamped i m).1,D.sc.halves]

theorem Integers.pairs (h : Integers D.sc D.u W) (i) (m : i<grand D.u) :
    (scalar D.sc).primary.Small (limit D.u.g W) (pairPrice D.x i) := by
  have g := h.quotes i
  rw [←pair_eq m] at g
  exact g.exact

theorem Integers.seed (h : Integers D.sc D.u W) :
    Seed (scalar D.sc).primary (limit D.u.g W) D := by
  refine ⟨h.pairs,?_⟩
  intro r m
  have eq := pair_eq (D:=D) (i:=count D.u+r) (by unfold grand;omega)
  rw [PortController.quote,ite_eq_right (by unfold count;omega),ite_eq_right (by omega)] at eq
  have v : (pairPrice D.x (count D.u+r)).main= -(SinglePortStart.height D.u D.sc) := by grind
  change (scalar D.sc).Whole _ (pairPrice D.x (count D.u+r)).main
  rw [v]
  exact (h.radius.add unit).neg.mono (by unfold limit;omega)

#print axioms Integers.seed
#print axioms ordered
end Axis
end WordSize

