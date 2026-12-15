import WordGaugeAlias
namespace WordRAM.Native.Low32.Ingest
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open Reopen
open WordOrbit.Packed WordOrbit.Address WordRelative.Source
open Flat (key atAxis)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3100000
set_option maxRecDepth 8200
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w : Books P}
  {R : Reg} {f : Nat→Nat→Int} {e : Expr} {xs : List Nat}

variable {a : Harvest F P} {routes : Nat→List Nat}
theorem calcL₀ (h : Mem b) (c : Config ρ n m t) (mj : j<m) (i : Nat) :
    Eval h (bind ρ .outer j) lhs (left n j i) 7 ∧ Fits b (left n j i) := by
  let σ := bind ρ .outer j
  have sj : atReg σ .outer j := decode (nat_fits (c.cuts.small.down (Nat.le_of_lt mj)))
  have e := c.full
  have plus : Fits b ((j:Int)+j) := by rw [←Int.natCast_add]; exact nat_fits (c.room.down (by omega))
  have sum : Fits b ((n:Int)+(j+j:Int)) := by
    rw [←Int.natCast_add,←Int.natCast_add]; exact nat_fits (c.room.down (by omega))
  have f : Fits b (left n j i) := nat_fits (c.room.down (by omega))
  have val : left n j i=(n:Int)+(j+j:Int)+1 := by unfold left;omega
  refine ⟨?_,f⟩
  rw [val]
  rw [val] at f
  exact .add (.add (var_read (show atReg σ .old n from c.spanReg))
    (.add (var_read sj) (var_read sj) plus) sum) (var_read (show atReg σ .labels 1 from c.one)) f

theorem calcR₀ (h : Mem b) (c : Config ρ n m t) (mj : j<m) (i : Nat) :
    Eval h (bind ρ .outer j) rhs (right n j i) 9 ∧ Fits b (right n j i) := by
  have f : Fits b (right n j i) := nat_fits (c.room.down (by have :=c.full;omega))
  have val : right n j i=left n j i+1 := by unfold right left;omega
  refine ⟨?_,f⟩
  rw [val]
  rw [val] at f
  exact .add (calcL₀ _ c mj i).1
    (var_read (show atReg (bind ρ .outer j) .labels 1 from c.one)) f


theorem writtenAt {z : Int} {k : Nat} {e e' e'' : Expr}
    (v : Eval h ρ (.load .gram e e' e'') z k) : Fits b z := by
  cases v with
  | load _ _ _=>exact Subtype.property _

theorem pairRun (r : a.Restart sc u routes) (l : Legacy h a)
    (c : Config ρ (span u) (reserve a.board).cs.length t)
    (j : Nat) (mj : j<(reserve a.board).cs.length)
    (frame : Same h out 5 0 1) (before : previousAt a u out (span u+2*j)) :
    ∃ y,Exec out (bind ρ .outer j) fetchPair y (82+88) ∧
      Same h y 5 0 1 ∧ previousAt a u y (span u+2*(j+1)) := by
  let n:=span u+2*j
  let u₁:=dir (previous a u n)
  let u₂:=dir (previous a u (n+1))
  let g:=put out .gram 5 (n+1) 0 u₁
  let z:=put g .gram 5 (n+2) 0 u₂
  let σ := bind ρ .outer j
  have sc : Const σ := ⟨c.one,c.neg,c.space⟩
  have eg : Same h g 5 0 1 := frame.add (i:=0) (by decide) _
  have ez : Same h z 5 0 1 := eg.add (i:=0) (by decide) _
  have fst := (fetch r c j mj l frame).1
  have snd := (fetch r c j mj l eg).2
  have run₁ : Exec out σ (.store .gram (lit 5) lhs .zero (fromSide (addr .outer 7))) g 82 :=
    .store (sc.literal _ (by decide)) (show Eval out σ lhs (n+1:Nat) 7 from (calcL₀ out c mj 0).1) zero_read fst
  have run₂ : Exec g σ (.store .gram (lit 5) rhs .zero (fromSide other)) z 88 :=
    .store (sc.literal _ (by decide)) (show Eval g σ rhs (n+2:Nat) 9 from (calcR₀ g c mj 0).1) zero_read snd
  refine ⟨_,.both run₁ run₂,ez,?_⟩
  intro i mi
  have sn : Small b (n+2) := c.room.down (by unfold n;have:=c.full;omega)
  have lt : i≤n+1 := by unfold n;omega
  have si : Small b (i+1) := sn.down (by omega)
  have sp : Small b 5 := c.space.down (by decide)
  unfold z
  rw [read_put _ _ _ sp si small_zero _ _ _ (writtenAt snd)]
  rcases Nat.lt_or_eq_of_le lt with ml|rfl
  · rw [ite_eq_right (by simp [show i≠n+1 by omega])]
    unfold g
    rw [read_put _ _ _ sp si small_zero _ _ _ (writtenAt fst)]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ml) with small|eq
    · rw [ite_eq_right (by simp [show i≠n by omega])]
      exact before i small
    rw [eq,ite_eq_left (by simp)]
  rw [ite_eq_left (by simp)]

theorem aliases (r : a.Restart sc u routes) (l : Legacy h a)
    (c : Config ρ (span u) (reserve a.board).cs.length t) :
    ∃ y,Exec h ρ emit y (8+22*span u+173*(reserve a.board).cs.length) ∧
      Same h y 5 0 1 ∧ previousAt a u y t := by
  obtain ⟨g,run,keep,ok⟩:=forwardReal r c h
  have val := GaugeClass.loop (i:=.outer) (body:=fetchPair) (c:=82+88) c.cuts
    (fun j o=>Same h o 5 0 1 ∧ previousAt a u o (span u+2*j))
    (h:=g) ⟨keep,ok⟩ (fun j mj _ line=>pairRun r l c j mj line.1 line.2)
  obtain ⟨z,run',eq,prev⟩:=val
  rw [c.full] at prev
  rw [show 8+22*span u+173*(reserve a.board).cs.length=
      4+span u*(19+3)+(4+(reserve a.board).cs.length*(82+88+3)) by omega]
  exact ⟨_,.both run run',eq,prev⟩

#print axioms aliases
end WordRAM.Native.Low32.Ingest
