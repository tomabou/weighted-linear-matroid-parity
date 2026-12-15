import WordFieldStream
/-! Legal argument generators, not supplied rank vectors. Every scalar,
mask and pivot referenced by these generators belongs to the CURRENT
view, after all earlier automatic resets. -/
namespace WordField
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Sweeper
open WordOrbit.Address
open FiveStore (Op Store eval dense width)
open FiveStoreBudget (tick tick_spec adds forced run)
open PortOwnership (Owned Lift)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s z y : Frontline F P} {w : Books P}
  {name : Nat→Nat} {S T U : Store F} {i j r d top b n m c k : Nat}
  {es fs : List (Op F)}
namespace Gate
variable {N high : Nat} {stage : Nat→Nat} {q : Plan} {lost : List Nat}

inductive Command (P : Type) (N : Nat) (S : Store F) : Op F → Prop where
  | form {s z : Frontline F P} {name stage : Nat→Nat} {top high : Nat} {J : Spec}
      (h : Model s name top S) (v : s.desk.shelf.Sparse)
      (a : Agree s z name stage top high) (ok : Safe s z J) (low : high≤N)
      (paint : ∃ job limit target, Painter.Fits z stage N J job limit target) :
      Command P N S (J.op s z stage)
  | detachRow {d : Nat} (lt : d<N) : Command P N S (.retireRow d)
  | detachCol {d : Nat} (lt : d<N) : Command P N S (.retireCol d)
  | shear (col : Bool) {d r i : Nat} (hd : d<N) (hr : r<N) (hi : i<N) :
      Command P N S (StencilGraft.op F col d r [i])

inductive Batch (P : Type) (N b : Nat) : Store F → List (Op F) → Store F → Prop where
  | stop (S : Store F) : Batch P N b S [] S
  | more {S T U : Store F} {o : Op F} {es : List (Op F)} {j : Nat}
      (cmd : Command P N S o) (ok : tick b S o=some (T,j))
      (tail : Batch P N b T es U) : Batch P N b S (o::es) U

theorem Batch.app (left : Batch P N b S es T) (right : Batch P N b T fs U) :
    Batch P N b S (es++fs) U := by
  induction left with
  | stop => exact right
  | more cmd ok _ ih => exact .more cmd ok (ih right)

theorem Batch.one {o : Op F} (cmd : Command P N S o) (ok : Counted b S T [o] n m) :
    Batch P N b S [o] T := by
  obtain ⟨j,g⟩:=ok.done
  rw [FiveStoreBudget.run] at g
  cases e : tick b S o with
  | none => rw [e] at g;contradiction
  | some p =>
    obtain ⟨U,i⟩:=p
    rw [e,Option.bind_some,FiveStoreBudget.run,Option.map_some] at g
    cases g
    exact .more cmd e (.stop _)

theorem Batch.retire (ok : ∀i∈lost,i<N)
    (g : FiveStoreBudget.run b S (detach F lost)=some (T,j)) : Batch P N b S (detach F lost) T := by
  induction lost generalizing S j with
  | nil => change some (S,0)=some (T,j) at g;cases g;exact .stop _
  | cons d ds ih =>
    have l:=ok _ List.mem_cons_self
    change FiveStoreBudget.run b S (.retireRow d::.retireCol d::detach F ds)=_ at g
    rw [FiveStoreBudget.run] at g
    cases e : tick b S (.retireRow d) with
    | none => rw [e] at g;contradiction
    | some p =>
      rw [e,Option.bind_some,FiveStoreBudget.run] at g
      cases f : tick b p.1 (.retireCol d) with
      | none => rw [f] at g;contradiction
      | some t =>
        rw [f,Option.bind_some] at g
        cases u : FiveStoreBudget.run b t.1 (detach F ds) with
        | none => rw [u] at g;contradiction
        | some w =>
          obtain ⟨U,i⟩:=w
          rw [u,Option.map_some,Option.map_some] at g
          cases g
          exact .more (.detachRow l) e (.more (.detachCol l) f
            (ih (fun _ m=>ok _ (List.mem_cons_of_mem _ m)) u))

theorem Batch.prepend {o : Op F} (cmd : Command P N S o) (ok : ∀i∈lost,i<N)
    (g : FiveStoreBudget.run b S (o::detach F lost)=some (T,j)) :
    Batch P N b S (o::detach F lost) T := by
  rw [FiveStoreBudget.run] at g
  cases e : tick b S o with
  | none => rw [e] at g;contradiction
  | some p =>
    rw [e,Option.bind_some] at g
    cases f : FiveStoreBudget.run b p.1 (detach F lost) with
    | none => rw [f] at g;contradiction
    | some w =>
      obtain ⟨U,i⟩:=w
      rw [f,Option.map_some] at g;cases g
      exact .more cmd e (Batch.retire ok f)

theorem changeBatch (h : Model s name top S) (v : s.desk.shelf.Sparse)
    (a : Agree s z name stage top high) (c : Change s z q lost) (able : Can s z q)
    (liveLost : ∀i∈lost,live s i) (low : high≤N) (b : Nat) :
    ∃ es T,Counted b S T es (1+2*lost.length) 0 ∧ Batch P N b S es T ∧ Model z stage high T := by
  have ok : ∀i∈lost.map name,i<N := by
    intro i m
    obtain ⟨l,memL,rfl⟩:=List.mem_map.mp m
    exact Nat.lt_of_lt_of_le (h.lt _ (liveLost _ memL)) (Nat.le_trans a.ge low)
  rcases able with e|nz
  · subst q
    obtain ⟨T,cost,post⟩:=skip h v a c b
    obtain ⟨_,g⟩:=cost.done
    exact ⟨_,T,cost.le (by omega) (Nat.le_refl _),Batch.retire ok g,post⟩
  obtain ⟨T,cost,post⟩:=execute h v a c b
  obtain ⟨_,g⟩:=cost.done
  exact ⟨_,T,cost,Batch.prepend (.form h v a nz.1 low (nz.2 h.toIndexed a low)) ok g,post⟩

#print axioms changeBatch
end Gate
end WordField
