import WordAddressPrice
import PortChartSweepPlays
import FiveBill
/-! Physical buffers at arbitrary positive reset width.  A Counted
segment is an actual successful width-triggered FiveStoreBudget.run;
there is no explicit reset. Indexed relates logical axes, not all raw
labels, to never-recycled physical names. -/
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

structure Counted (b : Nat) (S T : Store F) (es : List (Op F)) (n m : Nat) : Prop where
  done : ∃ j,run b S es=some (T,j)
  ranks : adds es≤n
  touches : FiveBill.touches es≤m
  clean : forced es=0

theorem app (h : run b S es=some (T,i)) (g : run b T fs=some (U,j)) :
    run b S (es++fs)=some (U,i+j) := by
  induction es generalizing S i with
  | nil =>
    simp only [FiveStoreBudget.run,Option.some.injEq,Prod.mk.injEq] at h
    rw [h.1,←h.2,Nat.zero_add,List.nil_append];exact g
  | cons op es ih =>
    rw [FiveStoreBudget.run] at h
    rw [List.cons_append,FiveStoreBudget.run]
    cases e : tick b S op with
    | none => rw [e] at h;contradiction
    | some p =>
      rw [e,Option.bind_some] at h
      simp only [Option.bind_some]
      cases t : run b p.1 es with
      | none => rw [t] at h;contradiction
      | some q =>
        obtain ⟨T₁,n⟩:=q
        rw [t,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
        dsimp only at h
        rw [h.1] at t
        rw [ih t,Option.map_some,←h.2,Nat.add_assoc]

theorem Counted.nil (S : Store F) (b : Nat) : Counted b S S [] 0 0 :=
  ⟨⟨0,rfl⟩,Nat.le_refl _,Nat.le_refl _,rfl⟩

theorem Counted.plus (h : Counted b S T es n m) (g : Counted b T U fs c k) :
    Counted b S U (es++fs) (n+c) (m+k) := by
  obtain ⟨i,p⟩:=h.done
  obtain ⟨j,q⟩:=g.done
  refine ⟨⟨_,app p q⟩,?_,?_,?_⟩
  · simp only [adds,List.map_append,List.sum_append_nat]
    exact Nat.add_le_add h.ranks g.ranks
  · simp only [FiveBill.touches,List.map_append,List.sum_append_nat]
    exact Nat.add_le_add h.touches g.touches
  have e:=h.clean
  have f:=g.clean
  unfold forced at *
  simp only [List.map_append,List.sum_append_nat,e,f,Nat.zero_add]

theorem Counted.le (h : Counted b S T es n m) (a : n≤c) (l : m≤k) : Counted b S T es c k :=
  ⟨h.done,Nat.le_trans h.ranks a,Nat.le_trans h.touches l,h.clean⟩

theorem Counted.width (h : Counted b S T es n m) (v : FiveStore.width S<b) :
    FiveStore.width T<b ∧ ∃ j,run b S es=some (T,j) ∧
      j*b+FiveStore.width T ≤ FiveStore.width S+n := by
  obtain ⟨j,p⟩:=h.done
  refine ⟨FiveStoreBudget.width_bound p v,j,p,?_⟩
  simpa [h.clean] using Nat.le_trans (FiveStoreBudget.budget p)
    (Nat.add_le_add (Nat.add_le_add_left h.ranks _) (Nat.le_refl _))

def live (s : Frontline F P) (i : Nat) := i∈s.desk.shelf.axes
def Rules (s : Frontline F P) (name : Nat→Nat) :=
  Lift (live s) name (owns s.desk s.mark)

structure Indexed (s : Frontline F P) (name : Nat→Nat) (top : Nat) : Prop where
  lt : ∀ i,live s i→name i<top
  inj : ∀ i j,live s i→live s j→name i=name j→i=j

theorem index {x : RoundState.Rotor.Sheet F P} (h : Fits x name top) :
    Indexed x.line name top := ⟨h.lt,fun i j m l=>h.inj i m j l⟩

def Match (s : Frontline F P) (name : Nat→Nat) (S : Store F) :=
  ∀ i,live s i→∀ j,live s j→s.desk.shelf.M i j=eval S (name i) (name j)

def Blank (S : Store F) (top : Nat) := ∀ i j,top≤i ∨ top≤j → eval S i j=0

structure Model (s : Frontline F P) (name : Nat→Nat) (top : Nat) (S : Store F) : Prop
    extends Indexed s name top where
  eq : Match s name S
  blank : Blank S top
  own : Owned S (Rules s name)

def base (s : Frontline F P) (i j : Nat) : F :=
  match s.desk.shelf.axes[i]?,s.desk.shelf.axes[j]? with
  | some x,some y => s.desk.shelf.M x y
  | _,_ => 0

theorem init (x : RoundState.Rotor.Sheet F P) :
    Model x.line (WordOrbit.Address.initial x) (axes x).length (FiveStore.initial (base x.line)) := by
  refine ⟨index (start x),?_,?_,.initial _⟩
  · intro i m j l
    rw [FiveStore.initial_exact]
    have p:=List.idxOf_lt_length_iff.mpr m
    have q:=List.idxOf_lt_length_iff.mpr l
    simp only [WordOrbit.Address.initial,axes,base,List.getElem?_eq_getElem p,List.getElem_idxOf p,
      List.getElem?_eq_getElem q,List.getElem_idxOf q]
  intro i j off
  rw [FiveStore.initial_exact]
  rcases off with h|h
  · simp only [base,List.getElem?_eq_none h]
  simp only [base,List.getElem?_eq_none h]
  cases x.line.desk.shelf.axes[i]? <;> rfl

#print axioms init
#print axioms Counted.width
end WordField
