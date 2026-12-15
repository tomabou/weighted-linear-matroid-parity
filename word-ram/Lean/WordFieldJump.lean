import WordField
import PortArmRetire
/-! Label-independent low-rank transitions. Output coordinates need
not be a subset of the incoming ones: they may include genuinely
fresh columns and rows, whose physical addresses are still blank. -/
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
variable {next : Nat→Nat} {high : Nat} {lost : List Nat}
  {u₁ v₁ : Nat→F}

def detach (F : Type) (ds : List Nat) : List (Op F) :=
  ds.flatMap (fun d=>[.retireRow d,.retireCol d])

theorem remove (h : Evict.Trace b S lost T j) :
    Counted b S T (detach F lost) (2*lost.length) 0 := by
  induction h with
  | stop => exact Counted.nil _ _
  | @next A B C D d n m k ds row col _ ih =>
    have h : Counted b A C [.retireRow d,.retireCol d] 2 0 := by
      refine ⟨⟨n+(m+0),?_⟩,Nat.le_refl _,Nat.le_refl _,rfl⟩
      simp only [FiveStoreBudget.run,row,col,Option.bind_some,Option.map_some]
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact h.plus ih

structure Agree (s z : Frontline F P) (name next : Nat→Nat) (top high : Nat) : Prop
    extends Indexed z next high where
  ge : top≤high
  keep : ∀ i,live s i→live z i→next i=name i
  new : ∀ i,¬live s i→live z i→top≤next i

theorem Agree.start (h : Indexed s name top) : Agree s s name name top top :=
  ⟨h,Nat.le_refl _,fun _ _ _=>rfl,fun _ a b=>False.elim (a b)⟩

open WordOrbit PortChart.Exit.RoundState.Rotor
theorem link {x y : Sheet F P} (h : Fits x name top) :
    Agree x.line y.line name (advance x y name top) top (top+(fresh x y).length) :=
  ⟨index (h.advanceTo y),Nat.le_add_right _ _,fun _ m _=>atOld _ _ _ m,fun _ n _=>atNew _ _ _ n⟩

def Keeps (s z : Frontline F P) (lost : List Nat) :=
  ∀ i d,live s i→live s d→owns s.desk s.mark i d→d∉lost→
    live z i ∧ live z d ∧ owns z.desk z.mark i d

theorem transfer (a : Agree s z name next top high) (g : Keeps s z lost) :
    ∀i d,Rules s name i d→d∉lost.map name→Rules z next i d := by
  rintro i d ⟨l,k,ml,mk,rfl,rfl,p⟩ q
  obtain ⟨m,n,r⟩:=g l k ml mk p (fun h=>q (List.mem_map_of_mem h))
  exact ⟨l,k,m,n,a.keep _ ml m,a.keep _ mk n,r⟩

def scatter (z : Frontline F P) (next : Nat→Nat) (v : Nat→F) (k : Nat) :=
  match z.desk.shelf.axes.find? (fun i=>next i=k) with
  | Option.none => 0
  | some i => v i

theorem atLive (a : Indexed z next high) (v : Nat→F) (m : live z i) :
    scatter z next v (next i)=v i := by
  unfold scatter
  cases e : z.desk.shelf.axes.find? (fun j=>next j=next i) with
  | none => exact False.elim (by
      have q:=List.find?_eq_none.mp e i m
      simp at q)
  | some j =>
    have g:=a.inj j i (List.mem_of_find?_eq_some e) m
      (by simpa using List.find?_some e)
    rw [g]

theorem off (a : Indexed z next high) (v : Nat→F) (m : high≤i) :
    scatter z next v i=0 := by
  unfold scatter
  cases e : z.desk.shelf.axes.find? (fun j=>next j=i) with
  | none => rfl
  | some j =>
    have p:=a.lt j (List.mem_of_find?_eq_some e)
    have q : next j=i := by simpa using List.find?_some e
    omega

theorem read (h : Model s name top S) (v : s.desk.shelf.Sparse)
    (a : Agree s z name next top high) (m : live z i) (n : live z j) :
    s.desk.shelf.M i j=eval S (next i) (next j) := by
  have nz (p : s.desk.shelf.M i j ≠ 0) : live s i ∧ live s j :=
    ⟨List.mem_append_left _ (v.2 _ _ p).1,List.mem_append_right _ (v.2 _ _ p).2⟩
  by_cases l : live s i
  · by_cases r : live s j
    · rw [a.keep _ l m,a.keep _ r n];exact h.eq i l j r
    rw [h.blank _ _ (.inr (a.new _ r n))]
    exact Classical.byContradiction fun p=>r (nz p).2
  rw [h.blank _ _ (.inl (a.new _ l m))]
  exact Classical.byContradiction fun p=>l (nz p).1

def installRank (z : Frontline F P) (next : Nat→Nat) (u₁ v₁ : Nat→F) :=
  Op.rank (scatter z next u₁) (scatter z next v₁)

theorem jump (h : Model s name top S) (v : s.desk.shelf.Sparse)
    (a : Agree s z name next top high) (g : Keeps s z lost)
    (change : ∀i,live z i→∀j,live z j→z.desk.shelf.M i j=s.desk.shelf.M i j+u₁ i*v₁ j)
    (b : Nat) :
    ∃ T,Counted b S T ([installRank z next u₁ v₁]++detach F (lost.map name)) (1+2*lost.length) 0 ∧
      Model z next high T := by
  let R := FiveStoreBudget.rotate b (FiveStore.augment S (scatter z next u₁) (scatter z next v₁))
  have t : tick b S (installRank z next u₁ v₁)=some (R.1,R.2) := rfl
  have first : Counted b S R.1 [installRank z next u₁ v₁] 1 0 :=
    ⟨⟨R.2,by rw [FiveStoreBudget.run,t,Option.bind_some,FiveStoreBudget.run,Option.map_some];rfl⟩,
      Nat.le_refl _,Nat.le_refl _,rfl⟩
  obtain ⟨T,k,r⟩ := Evict.trace b R.1 (lost.map name)
  obtain ⟨own,eq,_⟩:=r.effect (h.own.rank t) (transfer a g)
  have post:=first.plus (remove r)
  rw [List.length_map] at post
  refine ⟨T,post,a.toIndexed,?_,?_,own⟩
  · intro i mi j mj
    simp only [eq,(tick_spec t).1,installRank,dense,atLive a.toIndexed _ mi,atLive a.toIndexed _ mj,
      change _ mi _ mj,read h v a mi mj]
  intro i j old
  simp only [eq,(tick_spec t).1,installRank,dense]
  rcases old with l|r
  · rw [off a.toIndexed _ l,h.blank _ _ (.inl (Nat.le_trans a.ge l))];grind
  rw [off a.toIndexed _ r,h.blank _ _ (.inr (Nat.le_trans a.ge r))];grind

#print axioms link
#print axioms jump
end WordField
