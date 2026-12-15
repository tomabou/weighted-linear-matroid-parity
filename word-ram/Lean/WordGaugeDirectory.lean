import WordGaugeHeader
namespace WordRAM.Native.Pane
open Ordinary Probe ParityCode Lean.Grind ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordRelative.Source WordOrbit.Packed WordOrbit.Address
open RollCode (Tape)
open PortBill (physical)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7200
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y : Sheet F P} {T : TensorBlocks.Table}
  {b D N n t i j z k p : Nat} {s : Frontline F P} {name : Nat→Nat} {X Y : Tape F}
  {S : FiveStore.Store F}

variable {xs : List Nat} {f : Nat→Nat}
def present (D N : Nat) (s : Frontline F P) (name f : Nat→Nat) (i : Nat) :=
  let a := address D N (name i)
  f a=s.desk.s.g.block i ∧ f (a+1)=(if i∈s.desk.shelf.rows then 0 else 1) ∧
    f (a+2)=name i ∧ f (key D N i)=a

theorem mem (fit : fits name N xs) (len : j+xs.length≤N)
    (inj : ∀l∈xs,name l=name i→l=i) (m : i∈xs) :
    present D N s name (line s name f D N j xs) i := by
  induction xs generalizing j with
  | nil => contradiction
  | cons r xs ih =>
    have a:=fit r (List.mem_cons_self ..)
    have b:=fit i m
    have e:=inj r (List.mem_cons_self ..)
    rw [List.length_cons] at len
    by_cases eq : r=i
    · subst r
      simp only [line,List.map_cons,write,touch,records,address,key,order,present] at *
      grind
    have tail := ih (fun _ m=>fit _ (List.mem_cons_of_mem _ m)) (j:=j+1) (by omega)
      (fun _ m=>inj _ (List.mem_cons_of_mem _ m)) ((List.mem_cons.mp m).resolve_left (Ne.symm eq))
    simp only [line,List.map_cons,write,touch,records,address,key,order,present] at *
    have ne : name i ≠ name r := fun h=>eq (e h.symm)
    refine ⟨?_,?_,?_,?_⟩ <;> grind (splits := 18)

theorem base (le : k≤N) (skip : z<D+11*N ∨ D+14*N≤z) : wipe D N f k z=f z := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [wipe,ite_eq_right (by unfold address;omega)]
    exact ih (by omega)

def draw (D N : Nat) (s : Frontline F P) (name : Nat→Nat) (X : Tape F) :=
  {X with ix:=line s name (wipe D N X.ix N) D N 0 s.desk.shelf.axes}

theorem direct (model : WordField.Indexed s name t) (fit : t≤N)
    (bound : ∀i∈s.desk.shelf.axes,i<N) (len : s.desk.shelf.axes.length≤N)
    (lo : 42≤D+11*N) (hi : D+16*N≤n) (cap : Small b n) :
    Directory b n D N (draw D N s name X) s name ∧
    ∀z,z<D+11*N ∨ D+16*N≤z → (draw D N s name X).ix z=X.ix z := by
  have ft : fits name N s.desk.shelf.axes := fun i m=>
    ⟨bound i m,Nat.lt_of_lt_of_le (model.lt i m) fit⟩
  have lng : 0+s.desk.shelf.axes.length≤N := by omega
  have here (i : Nat) (m : i∈s.desk.shelf.axes) :
      present D N s name (draw D N s name X).ix i :=
    mem ft lng (fun l ml=>model.inj _ _ ml m) m
  refine ⟨⟨lo,hi,cap,?_,?_,?_,?_⟩,?_⟩
  · intro i m
    obtain ⟨block,row,label,_⟩:=here i m
    have b:=ft i m
    have a : address D N (name i)+2≤n := by unfold address;omega
    refine ⟨by unfold address;omega,a,cap.down a,block,?_,label,by omega⟩
    rw [row];split <;> grind
  · intro z lt ne
    change line s name (wipe D N X.ix N) D N 0 s.desk.shelf.axes (address D N z+2)=_
    rw [miss ft lng lt (fun i m e=>ne ⟨i,m,e⟩),wiped _ lt]
  · exact fun i m=>(here i m).2.2.2
  · intro j i m
    simpa only [draw,Nat.zero_add] using tab (s:=s) (D:=D) (f:=wipe D N X.ix N) ft lng m
  intro z skip
  exact (keep (s:=s) (f:=wipe D N X.ix N) ft lng skip).trans (base (Nat.le_refl _) (by omega))

#print axioms direct
end WordRAM.Native.Pane
