import WordGaugeBootAxis
/-! Forward physical stream. The writer increments the physical allocation
cursor once per live endpoint. Its high image is independent of low scratch. -/
namespace WordRAM.Native.Pane.Boot
open Ordinary Probe ParityCode Lean.Grind ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span nonbasis)
open WordRelative.Source WordOrbit.Packed WordOrbit.Address
open RollCode (Tape)
open PortBill (physical)
open PortPivot PortEvent SinglePortStart
open ParityPriceDigits (count)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7400
variable {F P : Type} [Field F] [DecidableEq F]
  {u : Input F P} {x y : Sheet F P} {T : TensorBlocks.Table}
  {b D N n t i j z k p m l h c a q r : Nat} {d : Bid} {X Y Z : Tape F}
  {S : FiveStore.Store F}

open StencilCode
open RollCode (setI)
abbrev Entries := List (Nat×Nat)
def seq (xs : List Nat) (side : Nat) := xs.map (fun i=>(i,side))
def putAt (D N j i v : Nat) (f : Nat→Nat) (q : Nat) :=
  if q=address D N i then i/2 else if q=address D N i+1 then v
  else if q=Pane.order D N j then address D N i else f q

def fill (D N : Nat) (f : Nat→Nat) : Nat → Entries → Nat→Nat
  | _,[]=>f
  | j,(i,v)::xs=>fill D N (putAt D N j i v f) (j+1) xs

theorem extend (f : Nat→Nat) (xs ys : Entries) (j : Nat) : fill D N f j (xs++ys)=
    fill D N (fill D N f j xs) (j+xs.length) ys := by
  induction xs generalizing j f with
  | nil=>rfl
  | cons p xs ih=>
    cases p;rw [List.cons_append,List.length_cons,fill,fill,ih,show j+1+xs.length=j+(xs.length+1) by omega]

theorem eqShift {f g : Nat→Nat} (eq : f p=g p) (j : Nat) (xs : Entries) :
    fill D N f j xs p=fill D N g j xs p := by
  induction xs generalizing f g j with
  | nil=>exact eq
  | cons z xs ih=>
    cases z;rw [fill,fill];apply ih;simp only [putAt,eq]

structure ReadyAt (D N j : Nat) (X : Tape F) : Prop where
  low : 42≤D+11*N
  slot : ∀i,i<N→X.ix (Pane.key D N i)=address D N i
  name : X.ix 11=j
  next : X.ix 13=Pane.order D N j

structure Wrote (D N j : Nat) (xs : Entries) (X Y : Tape F) : Prop where
  stop : ReadyAt D N (j+xs.length) Y
  mem : Y.mem=X.mem
  fixed : ∀q,q≤9 ∨ 17≤q ∧ q≤22 → Y.ix q=X.ix q
  out : ∀q,27≤q → Y.ix q=fill D N X.ix j xs q

variable {xs ys : Entries}

theorem ReadyAt.id (x : ReadyAt D N j X) : Wrote D N j [] X X :=
  ⟨x,rfl,fun _ _=>rfl,fun _ _=>rfl⟩

theorem Wrote.next (x : Wrote D N j xs X Y) (y : Wrote D N (j+xs.length) ys Y Z) :
    Wrote D N j (xs++ys) X Z := by
  refine ⟨?_,y.mem.trans x.mem,fun q h=>(y.fixed q h).trans (x.fixed q h),?_⟩
  · rw [List.length_append,←Nat.add_assoc];exact y.stop
  intro q h
  rw [y.out _ h,extend];exact eqShift (x.out _ h) _ _

theorem Wrote.pad (x : Wrote D N j xs X Y) (y : Wrote D N (j+xs.length) [] Y Z) :
    Wrote D N j xs X Z := by simpa using x.next y

structure Aim (D N i v : Nat) (X : Tape F) : Prop where
  key : X.ix 12=Pane.key D N i
  block : X.ix 14=i/2
  side : X.ix 15=v


theorem stay (x : ReadyAt D N j X) (mem : Y.mem=X.mem)
    (fixed : ∀q,q≤11 ∨ q=13 ∨ 17≤q ∧ q≤22 ∨ 27≤q → Y.ix q=X.ix q) :
    Wrote D N j [] X Y := by
  refine ⟨⟨x.low,?_,(fixed 11 (by decide)).trans x.name,(fixed 13 (by decide)).trans x.next⟩,
    mem,fun q f=>fixed q (by omega),fun q f=>fixed q (by omega)⟩
  have :=x.low
  intro i lt;rw [fixed _ (by unfold Pane.key;omega),x.slot i lt]

def push : List Atom :=
  [.get 10 12,.save 13 10,.save 10 14,.inc 10,.save 10 15,.inc 11,.inc 13]
def quiet (q : Nat) := q≤9 ∨ q=12 ∨ q=14 ∨ q=15 ∨ 16≤q ∧ q≤26

theorem pushRun {v : Nat} (x : ReadyAt D N j X) (a : Aim D N i v X) (lt : i<N) :
    let y:=StencilCode.after X push
    Wrote D N j [(i,v)] X y ∧ ∀q,quiet q → y.ix q=X.ix q := by
  have low:=x.low
  have t:=x.slot i lt
  have p:=x.next
  have h:=a.key
  let z:=StencilCode.after X [.get 10 12,.save 13 10]
  have hz : ∀q,q≤26→q≠10→z.ix q=X.ix q := by
    intro q l ne
    simp [z,StencilCode.after,act,setI,ParityMachine.put,ne,show q≠X.ix 13 by unfold Pane.order at p;omega]
  have ten : z.ix 10=address D N i := by
    simp [z,StencilCode.after,act,setI,ParityMachine.put,show 10≠X.ix 13 by unfold Pane.order at p;omega,h,t]
  let finish : List Atom := [.save 10 14,.inc 10,.save 10 15,.inc 11,.inc 13]
  let y:=StencilCode.after z finish
  have u : 42≤z.ix 10:=by rw [ten];unfold address;omega
  have lo₀ (q : Nat) (l : q≤26) : q≠z.ix 10 ∧ q≠z.ix 10+1 := by omega
  have lo₁ := lo₀ 10 (by decide)
  have lo₂ := lo₀ 11 (by decide)
  have lo₃ := lo₀ 13 (by decide)
  have lo₄ := lo₀ 15 (by decide)
  have hr (q : Nat) (a : quiet q) : y.ix q=X.ix q := by
    have l : q≤26:=by unfold quiet at a;omega
    have w:=lo₀ q l
    have d : q≠10∧q≠11∧q≠13:=by unfold quiet at a;omega
    simp [y,finish,StencilCode.after,act,setI,ParityMachine.put,lo₁.1,
      d.1,d.2.1,d.2.2,w.1,w.2]
    exact hz q l d.1
  have out (q : Nat) (l : 27≤q) : y.ix q=fill D N X.ix j [(i,v)] q := by
    have zq : z.ix q=if q=Pane.order D N j then address D N i else X.ix q := by
      simp [z,StencilCode.after,act,setI,ParityMachine.put,h,t,p,show q≠10 by omega]
    simp [y,finish,StencilCode.after,act,setI,ParityMachine.put,lo₁.1,lo₄.1,
      show q≠10 by omega,show q≠11 by omega,show q≠13 by omega]
    rw [zq,ten,hz 14 (by decide) (by decide),hz 15 (by decide) (by decide),a.block,a.side]
    simp only [fill,putAt];grind
  refine ⟨⟨⟨low,?_,?_,?_⟩,rfl,fun q f=>hr q (by unfold quiet;omega),out⟩,hr⟩
  · intro k lk
    change y.ix _=_
    rw [out _ (by unfold Pane.key;omega)]
    simp only [fill,putAt,x.slot k lk];unfold Pane.key Pane.order address;grind
  · change y.ix 11=_
    simp [y,finish,StencilCode.after,act,setI,ParityMachine.put,lo₁.1,lo₂.1,lo₂.2]
    rw [hz _ (by decide) (by decide),x.name]
  · change y.ix 13=_
    simp [y,finish,StencilCode.after,act,setI,ParityMachine.put,lo₁.1,lo₃.1,lo₃.2]
    rw [hz _ (by decide) (by decide),p];unfold Pane.order;omega

#print axioms pushRun
end WordRAM.Native.Pane.Boot
