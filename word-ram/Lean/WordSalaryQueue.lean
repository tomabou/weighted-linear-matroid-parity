import WordSalaryFuse
namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {P F : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {X Y : Lex P}
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}


namespace Salary
open PortController (span totalColumns)
open WordOrbit
open WordSize (now)
open WordOrbit.Address (axes)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
open ParityGuard (Role move)
variable {x y z : Sheet F P} {a : Ready sc u x} {D E G : PortLedger.Record} {bill : Bill}
    {T : TensorBlocks.Table}

variable {dir send : Nat→Nat} {w : Books P} {L : List Nat}
    {o : Nat} {h' : Mem b}
open WordOrbit.Raw (changed)



namespace Select
open Codegen (Billable Plan Header)
open Cash (Given Dir)
open Flat (atAxis axis_mem)
variable {p q j d : Nat} {e : Expr} {f : Nat→Plan} {pred : Nat→Bool}

def box : Expr := .load .gram (lit 9) .zero (lit 4)
def zero : Cmd := .store .gram (lit 9) .zero (lit 4) .zero
def atJob (k : Nat) (a : Expr) := Cmd.store .gram (lit 9) box (lit k) a
def tick (flag : Expr) := Cmd.store .gram (lit 9) .zero (lit 4) (.add box flag)

structure Inputs where
  src : Expr
  l : Expr
  r : Expr
  who : Expr
  flag : Expr

def Inputs.push (q : Inputs) := Cmd.both (atJob 0 q.src)
  (.both (atJob 1 q.l) (.both (atJob 2 q.r) (.both (atJob 3 q.who) (tick q.flag))))
def Inputs.collect (q : Inputs) := Cmd.both zero (.loop .old (.reg .terms) q.push)

structure Stable (old h : Mem b) : Prop where
  safe : ∀p,Small b p → p≠9 → ∀i j,WordRAM.get h .gram p i j=WordRAM.get old .gram p i j
  dig : h .digit=old .digit

theorem Stable.id : Stable old old := ⟨fun _ _ _ _ _=>rfl,rfl⟩
theorem Stable.trans (a : Stable old h) (c : Stable h h') : Stable old h' :=
  ⟨fun _ sp ne i j=>(c.safe _ sp ne i j).trans (a.safe _ sp ne i j),c.dig.trans a.dig⟩
theorem Stable.write (a : Stable old h) (i j : Nat) (v : Int) : Stable old (put h .gram 9 i j v) := by
  constructor
  · intro p sp ne x y
    rw [←a.safe _ sp ne]
    simp [WordRAM.get,put,idx_eq sp,ne]
  · rw [←a.dig];funext x y z;simp [put]

structure Booked (h : Mem b) (q : Nat) : Prop where
  pos : get h .gram 9 0 4=q
  tiny : Small b q

theorem Booked.read (a : Const ρ) (v : Booked h q) : Eval h ρ box q 30 := by
  rw [←v.pos]
  exact .load (a.literal _ (by decide)) zero_read (a.literal _ (by decide))

structure Produces (h : Mem b) (ρ : Env b) (a : Expr) (v : Int) : Prop where
  val : ∀g,Stable h g→Billable g ρ a v 256
  fit : Fits b v

structure Emitted (h g : Mem b) (q k : Nat) (v : Int) : Prop extends Stable h g where
  read : get g .gram 9 q k=v
  prior : ∀ i<q,∀j≤3,get g .gram 9 i j=get h .gram 9 i j
  other : ∀j≤3,j≠k → get g .gram 9 q j=get h .gram 9 q j
  count : Booked g q

theorem emit (a : Const ρ) (p : Booked h q) (l : k≤3)
    (t : Stable old h) (w : Produces old ρ e v) :
    ∃g z, Exec h ρ (atJob k e) g z ∧ z≤313 ∧ Emitted h g q k v := by
  obtain ⟨n,read,le⟩:=w.val _ t
  have nine : Small b 9:=a.space.down (by decide)
  refine ⟨_,_,.store (a.literal _ (by decide)) (p.read a) (a.literal _ (by omega)) read,
    by omega,⟨Stable.id.write _ _ _,written nine p.tiny (nine.down (by omega)) w.fit,?_,?_,?_,p.tiny⟩⟩
  · intro i mi j mj
    rw [read_put _ _ _ nine (p.tiny.down (by omega)) (nine.down (by omega)) _ _ _ w.fit,ite_eq_right (by omega)]
  · intro j mj ne
    rw [read_put _ _ _ nine p.tiny (nine.down (by omega)) _ _ _ w.fit,ite_eq_right (by omega)]
  rw [read_put _ _ _ nine small_zero (nine.down (by decide)) _ _ _ w.fit,ite_eq_right (by omega),p.pos]

variable {xs : Inputs}
structure Proof (old : Mem b) (ρ : Env b) (xs : Inputs) (z : Plan) (i : Nat) (yes : Bool) : Prop where
  ref : Produces old ρ xs.src z.src
  lhs : Produces old ρ xs.l z.left
  rhs : Produces old ρ xs.r z.right
  who : Produces old ρ xs.who i
  flag : Produces old ρ xs.flag yes.toNat
  lim : -1≤z.left ∧ z.left≤2
  bnd : -1≤z.right ∧ z.right≤1

theorem next (a : Const ρ) (t : Stable old h) (q : Given h L f)
    (p : Booked h L.length) (more : Small b (L.length+1))
    (val : Proof old ρ xs (f i) i (pred i)) :
    ∃g z, Exec h ρ xs.push g z ∧ z≤1580 ∧ Stable old g ∧
      Given g (L++[i].filter pred) f ∧ Booked g (L++[i].filter pred).length := by
  obtain ⟨g₀,_,w₀,l₀,o₀⟩:=emit a p (show 0≤3 by decide) t val.ref
  have h₀:=t.trans o₀.toStable
  obtain ⟨g₁,_,w₁,l₁,o₁⟩:=emit a o₀.count (show 1≤3 by decide) h₀ val.lhs
  have h₁:=h₀.trans o₁.toStable
  obtain ⟨g₂,_,w₂,l₂,o₂⟩:=emit a o₁.count (show 2≤3 by decide) h₁ val.rhs
  have h₂:=h₁.trans o₂.toStable
  obtain ⟨g₃,_,w₃,l₃,o₃⟩:=emit a o₂.count (show 3≤3 by decide) h₂ val.who
  have h₃:=h₂.trans o₃.toStable
  obtain ⟨k,op,lim⟩:=val.flag.val _ h₃
  have num : (L++[i].filter pred).length=L.length+(pred i).toNat := by
    cases e : pred i <;>simp [e]
  have cap : Small b (L++[i].filter pred).length :=more.down (by rw [num];cases pred i <;>simp)
  have fit:=nat_fits cap
  have doIt : Eval g₃ ρ (.add box xs.flag) ((L++[i].filter pred).length:Nat) (30+k+1) := by
    rw [num,Int.natCast_add] at fit ⊢
    exact .add (o₃.count.read a) op fit
  have nine : Small b 9:=a.space.down (by decide)
  let g:=put g₃ .gram 9 0 4 ((L++[i].filter pred).length:Nat)
  have last : Exec g₃ ρ (tick xs.flag) g (19+1+9+(30+k+1)+1):=
    .store (a.literal _ (by decide)) zero_read (a.literal _ (by decide)) doIt
  have unchanged (t : Nat) (mt : t≤L.length) (j : Nat) (mj : j≤3) :
      get g .gram 9 t j=get g₃ .gram 9 t j := by
    unfold g
    rw [read_put _ _ _ nine (p.tiny.down mt) (nine.down (by omega)) _ _ _ fit,ite_eq_right (by omega)]
  refine ⟨g,_,.both w₀ (.both w₁ (.both w₂ (.both w₃ last))),by omega,
    h₃.write _ _ _,?_,written nine small_zero (nine.down (by decide)) fit,cap⟩
  have prior (t : Nat) (ht : t<L.length) (j : Nat) (mj : j≤3) :
      get g .gram 9 t j=get h .gram 9 t j := by
    rw [unchanged _ (by omega) _ mj,o₃.prior _ ht _ mj,o₂.prior _ ht _ mj,
      o₁.prior _ ht _ mj,o₀.prior _ ht _ mj]
  have step (t : Nat) (ht : t<(L++[i].filter pred).length) :
      get g .gram 9 t 3=atAxis (L++[i].filter pred) t ∧
      (f (atAxis (L++[i].filter pred) t)).From g t := by
    by_cases old : t<L.length
    · have eq : atAxis (L++[i].filter pred) t=atAxis L t := by
        unfold atAxis;rw [List.getElem?_append_left old]
      rw [eq]
      have b₀:=q.data _ old
      exact ⟨(prior _ old _ (by decide)).trans (q.names _ old),
        ⟨(prior _ old _ (by decide)).trans b₀.ref,
         (prior _ old _ (by decide)).trans b₀.lhs,
         (prior _ old _ (by decide)).trans b₀.rhs,b₀.lo,b₀.hi⟩⟩
    have yes : pred i=true := by cases eq : pred i <;> simp [eq] at * <;>omega
    have et : t=L.length := by rw [num,yes] at ht;simp only [Bool.toNat_true] at ht;omega
    have eq : atAxis (L++[i].filter pred) t=i := by
      simp [atAxis,et,yes]
    rw [eq,et]
    refine ⟨(unchanged _ (by omega) _ (by decide)).trans o₃.read,
      ?_,?_,?_,val.lim,val.bnd⟩
    all_goals
      rw [unchanged _ (by omega) _ (by decide)]
      repeat first
        | rw [o₃.other _ (by decide) (by decide)]
        | rw [o₂.other _ (by decide) (by decide)]
        | rw [o₁.other _ (by decide) (by decide)]
      first | exact o₂.read | exact o₁.read | exact o₀.read
  exact ⟨fun _ m=>(step _ m).1,fun _ m=>(step _ m).2⟩
#print axioms next

def Spec (old : Mem b) (ρ : Env b) (L : List Nat) (xs : Inputs)
    (f : Nat→Plan) (pred : Nat→Bool) :=
  ∀t<L.length,Proof old (bind ρ .old t) xs (f (atAxis L t)) (atAxis L t) (pred (atAxis L t))

theorem compile (a : Const ρ) (count : atReg ρ .terms L.length)
    (spec : Spec old ρ L xs f pred) :
    ∃g z, Exec old ρ xs.collect g z ∧ z≤35+1583*L.length ∧ Stable old g ∧
      Given g (L.filter pred) f ∧ Booked g (L.filter pred).length := by
  let h:=put old .gram 9 0 4 0
  have nine:=a.space.down (show 9≤66 by decide)
  have init : Exec old ρ zero h 31:=
    .store (a.literal _ (by decide)) zero_read (a.literal _ (by decide)) zero_read
  have go (t : Nat) (mt : t≤L.length) :
      ∃g z,Steps h ρ .old xs.push t g z ∧ z≤1+1583*t ∧ Stable old g ∧
        Given g ((L.take t).filter pred) f ∧ Booked g ((L.take t).filter pred).length := by
    induction t with
    | zero =>
      simp only [List.take_zero,List.filter_nil,List.length_nil]
      exact ⟨h,_,.start,by omega,Stable.id.write _ _ _,⟨fun _ m=>(by cases m),fun _ m=>(by cases m)⟩,
        written nine small_zero (nine.down (by decide)) fits_zero,small_zero⟩
    | succ t ih =>
      obtain ⟨g,z,base,len,s,v,p⟩:=ih (by omega)
      have le :=List.length_filter_le pred (L.take t)
      rw [List.length_take] at le
      have fit:=count.small.down (show ((L.take t).filter pred).length+1≤L.length by omega)
      have sc : Const (bind ρ .old t):=⟨a.one,a.neg,a.space⟩
      obtain ⟨g',z',e,l,s',q,w⟩:=next sc s v p fit (spec t mt)
      have move : L.take (t+1)=L.take t++[atAxis L t] := by
        rw [List.take_add_one,List.getElem?_eq_getElem (show t<L.length from mt),Cash.axis_eq mt];rfl
      rw [move,List.filter_append]
      exact ⟨_,_,.step base (count.small.down (by omega)) e,by omega,s',q,w⟩
  obtain ⟨g,z,cost,bill,ok⟩:=go L.length (Nat.le_refl _)
  rw [List.take_length] at ok
  exact ⟨_,_,.both init (.loop (var_read count) cost),by omega,ok⟩

#print axioms compile

end Select
end Salary
end WordRAM.Native.Low32

