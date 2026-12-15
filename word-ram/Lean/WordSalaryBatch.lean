import WordSalary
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

/-- A two-operation update, with links to resident rows. No transcribed prices. -/
structure Form where
  ini : Nat
  src : Nat
  sig : Int
  add : Nat
  op : Int

def Form.At (a : Form) (h : Mem b) (j : Nat) :=
  Op h j a.ini a.src a.sig ∧ Op h (j+1) j a.add a.op

def Form.Gives (f : Form) (sc : Scalars P) (h : Mem b) (n r : Nat) (X : Lex P) :=
  ∃U V W : Lex P, f.ini<r ∧ f.src<r ∧ f.add<r ∧
    Has sc h n f.ini U ∧ Has sc h n f.src V ∧ Has sc h n f.add W ∧
    (f.sig=1 ∨ f.sig= -1) ∧ (f.op=1 ∨ f.op= -1) ∧ price (price U V f.sig) W f.op=X

def pick (L : List Nat) (r i : Nat) := r+2*L.idxOf i+1

def Paid (sc : Scalars P) (h : Mem b) (n r : Nat)
    (L : List Nat) (X : Nat→Lex P) (dir : Nat→Nat) : Prop :=
  ∀i∈L,dir i<r ∧ Has sc h n (dir i) (X i)

def Account (sc : Scalars P) (h : Mem b) (n r : Nat) (x : Sheet F P) (dir : Nat→Nat) : Prop :=
  Paid sc h n r (axes x) (saved x) dir ∧ 0<r ∧ Has sc h n 0 0

def Script (h : Mem b) (r : Nat) (L : List Nat) (a : Nat→Form) : Prop :=
  ∀ j<L.length,(a (Flat.atAxis L j)).At h (r+2*j)

variable {A : Nat→Form} {X₀ : Nat→Lex P}
theorem process (ok : Registers ρ n r (2*L.length)) (script : Script old r L A)
    (sat : ∀i∈L,(A i).Gives sc old n r (X₀ i))
    (t : Nat) (lim : t≤L.length) :
    ∃ h, Fast old h ρ n r (2*t) ∧
      ∀j<t, Has sc h n (r+2*j+1) (X₀ (Flat.atAxis L j)) := by
  induction t with
  | zero => exact ⟨old,Fast.start _ _ _ _,by simp⟩
  | succ t ih =>
    obtain ⟨h,fast,prev⟩:=ih (by omega)
    obtain ⟨U,V,W,hu,hv,hw,u,v,w,_,_,eq⟩:=sat _ (Flat.axis_mem lim)
    obtain ⟨op,op'⟩:=script t lim
    obtain ⟨h₁,a,b,p⟩ := Fast.next ok fast (by omega) op (by omega) (by omega)
      (u.kept fast.toFrame hu) (v.kept fast.toFrame hv)
    rw [Nat.add_assoc] at op'
    obtain ⟨h₂,c,d,q⟩ := Fast.next ok a (by omega) op' (by omega) (by omega)
      p (w.kept a.toFrame hw)
    rw [show 2*(t+1)=2*t+1+1 by omega]
    refine ⟨h₂,c,fun j hj=>?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with past|rfl
    · exact ((prev _ past).kept b (by omega)).kept d (by omega)
    rw [←eq,Nat.add_assoc]
    exact q

def allowance (n m : Nat) := 4+(12+14220*(n+1))*(2*m)

theorem dispatch (ok : Registers ρ n r (2*L.length)) (script : Script old r L A)
    (sat : ∀i∈L,(A i).Gives sc old n r (X₀ i)) :
    ∃ h q, Exec old ρ batch h q ∧ Frame old h n r ∧
      Paid sc h n (r+2*L.length) L X₀ (pick L r) ∧ q≤allowance n L.length := by
  obtain ⟨h,fast,v⟩:=process ok script sat L.length (Nat.le_refl _)
  obtain ⟨q,exec,bnd⟩:=fast.finish ok
  refine ⟨h,q,exec,fast.toFrame,?_,bnd⟩
  intro i mi
  have lt:=List.idxOf_lt_length_iff.mpr mi
  have g:=v _ lt
  rw [Flat.atAxis,List.getElem?_eq_getElem lt,Option.getD_some,List.getElem_idxOf lt] at g
  exact ⟨by unfold pick;omega,g⟩

def dirO (o : Nat) (k : Role) : Nat := if k=.idle then 0 else o
def enter (k : Role) : Int := if k=.minus then -1 else 1
def leave (k : Role) : Int := if k=.plus then -1 else 1

def rotate (d o : Nat) (src dst : Role) : Form :=
  ⟨d,dirO o src,enter src,dirO o dst,leave dst⟩
def fresh (d o : Nat) (dst : Role) : Form :=
  if dst=.minus then ⟨0,d,-1,0,1⟩ else ⟨d,o,1,0,1⟩

theorem rotate_gives (hr : 0<r) (zero : Has sc h n 0 0)
    (coin : o<r ∧ Has sc h n o Y) (slot : i<r ∧ Has sc h n i X)
    (s t : Role) :
    (rotate i o s t).Gives sc h n r (ParityGuard.move t (ParityGuard.move s X (-Y)) Y) := by
  let pay (a : Role) := if a=.idle then (0:Lex P) else Y
  have stored (a : Role) : dirO o a<r ∧ Has sc h n (dirO o a) (pay a) := by
    unfold dirO pay;split
    · exact ⟨hr,zero⟩
    exact coin
  refine ⟨X,pay s,pay t,slot.1,(stored s).1,(stored t).1,slot.2,(stored s).2,(stored t).2,
    by simp [rotate,enter];grind only, by simp [rotate,leave];grind only,?_⟩
  cases s <;> cases t <;> simp [rotate,pay,price,enter,leave,ParityGuard.move] <;> grind only

theorem fresh_gives (hr : 0<r) (zero : Has sc h n 0 0)
    (coin : o<r ∧ Has sc h n o Y) (slot : i<r ∧ Has sc h n i X)
    (t : Role) :
    (fresh i o t).Gives sc h n r (if t=.minus then -X else X+Y) := by
  unfold fresh;split
  · exact ⟨0,X,0,hr,slot.1,hr,zero,slot.2,zero,.inr rfl,.inl rfl,by simp [price];grind only⟩
  exact ⟨X,Y,0,slot.1,coin.1,hr,slot.2,coin.2,zero,.inl rfl,.inl rfl,by simp [price];grind only⟩

def launch (x : Sheet F P) (dir : Nat→Nat) (o i : Nat) :=
  rotate (dir i) o .idle (WordOrbit.raw x.line i)
def withdraw (x : Sheet F P) (dir : Nat→Nat) (o i : Nat) :=
  rotate (dir i) o (WordOrbit.raw x.line i) .idle
def applyAt (x y : Sheet F P) (dir send : Nat→Nat) (o i : Nat) :=
  if i∈axes x then rotate (dir i) o (WordOrbit.raw x.line i) (WordOrbit.raw y.line i)
  else fresh (send (parent y.line i)) o (WordOrbit.raw y.line i)
def after (x y : Sheet F P) (dir : Nat→Nat) (r i : Nat) :=
  if i∈changed x y then pick (changed x y) r i else dir i

theorem start (ok : Registers ρ n r (2*(axes x).length))
    (script : Script old r (axes x) (launch x dir o))
    (pre : InputAt sc n x old dir r 0)
    (coin : o<r ∧ Has sc old n o (now x)) :
    ∃ h q, Exec old ρ batch h q ∧ Frame old h n r ∧
      Account sc h n (r+2*(axes x).length) x (pick (axes x) r) ∧
      q≤allowance n (axes x).length := by
  have sat (i : Nat) (mi : i∈axes x) : (launch x dir o i).Gives sc old n r (saved x i) :=
    rotate_gives pre.zero.1 pre.zero.2 coin (pre.base _ mi) .idle _
  obtain ⟨h,q,e,f,d,l⟩ := dispatch ok script sat
  exact ⟨h,q,e,f,⟨d,by have := pre.zero.1;omega,pre.zero.2.kept f pre.zero.1⟩,l⟩

theorem close (ok : Registers ρ n r (2*(axes x).length))
    (script : Script old r (axes x) (withdraw x dir o))
    (pre : Account sc old n r x dir)
    (coin : o<r ∧ Has sc old n o (now x)) :
    ∃ h q, Exec old ρ batch h q ∧ Frame old h n r ∧
      InputAt sc n x h (pick (axes x) r) (r+2*(axes x).length) 0 ∧
      q≤allowance n (axes x).length := by
  have sat (i : Nat) (mi : i∈axes x) : (withdraw x dir o i).Gives sc old n r (x.book.p i) := by
    rw [←decode]
    exact rotate_gives pre.2.1 pre.2.2 coin (pre.1 _ mi) _ .idle
  obtain ⟨h,q,e,f,d,l⟩ := dispatch ok script sat
  exact ⟨h,q,e,f,⟨d,by have := pre.2.1;omega,pre.2.2.kept f pre.2.1⟩,l⟩

theorem update (p : Debit a D y E bill) (ok : Registers ρ n r (2*(changed x y).length))
    (script : Script old r (changed x y) (applyAt x y dir send o))
    (pre : Account sc old n r x dir)
    (coin : o<r ∧ Has sc old n o (now y))
    (agent : ∀i∈axes y,i∉axes x → send (parent y.line i)<r ∧
      Has sc old n (send (parent y.line i)) (Raw.offset x (parent y.line i))) :
    ∃ h q, Exec old ρ batch h q ∧ Frame old h n r ∧
      Account sc h n (r+2*(changed x y).length) y (after x y dir r) ∧
      q≤allowance n (changed x y).length := by
  have sat (i : Nat) (mi : i∈changed x y) : (applyAt x y dir send o i).Gives sc old n r (saved y i) := by
    have m := (List.mem_filter.mp mi).1
    rw [(formula p m).1,amount,applyAt]
    split
    next on => exact rotate_gives pre.2.1 pre.2.2 coin (pre.1 _ on) _ _
    next off => exact fresh_gives pre.2.1 pre.2.2 coin (agent i m off) _
  obtain ⟨h,q,e,f,d,l⟩ := dispatch ok script sat
  refine ⟨h,q,e,f,⟨?_,by have := pre.2.1;omega,pre.2.2.kept f pre.2.1⟩,l⟩
  intro i mi
  unfold after; split
  next on => exact d _ on
  next off =>
    obtain ⟨yes,eq⟩:=preserved p mi off
    obtain ⟨lt,has⟩:=pre.1 _ yes
    rw [eq]; exact ⟨by omega,has.kept f lt⟩

#print axioms update
#print axioms start
#print axioms close
end Salary
end WordRAM.Native.Low32

