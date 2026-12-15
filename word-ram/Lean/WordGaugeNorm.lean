import WordGaugeTransfer
/-! Canonical low words from a signed fourfold shadow. Equality only.
The top guard digit resolves the ambiguous +16 versus −16 residue.
No bound on a whole scalar or a hidden infinite precision operation
occurs in the local extraction formula. -/
namespace PortChart.Exit.Reopen.Gauge.Word
open Lean.Grind ParityCode ParityPrice ParityBud ParityBR ParityRoute ForestChain
  ParityShieldPort ParityConnectGate ParityPeelPass ParityLayout
  ForestLine.Executable PortChart.Street Heritage
open Spine (depths)
open PortController (grand)
open ForestLine (coeff)
open ParityPriceRead (Enc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {s : Frontline F P} {w : Books P} {h : Harvest F P}
  {k i j l x y m n r : Nat} {b d : Bool} {g : Tray F}
  {routes : Nat→List Nat} {B : List Nat} {c : Wheel} {sc : Scalars P} {z : Disc}


def Low (n : Nat) (v : Nat→Int) (z : Int) :=
  ∃ t : Nat→Int,t 0=z ∧ ∀ i≤n,t i=v i+32*t (i+1)

def Shadow (sc : Scalars P) (n : Nat) (p : Lex P) (v : Nat→Int) :=
  ∃ z,Enc sc (p+p) z ∧ Low n v z

variable {f g : Nat→Int} {p q : Lex P} {z₁ z₂ : Int} {a : Nat}

theorem Low.add (l : Low n f z₁) (r : Low n g z₂) :
    Low n (fun i=>f i+g i) (z₁+z₂) := by
  obtain ⟨s,a,t⟩ := l
  obtain ⟨u,b,h⟩ := r
  refine ⟨fun i=>s i+u i,by dsimp;rw [a,b],?_⟩
  intro i m
  dsimp only;rw [t _ m,h _ m];omega

theorem Low.neg (l : Low n f z₁) :
    Low n (fun i=> -f i) (-z₁) := by
  obtain ⟨s,a,t⟩ := l
  refine ⟨fun i=> -s i,congrArg Neg.neg a,?_⟩
  intro i m
  dsimp only;rw [t _ m];omega

theorem Shadow.minus (a : Shadow sc n p f) (b : Shadow sc n q g) :
    Shadow sc n (p-q) (fun i=>f i-g i) := by
  obtain ⟨z,c,l⟩ := a
  obtain ⟨w,d,r⟩ := b
  refine ⟨z+ -w,?_,?_⟩
  · rw [show p-q+(p-q)=p+p+ -(q+q) by grind only]
    exact ParityPriceRead.add sc c (ParityPriceRead.neg sc d)
  simpa only [←Int.sub_eq_add_neg] using l.add r.neg

def pad (n : Nat) (f : Nat→Int) (i : Nat) := if i<n then f i else 0

theorem lowCode (n : Nat) (f : Nat→Int) :
    Low n (pad n f) (code f (List.range n)) := by
  refine ⟨fun i=>code f (List.range' i (n-i)),?_,?_⟩
  · simp only [Nat.sub_zero, List.range_eq_range']
  intro i m
  dsimp only [pad]
  by_cases eq : i=n
  · subst i
    rw [ite_eq_right (Nat.lt_irrefl n),Nat.sub_self,show n-(n+1)=0 by omega]
    simp [List.range',ParityRoute.code]
  have h : i<n := by omega
  rw [ite_eq_left h,show n-i=(n-(i+1))+1 by omega,List.range'_succ,ParityRoute.code]

theorem WordOf.shadow (a : WordOf sc n p f m) :
    Shadow sc n p (fun i=>pad n f i+pad n f i) :=
  ⟨_,ParityPriceRead.add sc a.2 a.2,(lowCode n f).add (lowCode n f)⟩

def Steps (n : Nat) (v f c : Nat→Int) :=
  c 0=0 ∧ ∀ i≤n,v i+c i=2*pad n f i+32*c (i+1)

theorem Shadow.steps (a : Shadow sc n p g) (e : WordOf sc n p f m) :
    ∃ c,Steps n g f c := by
  obtain ⟨z,w,r,z₀,h⟩ := a
  obtain ⟨s,s₀,t⟩ := lowCode n f
  have eq := ParityPriceDigits.inject sc _ _ (Eq.trans (Eq.symm w)
    (ParityPriceRead.add sc e.2 e.2))
  refine ⟨fun i=>2*s i-r i,?_,?_⟩
  · dsimp only;omega
  intro i m
  have l := h i m
  have q := t i m
  dsimp only
  omega

def base (v next carry : Int) := ((v+carry+32*next+16)%64-16)/2
def advanceDigit (v next carry : Int) := (v+carry-2*base v next carry)/32

theorem extract {x y c d e v w : Int} (l : v+c=2*x+32*d)
    (r : w+d=2*y+32*e) (b : x.natAbs≤8) :
    base v w c=x ∧ advanceDigit v w c=d := by
  have val : base v w c=x := by unfold base;omega
  refine ⟨val,?_⟩
  rw [advanceDigit,val];omega

structure Run (n : Nat) (v f c : Nat→Int) : Prop where
  initial : c 0=0
  data : ∀i≤n,(v i).natAbs≤127
  carry : ∀i≤n,(c i).natAbs≤5
  bound : ∀i<n,(f i).natAbs≤8
  digit : ∀i<n,base (v i) (v (i+1)) (c i)=f i
  next : ∀i<n,advanceDigit (v i) (v (i+1)) (c i)=c (i+1)

theorem run (a : Shadow sc n p g) (s : Fine sc n p m) (b : m≤8)
    (raw : ∀ i≤n,(g i).natAbs ≤ 127) :
    ∃ c,Run n g (digits sc n p) c := by
  have e : WordOf sc n p (digits sc n p) m := s.recover (by omega)
  obtain ⟨c,ini,t⟩ := a.steps e
  have v (i : Nat) (m : i<n) :
      base (g i) (g (i+1)) (c i)=digits sc n p i ∧
      advanceDigit (g i) (g (i+1)) (c i)=c (i+1) := by
    have h := t _ (Nat.le_of_lt m)
    rw [pad,ite_eq_left m] at h
    exact extract h (t _ m) (Nat.le_trans (e.1 i) b)
  refine ⟨c,ini,raw,?_,fun i _=>Nat.le_trans (e.1 i) b,fun i m=>(v _ m).1,fun i m=>(v _ m).2⟩
  intro i m
  induction i with
  | zero => rw [ini];decide
  | succ i ih =>
    have h := t _ (Nat.le_of_lt m)
    rw [pad,ite_eq_left (show i<n from m)] at h
    have y := raw i (Nat.le_of_lt m)
    have z := e.1 i
    have o := ih (Nat.le_of_lt m)
    omega

#print axioms run
end PortChart.Exit.Reopen.Gauge.Word
