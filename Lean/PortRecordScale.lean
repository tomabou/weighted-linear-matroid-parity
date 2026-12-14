import PortRecordSorted

/-! Instruction-level rounding up to the first binary scale spanning 8n.
Only N=64n is read. Geometric doubling, including the unary increments,
takes linear time and does not assume an instruction for logarithms,
general arithmetic or address multiplication. -/
namespace PortRecordScale
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart

def log (n : Nat) := (8*n-1).log2+1
def width (n : Nat) := 2^log n

theorem extent {n : Nat} (h : 0<n) : 8*n≤width n ∧ width n<16*n := by
  have lo := Nat.lt_log2_self (n:=8*n-1)
  have hi := Nat.log2_self_le (n:=8*n-1) (by omega)
  unfold width log
  rw [Nat.pow_succ] at lo ⊢
  omega

theorem small {n k : Nat} (h : 0<n) (lt : k<log n) : 2^k<8*n := by
  have e := (Nat.le_log2 (n:=8*n-1) (by omega)).mp
    (show k≤(8*n-1).log2 by unfold log at lt;omega)
  omega

structure Local (x y : Ctrl F P) : Prop where
  keep : ∀ k, k<59 ∨ 96<k → y.index k=x.index k
  value : y.value=x.value
  field : y.field=x.field
  result : y.result=x.result

variable {F P : Type} {x y z : Ctrl F P} {n i k : Nat}

theorem Local.same (x : Ctrl F P) : Local x x := ⟨fun _ _ => rfl,rfl,rfl,rfl⟩

theorem Local.set (a : Local x y) (ok : 59≤k ∧ k≤96) (v : Nat) :
    Local x (setI y k v) :=
  ⟨fun l b => (set_ne _ _ (by omega)).trans (a.keep l b),a.value,a.field,a.result⟩

theorem Local.join (a : Local x y) (b : Local y z) : Local x z :=
  ⟨fun k h => (b.keep k h).trans (a.keep k h),b.value.trans a.value,
    b.field.trans a.field,b.result.trans a.result⟩

def start : List Atom := [.lit 94 1,.lit 95 8]
def copy : List Atom := [.mov 91 94,.lit 96 0]
def step : List Atom := [.inc 94,.inc 95,.inc 95,.inc 95,.inc 95,
  .inc 95,.inc 95,.inc 95,.inc 95,.inc 96]
def grow := block copy ;;ₚ loop (.le 91 96) (block step)
def scale := loop (.le 1 95) grow
def program := block start ;;ₚ scale

structure Power (x y : Ctrl F P) (k : Nat) : Prop extends Local x y where
  one : y.index 94=k
  eight : y.index 95=8*k

structure Count (x y : Ctrl F P) (k i : Nat) : Prop extends Power x y (k+i) where
  stop : y.index 91=k
  tick : y.index 96=i

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P}

omit [DecidableEq F] [DecidableLE P] in
theorem init (sc : Scalars P) (x : Ctrl F P) : Power x (after sc x start) 1 := by
  refine ⟨?_,rfl,rfl⟩
  simp only [start,after,act]
  repeat' apply Local.set (ok:=by decide)
  exact .same _

omit [DecidableEq F] [DecidableLE P] in
theorem Power.beginLoop (p : Power x y k) (sc : Scalars P) :
    Count x (after sc y copy) k 0 := by
  refine ⟨⟨?_,p.one,p.eight⟩,p.one,rfl⟩
  simp only [copy,after,act]
  repeat' apply Local.set (ok:=by decide)
  exact p.toLocal

omit [DecidableEq F] [DecidableLE P] in
theorem Count.more (p : Count x y k i) (sc : Scalars P) :
    Count x (after sc y step) k (i+1) := by
  refine ⟨⟨?_,congrArg Nat.succ p.one,?_⟩,p.stop,congrArg Nat.succ p.tick⟩
  · simp only [step,after,act]
    repeat' apply Local.set (ok:=by decide)
    exact p.toLocal
  change y.index 95+8=8*(k+(i+1))
  rw [p.eight];omega

theorem Power.grow (p : Power x y k) :
    ∃ z, Runs sc u grow y z (12*k+3) ∧ Power x z (k*2) := by
  obtain ⟨z,r,h⟩ := iterate (sc:=sc) (u:=u) (body:=block step) (d:=.le 91 96)
    (n:=k) (k:=10) (fun i z => Count x z k i) (p.beginLoop sc)
    (fun i lt w a => ⟨by rw [test,a.stop,a.tick];omega,_,straight sc u w step,a.more sc⟩)
    (fun w a => by rw [test,a.stop,a.tick];omega)
  rw [Nat.mul_two]
  exact ⟨_,((straight sc u y copy).seq r).mono (by change 2+(k*(10+2)+1) ≤ _;omega),h.toPower⟩

theorem Power.roundUp (nleft : Nat) (w : x.index 1=64*n) (hn : 0<n)
    (p : Power x y (2^k)) (e : k+nleft=log n) :
    ∃ z, Runs sc u scale y z (17*(width n-2^k)+1) ∧ Power x z (width n) := by
  have wt := (p.keep _ (by decide : 1<59 ∨ 96<1)).trans w
  induction nleft generalizing k y with
  | zero =>
    have eq : 2^k=width n := congrArg (fun l => 2^l) e
    have done : test y (.le 1 95) := by
      rw [test,wt,p.eight,eq]; have := (extent hn).1;omega
    rw [eq] at p ⊢
    exact ⟨_,(Runs.stop sc u done PortRecordScale.grow).mono (by omega),p⟩
  | succ m ih =>
    have lt := small hn (show k<log n by omega)
    have cont : ¬test y (.le 1 95) := by rw [test,wt,p.eight];omega
    obtain ⟨a,r,f⟩ := p.grow (sc:=sc) (u:=u)
    rw [←Nat.pow_succ] at f
    obtain ⟨z,s,h⟩ := ih f (by omega) ((f.keep _ (by decide)).trans w)
    have le : 2^(k+1)≤width n := Nat.pow_le_pow_right (by decide) (by omega)
    have pos : 0<2^k := Nat.pow_pos (by decide)
    refine ⟨_,(Runs.again cont r s).mono ?_,h⟩
    rw [Nat.pow_succ] at le ⊢
    omega

theorem run (w : x.index 1=64*n) (hn : 0<n) :
    ∃ z, Runs sc u program x z (17*width n) ∧ Power x z (width n) := by
  obtain ⟨z,r,p⟩ := Power.roundUp (sc:=sc) (u:=u) (k:=0) (log n) w hn
    (init sc x) (by omega)
  have := (extent hn).1
  exact ⟨z,((straight sc u x start).seq r).mono (by change 2+(17*(width n-1)+1) ≤ _;omega),p⟩

#print axioms extent
#print axioms small
#print axioms Local.same
#print axioms Local.set
#print axioms Local.join
#print axioms init
#print axioms Power.beginLoop
#print axioms Count.more
#print axioms Power.grow
#print axioms Power.roundUp
#print axioms run

end PortRecordScale
