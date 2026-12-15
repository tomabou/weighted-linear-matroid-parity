import PortChartConfig

/-! Compute the row-major placement and all source bounds from the live PC263 state. Even A+N² is formed by charged unary loops. The two constants R,H are embedded at compile time. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P} {i j k l r c a b : Nat}


def setup (R H : Nat) : List Word :=
  [.copy 41 1,.add 41 1,.set 94 64,.set 95 15,.set 37 0,
   .mul 37 41 94,.set 38 (256+R+H+8),.add 38 6,.mul 38 37 95,.copy 39 38,
   .mul 39 37 37,.copy 40 6,.set 96 256,.add 40 96,.copy 42 4,
   .add 42 4,.copy 43 42,.add 43 0,.add 43 0,.set 44 16,
   .add 44 42,.set 45 16,.add 45 43,.set 46 16,.add 46 37,
   .copy 47 42,.add 47 31,.add 47 31,.copy 48 42,.add 48 32,
   .add 48 32]

variable (D : Job F P)

def ready := done D.x (setup D.reserve D.header)

def Word.target : Word → Nat
  | .set d _ | .copy d _ | .inc d | .add d _ | .mul d _ _ => d

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem preservePlan (x : Ctrl F P) (ws : List Word) {lo hi : Nat}
    (ok : ws.all (fun w => decide (lo ≤ w.target ∧ w.target < hi))=true)
    (i : Nat) (hi' : i<lo ∨ hi≤i) (hi'' : i<98 ∨ 100≤i) :
    (done x ws).index i=x.index i := by
  induction ws generalizing x with
  | nil => rfl
  | cons w ws ih =>
    rw [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [done,ih (w.write x) ok.2]
    have ne : i ≠ w.target := by have := ok.1;omega
    cases w <;> simp only [Word.target] at ne <;>
      simp only [Word.write,added,multiplied,key,ite_eq_right (show i≠98 by omega),
        ite_eq_right (show i≠99 by omega),ite_eq_right ne]

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem lowSeen (x : Ctrl F P) (R H : Nat) (i : Nat) (hi : i<37) :
    (done x (setup R H)).index i=x.index i :=
  preservePlan x _ (lo:=37) (hi:=97) (by rfl) i (.inl hi) (.inl (by omega))

theorem readyRegs : MapRegs D (ready D) := by
  obtain ⟨m,g,_,n,f⟩ := D.seed
  have top : D.x.index 31 = D.d.top := rfl
  have mate : D.x.index 32 = D.d.mate := rfl
  have width : 0+(D.x.index 1 + D.x.index 1)*64 = D.N := by
    rw [g]; unfold Job.N Input.n; omega
  have base : (((256+D.reserve+D.header+8) + D.x.index 6) + (0 + (D.x.index 1 + D.x.index 1)*64)*15) = D.base := by
    rw [width,f];unfold Job.base;omega
  have h := D.launch
  refine ⟨lowSeen _ _ _,width,base,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change ((((256+D.reserve+D.header+8) + D.x.index 6) + (0 + (D.x.index 1 + D.x.index 1)*64)*15) + (0 + (D.x.index 1 + D.x.index 1)*64)*(0 + (D.x.index 1 + D.x.index 1)*64)) = _
    rw [base,width]
  · change (D.x.index 6 + 256) = _
    rw [f]; rfl
  · change (D.x.index 1 + D.x.index 1) = _
    rw [g];unfold Input.n;omega
  · change (D.x.index 4 + D.x.index 4) = _
    rw [n];omega
  · change (((D.x.index 4 + D.x.index 4) + D.x.index 0) + D.x.index 0) = _
    rw [n,m];unfold span;omega
  · change (16 + (D.x.index 4 + D.x.index 4)) = _
    rw [n];unfold slot;omega
  · change (16 + (((D.x.index 4 + D.x.index 4) + D.x.index 0) + D.x.index 0)) = _
    rw [n,m];unfold slot grand;omega
  · change (16 + (0 + (D.x.index 1 + D.x.index 1)*64)) = _
    rw [width]; rfl
  · change (((D.x.index 4 + D.x.index 4) + D.x.index 31) + D.x.index 31) = _
    rw [n,top,launchIndex D.u D.even];omega
  · change (((D.x.index 4 + D.x.index 4) + D.x.index 32) + D.x.index 32) = _
    rw [n,mate,launchIndex D.u D.even];omega

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem bill_append (x : Ctrl F P) (as bs : List Word) :
    bill x (as++bs)=bill x as+bill (done x as) bs := by
  induction as generalizing x with
  | nil => simp [bill,done]
  | cons w as ih => rw [List.cons_append,bill,ih,bill,done,Nat.add_assoc]

def part0 : List Word := [.copy 41 1,.add 41 1,.set 94 64,.set 95 15,.set 37 0,
   .mul 37 41 94]

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem fee0 (x : Ctrl F P) : bill x (part0)=1+((4*x.index 1+2)+(1+(1+(1+(((x.index 1 + x.index 1)*(4*64+5)+3)+(0)))))) := rfl

def part1 (R H : Nat) : List Word := [.set 38 (256+R+H+8),.add 38 6,.mul 38 37 95,.copy 39 38,.mul 39 37 37]

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem fee1 (x : Ctrl F P) (R H : Nat) : bill x (part1 R H)=1+((4*x.index 6+2)+((x.index 37*(4*x.index 95+5)+3)+(1+((x.index 37*(4*x.index 37+5)+3)+(0))))) := rfl

def part2 : List Word := [.copy 40 6,.set 96 256,.add 40 96,.copy 42 4,.add 42 4]

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem fee2 (x : Ctrl F P) : bill x (part2)=1+(1+((4*256+2)+(1+((4*x.index 4+2)+(0))))) := rfl

def part3 : List Word := [.copy 43 42,.add 43 0,.add 43 0,.set 44 16,.add 44 42,
   .set 45 16]

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem fee3 (x : Ctrl F P) : bill x (part3)=1+((4*x.index 0+2)+((4*x.index 0+2)+(1+((4*x.index 42+2)+(1+(0)))))) := rfl

def part4 : List Word := [.add 45 43,.set 46 16,.add 46 37,.copy 47 42,.add 47 31]

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem fee4 (x : Ctrl F P) : bill x (part4)=(4*x.index 43+2)+(1+((4*x.index 37+2)+(1+((4*x.index 31+2)+(0))))) := rfl

def part5 : List Word := [.add 47 31,.copy 48 42,.add 48 32,.add 48 32]

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem fee5 (x : Ctrl F P) : bill x (part5)=(4*x.index 31+2)+(1+((4*x.index 32+2)+((4*x.index 32+2)+(0)))) := rfl

theorem setupRun :
    Runs D.sc D.u (plan (setup D.reserve D.header)) D.x (ready D) (2048*D.N*D.N) := by
  apply (planRun D.sc D.u D.x (setup D.reserve D.header) (by rfl)).mono
  rw [show setup D.reserve D.header = part0 ++ (part1 D.reserve D.header ++ (part2 ++ (part3 ++ (part4 ++ (part5))))) from rfl,
    bill_append,bill_append,bill_append,bill_append,bill_append,
    fee0,fee1,fee2,fee3,fee4,fee5]
  change (1+((4*D.x.index 1+2)+(1+(1+(1+(((D.x.index 1 + D.x.index 1)*(4*64+5)+3)+(0)))))))+((1+((4*D.x.index 6+2)+(((0 + (D.x.index 1 + D.x.index 1)*64)*(4*15+5)+3)+(1+(((0 + (D.x.index 1 + D.x.index 1)*64)*(4*(0 + (D.x.index 1 + D.x.index 1)*64)+5)+3)+(0))))))+((1+(1+((4*256+2)+(1+((4*D.x.index 4+2)+(0))))))+((1+((4*D.x.index 0+2)+((4*D.x.index 0+2)+(1+((4*(D.x.index 4 + D.x.index 4)+2)+(1+(0)))))))+(((4*(((D.x.index 4 + D.x.index 4) + D.x.index 0) + D.x.index 0)+2)+(1+((4*(0 + (D.x.index 1 + D.x.index 1)*64)+2)+(1+((4*D.x.index 31+2)+(0))))))+((4*D.x.index 31+2)+(1+((4*D.x.index 32+2)+((4*D.x.index 32+2)+(0))))))))) ≤ _
  obtain ⟨m,g,_,n,f⟩ := D.seed
  have top : D.x.index 31 < D.u.m := D.offer.row
  have mate : D.x.index 32 < D.u.m := D.offer.col
  have width : 0+(D.x.index 1 + D.x.index 1)*64 = D.N := by
    rw [g];unfold Job.N Input.n;omega
  have b := D.boundE
  have p := D.long
  have nn : D.N ≤ D.N*D.N := by simpa using Nat.mul_le_mul_right D.N p
  have big : D.u.n ≤ D.N := by unfold Job.N;omega
  have gm : D.u.g ≤ D.u.n := by unfold Input.n;omega
  have mm := D.m
  have lim := D.cap
  rw [width,m,g,n,f,Nat.mul_add D.N (4*D.N),←Nat.mul_assoc D.N 4,Nat.mul_comm D.N 4,
    Nat.mul_assoc 4 D.N,Nat.mul_assoc 2048]
  omega

end PortChart

