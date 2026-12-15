import PortChartCommit

/-! Fill the complete coefficient and descriptor strips in O(mN²) charged machine steps. The descriptor is exactly the signed-price pass input. -/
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


variable {D : Job F P}

structure Prepared (D : Job F P) (x : Ctrl F P) : Prop where
  prices : PriceInput D x
  raw : Raw D x
  zero : x.field D.E=0
  coef : ∀ j < count D.u, x.field (D.coef+j)=PortPivot.amount D.u j
  blank : ∀ a, D.base ≤ a → x.field a=0
  result : x.result=D.x.result

def openPair : List Word := [.set 51 0,.set 52 0,.set 53 1,.copy 54 40,.copy 55 40,.add 55 4]
def beginState (D : Job F P) := done (ready D) openPair

theorem firstPrefixAux (r : MapRegs D x) (f : x.field=D.x.field ∧ x.value=D.x.value ∧ x.result=D.x.result) : Prefix D 0 (done x openPair) := by
  have s : Free 51 x (done x openPair) := safePlan _ openPair (by decide) (by decide)
  have q : Cursor D 0 (done x openPair) := by
    refine ⟨r.move (fun i hi => s.ix _ (by omega)),rfl,rfl,rfl,r.coef,?_⟩
    change x.index 40+x.index 4=_
    rw [r.coef,r.seed.2.2.2.1];rfl
  have e : (done x openPair).field=D.x.field := s.field.trans f.1
  refine ⟨q,?_,?_,?_,fun _ h=>by omega,fun _ h=>by omega,fun _ h=>by omega,
    fun h=>by omega,s.val.trans f.2.1,s.res.trans f.2.2⟩
  · intro i hi j hj
    rw [e,D.rawInput i hi j hj]
  · rw [e,D.blank (Nat.le_refl _)]
  · intro a ha
    rw [e,D.blank (by unfold Job.coef at ha;omega)]

theorem firstPrefix (D : Job F P) : Prefix D 0 (beginState D) :=
  firstPrefixAux (readyRegs D) (unchanged D.x (setup D.reserve D.header))

def seedCost (C : Nat) := 7+4*C
def stripCost (m N C : Nat) := seedCost C+(C*(trackTime m N+20+2)+1)
def strip := plan openPair ;;ₚ loop (.le 4 51) processPair

theorem openRun (r : MapRegs D x) : Runs D.sc D.u (plan openPair) x (done x openPair) (seedCost (count D.u)) := by
  apply (planRun _ _ _ openPair (by decide)).mono
  change 1+(1+(1+(1+(1+(4*x.index 4+2+0))))) ≤ _
  rw [r.seed.2.2.2.1,seedCost];omega

theorem stripRun (D : Job F P) :
    ∃ y, Runs D.sc D.u strip (ready D) y (stripCost D.u.m D.N (count D.u)) ∧ Prepared D y := by
  have start := openRun (readyRegs D)
  have step : ∀ j, j<count D.u → ∀ y, Prefix D j y →
      ¬test y (.le 4 51) ∧ ∃ z, Runs D.sc D.u processPair y z (trackTime D.u.m D.N+20) ∧
        Prefix D (j+1) z := by
    intro j hj y p
    refine ⟨?_,processRun p hj⟩
    rw [test,p.regs.line,p.regs.reg.seed.2.2.2.1];omega
  have stop : ∀ y, Prefix D (count D.u) y → test y (.le 4 51) := by
    intro y p
    rw [test,p.regs.line,p.regs.reg.seed.2.2.2.1];omega
  obtain ⟨y,r,p⟩ := iterate (Prefix D) (firstPrefix D) step stop
  obtain ⟨l,t⟩ := p.best D.offer.line
  exact ⟨y,start.seq r,⟨p.regs.reg,p.val,l,t,p.gate,p.kind⟩,p.raw,p.zero,p.coef,
    fun a ha=>p.future a (by have := D.room;omega),p.res⟩

theorem stripBound (D : Job F P) :
    stripCost D.u.m D.N (count D.u) ≤ 80*(D.u.m*D.N*D.N) := by
  have pm := D.legal.1
  have pn := D.long
  have lim : count D.u≤D.N := by have := D.cap;unfold Job.N;omega
  have mn : D.N ≤ D.u.m*D.N := by simpa using Nat.mul_le_mul_right D.N pm
  have m : D.u.m ≤ D.u.m*D.N := by simpa using Nat.mul_le_mul_left D.u.m pn
  have k : D.u.m*D.N≤D.u.m*D.N*D.N := by simpa using Nat.mul_le_mul_left (D.u.m*D.N) pn
  have h : trackTime D.u.m D.N+20+2 ≤ 60*(D.u.m*D.N) := by
    unfold trackTime
    rw [Nat.mul_add D.u.m, Nat.mul_add D.u.m, Nat.mul_add D.u.m,
      ←Nat.mul_assoc D.u.m 8,Nat.mul_comm D.u.m 8,Nat.mul_assoc 8]
    omega
  have q := Nat.mul_le_mul lim h
  rw [Nat.mul_comm D.N, Nat.mul_assoc 60] at q
  unfold stripCost seedCost
  omega

def prep (R H : Nat) := plan (setup R H) ;;ₚ strip

theorem prepRun (D : Job F P) :
    ∃ y, Runs D.sc D.u (prep D.reserve D.header) D.x y (2128*(D.u.m*D.N*D.N)) ∧ Prepared D y := by
  obtain ⟨y,r,k⟩ := stripRun D
  refine ⟨y,((setupRun D).seq r).mono ?_,k⟩
  have n : D.N ≤ D.u.m*D.N := by simpa using Nat.mul_le_mul_right D.N D.legal.1
  have h := Nat.mul_le_mul_right D.N n
  have q := stripBound D
  rw [Nat.mul_assoc 2048];omega

end PortChart
