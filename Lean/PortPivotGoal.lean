import PortPivotClean

/-! PC257: the index bank now encodes the two tight pivots of the first augmentation. The dense panel is still the original: subsequent code must implement accesses to the sheared/updated chart. The NextCore reduction does not assume its existence. -/
namespace PortPivot
open PortEvent
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable (tail : Program) (sc : Scalars P) {u : Input F P} {x y z : Ctrl F P} {i j : Nat}

variable {a b r s : Nat} {d e : Bid}

omit [DecidableEq F] [DecidableLE P] in
theorem Queue.reprice (s : Queue u x y j) (h : z.value = x.value) : Queue u z y j := by
  simpa only [Queue,score,gap,pairPrice,h] using s

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem budget (pos : 0 < u.m) (width : u.m ≤ u.n) (even : u.m%2=0)
    {t : Nat} (ht : t ≤ count u * (15*u.m+26)) :
    t+7+11 ≤ 59*u.m*u.n := by
  have h := bounds even
  have s : 15*u.m+26 ≤ 41*u.m := by omega
  have v := Nat.mul_le_mul (show count u ≤ u.n by omega) s
  have l : 1 ≤ u.m*u.n := Nat.mul_pos pos (by omega)
  rw [←Nat.mul_assoc,Nat.mul_comm u.n,Nat.mul_assoc,Nat.mul_comm u.n] at v
  rw [Nat.mul_assoc]
  omega

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

structure Next (sc : Scalars P) (u : Input F P) (z : Ctrl F P) : Prop where
  pc : z.pc=257
  start : Begin sc u {z with pc:=87}
  elapsed : best z < clock sc u z (record z)
  first : Augmented sc u z (record z)

theorem next (start : Found sc u x) (legal : u.Legal) (even : u.m%2=0) :
    ∃ z t, Segment (live tail sc u) x z t ∧ t ≤ 59*u.m*u.n ∧ Next sc u z ∧
      z.value = x.value ∧ z.field = x.field ∧ z.result = x.result ∧
      ∀ k < 20, z.index k = x.index k := by
  have b : Begin sc u {x with pc:=87} := start.input.beginState
  have p : Written sc u x (grand u) := b.prices
  obtain ⟨a,v,ha⟩ := initialise tail sc start
  obtain ⟨y,t,w,ht,hy⟩ := sweep tail sc ha p (count u) (Nat.zero_add _)
  obtain ⟨z,r,hz,c⟩ := clean tail sc hy
  have fields : z.field = x.field := c.restored b.mem.data
    (by have := legal.1;unfold span;omega)
  have k := c.keep
  have kept : Same {x with pc:=87} z :=
    ⟨fun i h => k.saved _ (by omega),fun i _ => congrFun k.vals i,fields,k.result⟩
  have restored := kept.restore b
  have old : Queue u x z (count u) :=
    hy.old.same (by rw [record,record,c.index]) (congrFun c.index _)
  have win₀ := old.win legal.1 even
  have win := (old.reprice k.vals).win legal.1 even
  have leap : best z < clock sc u z (record z) := by
    simpa only [best,clock,score,gap,pairPrice,k.vals] using after_gate win₀ start even
  have nw : Winner u {z with pc:=87} (record z) := ⟨win.offer,win.least⟩
  have a' := augmentation nw restored even
  have proof : Augmented sc u z (record z) :=
    ⟨win,a'.progress,a'.earliest,a'.feasible,a'.balances,a'.fewer,a'.two⟩
  exact ⟨_,_,join v (join w r),by have := budget legal.1 legal.2.1 even ht;omega,
    ⟨hz,restored,leap,proof⟩,k.vals,fields,k.result,k.saved⟩

theorem fullNext (legal : u.Legal) (even : u.m%2=0) :
    ∃ z t, Segment (live tail sc u) u.start z t ∧ Next sc u z ∧
      t ≤ 154*u.m*u.n + (6*(u.m/2)+7*u.g+10) + (16*grand u+7) := by
  obtain ⟨a,p,v,ha,hp⟩ := fullGate (suffix tail) sc legal even
  obtain ⟨z,q,w,hq,hz,_⟩ := next tail sc ha legal even
  refine ⟨_,_,join v w,hz,?_⟩
  rw [Nat.mul_assoc] at hp hq ⊢
  omega

def NextSpec (u : Input F P) (k C : Nat) : Prop :=
  ∀ x : Ctrl F P, Next sc u x →
    ∃ t y, Segment (live tail sc u) x y t ∧ End sc u y ∧
      t^(2*k) ≤ (C*u.m)^(2*k)*u.n^(5*k+2)

theorem gateOfNext {k C : Nat} (legal : u.Legal) (even : u.m%2=0)
    (engine : NextSpec tail sc u k C) :
    GateSpec (suffix tail) sc u k (2*(C+59)) := by
  intro x hx
  obtain ⟨a,p,v,hp,ha,_⟩ := next tail sc hx legal even
  obtain ⟨t,y,w,hy,ht⟩ := engine a ha
  exact ⟨_,_,join v w,hy,
    chargeMN (Nat.lt_of_lt_of_le legal.1 legal.2.1) ht (by omega)⟩

def NextCore : Prop :=
  ∀ k : Nat, 0 < k → ∃ (tail : Program) (C : Nat),
    ∀ (F P : Type) [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
       [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
       (sc : Scalars P) (u : Input F P), u.Legal → u.m % 2 = 0 → NextSpec tail sc u k C

theorem gateCoreOfNext (engine : NextCore) : GateCore := by
  intro k hk
  obtain ⟨b,C,run⟩ := engine k hk
  refine ⟨suffix b,2*(C+59),?_⟩
  intro F P _ _ _ _ _ _ _ _ _ _ sc u h e
  exact gateOfNext b sc h e (run F P sc u h e)

theorem nextGoal (engine : NextCore) : FiveMachine.Goal :=
  gateGoal (gateCoreOfNext engine)

end PortPivot

