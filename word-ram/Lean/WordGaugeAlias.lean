import WordGaugePull
import WordGaugeIngest
/-! Exact alias-table writer: raw pre-contact labels are forwarded on
the real coordinates. A link lookup follows the old-key alias and a
single turn bit on each cut. Both columns are written in one pass. -/
namespace WordRAM.Native.Low32.Ingest
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open Reopen
open WordOrbit.Packed WordOrbit.Address WordRelative.Source
open Flat (key atAxis)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3100000
set_option maxRecDepth 8200
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w : Books P}
  {R : Reg} {f : Nat→Nat→Int} {e : Expr} {xs : List Nat}

variable {a : Harvest F P} {routes : Nat→List Nat}

def sw (a : Harvest F P) (j : Nat) := (flip a (WordOrbit.Packed.old a j)).toNat
structure Legacy (h : Mem b) (a : Harvest F P) : Prop where
  labels : ∀j<(reserve a.board).cs.length,get h .gram 5 (j+1) 5=WordOrbit.Packed.old a j
  turns : ∀j<(reserve a.board).cs.length,get h .gram 5 (j+1) 7=sw a j
  fst : ∀k∈a.ledger.cs,get h .gram 2 k 0=dir (a.ledger.link k).1
  snd : ∀k∈a.ledger.cs,get h .gram 2 k 1=dir (a.ledger.link k).2

def previousAt (a : Harvest F P) (u : Input F P) (h : Mem b) (t : Nat) :=
  ∀i<t,get h .gram 5 (i+1) 0=dir (previous a u i)

def forward : Cmd := .store .gram (lit 5) (inc .outer) .zero (inc .outer)
def fromSide (sx : Expr) : Expr := .load .gram (lit 2) (addr .outer 5) sx
def other : Expr := .add (.reg .labels) (.mul (.reg .scale) (addr .outer 7))
def fetchPair : Cmd :=
  .both (.store .gram (lit 5) lhs .zero (fromSide (addr .outer 7)))
        (.store .gram (lit 5) rhs .zero (fromSide other))
def emit : Cmd := .both (.loop .outer (.reg .old) forward) (.loop .outer (.reg .tj) fetchPair)

theorem forwardReal (r : a.Restart sc u routes)
    (c : Config ρ (span u) (reserve a.board).cs.length t) (h : Mem b) :
    ∃ y,Exec h ρ (.loop .outer (.reg .old) forward) y (4+span u*(19+3)) ∧
      Same h y 5 0 1 ∧ previousAt a u y (span u) := by
  apply GaugeClass.loop c.spanReg (fun j h'=>Same h h' 5 0 1 ∧ previousAt a u h' j)
    ⟨.id,fun _ lt=>by omega⟩
  intro j mj g hs
  have sj : Small b (j+1):=c.spanReg.small.down mj
  have sc : Const (bind ρ .outer j) := ⟨c.one,c.neg,c.space⟩
  have atj : atReg (bind ρ .outer j) .outer j := decode (nat_fits (sj.down (by omega)))
  have val := Const.incAt (h:=g) sc .outer atj sj
  have frame : Same h (put g .gram 5 (j+1) 0 (j+1:Nat)) 5 0 1 := hs.1.add (i:=0) (by decide) _
  refine ⟨_,.store (sc.literal _ (by decide)) val zero_read val,frame,?_⟩
  intro i mi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ mi) with lt|rfl
  · rw [read_put _ _ _ (c.space.down (by decide)) (sj.down (by omega)) small_zero _ _ _
      (nat_fits sj),ite_eq_right (by simp [show i≠j by omega])]
    exact hs.2 i lt
  rw [onReal r mj]
  exact written (c.space.down (by decide)) sj small_zero (nat_fits sj)

theorem fetch (r : a.Restart sc u routes)
    (c : Config ρ (span u) (reserve a.board).cs.length t)
    (j : Nat) (mj : j<(reserve a.board).cs.length) (l : Legacy h a) (frame : Same h out 5 0 1) :
    let σ := bind ρ .outer j
    Eval out σ (fromSide (addr .outer 7)) (dir (previous a u (span u+2*j))) 62 ∧
    Eval out σ (fromSide other) (dir (previous a u (span u+2*j+1))) 66 := by
  let σ := bind ρ .outer j
  have sc : Const σ := ⟨c.one,c.neg,c.space⟩
  have sj : Small b (j+1) := c.cuts.small.down mj
  have atj : atReg σ .outer j := decode (nat_fits (sj.down (by omega)))
  have key := addrAt (h:=out) sc .outer atj sj 5 (by decide)
  have side := addrAt (h:=out) sc .outer atj sj 7 (by decide)
  have s₅ : Small b 5 := c.space.down (by decide)
  rw [frame.gr 5 s₅ _ _ s₅ (by omega),l.labels j mj] at key
  rw [frame.gr 5 s₅ _ _ (c.space.down (by decide)) (by omega),l.turns j mj] at side
  let k:=WordOrbit.Packed.old a j
  have ev := couple r mj
  dsimp only at ev
  change (previous a u _,previous a u _)=if flip a k then _ else _ at ev
  change Eval out σ _ (Bool.toNat (flip a k)) _ at side
  have h₂ : Eval out σ (lit 2) (2:Nat) 5 := sc.literal _ (by decide)
  have left:=frame.gr 2 (c.space.down (by decide)) k 0 small_zero (.inl (by decide))
  have right:=frame.gr 2 (c.space.down (by decide)) k 1 (c.space.down (by decide)) (.inl (by decide))
  rw [l.fst k (back r mj)] at left
  rw [l.snd k (back r mj)] at right
  cases e : flip a k with
  | false =>
    rw [e] at side ev
    simp only [Bool.false_eq_true,ite_false,Prod.ext_iff] at ev
    change Eval out σ _ (0:Nat) _ at side
    have rev : Eval out σ other (1:Nat) 34 :=
      .add (var_read sc.one) (.mul (var_read sc.neg) side (sc.fits (by decide))) (sc.fits (by decide))
    rw [ev.1,ev.2,←left,←right]
    exact ⟨.load h₂ key side,.load h₂ key rev⟩
  | true =>
    rw [e] at side ev
    simp only [ite_true,Prod.ext_iff] at ev
    change Eval out σ _ (1:Nat) _ at side
    have rev : Eval out σ other (0:Nat) 34 := by
      have h:=Eval.add (var_read (h:=out) sc.one) (Eval.mul (var_read sc.neg) side (sc.fits (by decide))) (sc.fits (by decide))
      exact h
    rw [ev.1,ev.2,←right,←left]
    exact ⟨.load h₂ key side,.load h₂ key rev⟩

#print axioms fetch
end WordRAM.Native.Low32.Ingest
