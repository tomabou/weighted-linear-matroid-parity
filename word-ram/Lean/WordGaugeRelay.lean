import WordGaugeRemaining
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7600
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat→Nat} {g : Birth F P}

namespace Double
open ParityUnits WordOrbit.Stamp.Arm
variable {U : Units g.desk.s.g Nat} {c z e l : Nat}


structure Links (h : Mem b) (N : Nat) (g : Birth F P) : Prop where
  rows : tracks h 0 (N+1) (block g)
  jump : ∀i,i=N ∨ g.desk.s.g.role i=.plus → get h .gram 8 4 (block g i)=point g N i

theorem Links.shift (a : Links h N g) (s : Small b 8) (f : Frame h out 8 p) (ne : p≠0 ∧ p≠4) :
    Links out N g :=
  ⟨fun i m=>(f.gr 8 s _ small_zero (.inr (Ne.symm ne.1)) _).trans (a.rows _ m),
    fun i m=>(f.gr 8 s _ (s.down (by decide)) (.inr (Ne.symm ne.2)) _).trans (a.jump _ m)⟩

theorem here.down (a : Valid N g U) (t : here (g:=g) N U c l) : c≤N:=by
  rcases t with rfl|⟨s,_⟩
  · exact Nat.le_refl _
  exact Nat.le_of_lt (a.scope _ (a.live _ s))

def read (p : Nat) (x : Expr) := Expr.load .gram (lit 8) (lit p) x
def putAt (p : Nat) (x y : Expr) := Cmd.store .gram (lit 8) (lit p) x y
def putPos (y : Expr) := putAt 2 .zero y
def pos := read 2 .zero
def owner := read 0 pos
def send (p : Nat) := putAt p owner (.add pos (.reg .labels))
def step (p : Nat) := Cmd.both (send p) (putPos (read 4 owner))
def getPos (h : Mem b) (c : Nat) := get h .gram 8 2 0=c

theorem load {x : Expr} {n : Nat} (a : Const ρ) (l : p≤33) (m : Eval h ρ x i n)
    (eq : get h .gram 8 p i=j) : Eval h ρ (read p x) j (17+(1+2*p)+n+1) ∧ Small b j := by
  have val : Eval h ρ (read p x) (get h .gram 8 p i) (17+(1+2*p)+n+1):=
    .load (a.literal _ (by decide)) (a.literal _ (by omega)) m
  rw [eq] at val
  have sm : Fits b j := by rw [←eq];exact Subtype.property _
  exact ⟨val,sm⟩

theorem atBlock (a : Const ρ) (m : Links h N g) (t : c≤N) (ptr : getPos h c) :
    Eval h ρ owner (block g c) 43 :=
  (load a (by decide) (load (i:=0) a (by decide) zero_read ptr).1 (m.rows _ (by omega))).1

def fee (p : Nat) := (17+(1+2*p)+43+26+1)+(17+5+1+(17+9+43+1)+1)
theorem relay (a : Const ρ) (sz : Small b (N+1)) (v : Valid N g U) (t : here (g:=g) N U c l)
    (lp : 5≤p ∧ p≤6) (m : Links h N g) (ptr : getPos h c) :
    ∃y z,Exec h ρ (step p) z (fee p) ∧ Frame h y 8 p ∧ Frame y z 8 2 ∧
      getPos z (point g N c) ∧
      ∀j,Small b j→get z .gram 8 p j=if j=block g c then ((c+1:Nat):Int) else get h .gram 8 p j := by
  have l:=t.down v
  have e:=atBlock a m l ptr
  have h₁:Small b 8:=a.space.down (by decide)
  have hc : Fits b ((c+1:Nat):Int):=nat_fits (sz.down (by omega))
  have f : Eval h ρ (.add pos (.reg .labels)) (c+1:Nat) 26:=by
    rw [Int.natCast_add,Int.natCast_one] at hc ⊢
    exact .add (load (i:=0) a (by decide) zero_read ptr).1 (var_read a.one) hc
  let y:=put h .gram 8 p (block g c) (c+1:Nat)
  have fr : Frame h y 8 p:=Frame.id.put _ _
  have m':=m.shift h₁ fr (by omega)
  have ptr' : getPos y c:=(fr.gr _ h₁ _ (h₁.down (by decide)) (.inr (by omega)) _).trans ptr
  obtain ⟨val,sm⟩:=load a (by decide) (atBlock a m' l ptr') (m'.jump c (t.imp id And.left))
  let z:=put y .gram 8 2 0 (point g N c)
  have fr' : Frame y z 8 2:=Frame.id.put _ _
  refine ⟨y,z,.both (.store (a.literal _ (by decide)) (a.literal _ (by omega)) e f)
      (.store (a.literal _ (by decide)) (a.literal _ (by decide)) zero_read val),fr,fr',
      written h₁ (h₁.down (by decide)) small_zero (nat_fits sm),?_⟩
  intro j sj
  rw [fr'.gr _ h₁ _ (h₁.down (by omega)) (.inr (by omega))]
  unfold y
  rw [read_put _ _ _ h₁ (h₁.down (by omega)) sj _ _ _ hc]
  grind

#print axioms relay
end Double
end WordRAM.Native.Low32.Chrono
