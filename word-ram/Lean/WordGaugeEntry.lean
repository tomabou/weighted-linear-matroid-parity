import WordGaugeMarkerPass
import WordGaugePathNative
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

namespace Tint
open Ordinary WordRelative.Source WordOrbit.Stamp.Color
variable {f₀ : Nat} {codec : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code} {T : TensorBlocks.Table}
    {G : Book P} {s : Frontline F P}
    {e e₁ e₂ : Expr} {x₁ x₂ z₁ z₂ : Int}

namespace Entry
open WordOrbit.Parent BoardCalendar BoardWalk Trail
open Relay (parent Table)
variable {q₀ : Tiles} {v e : Nat} {Gph : ParityBR.Graph Nat} {pool : Nat→Roster} {xs : Legs}
  {l : Log F P} {A : Desk F P} {c : Cutout}


def view (h : Mem b) (k : Nat) := get h .gram 8 19 (k+1)
def assign (old : Nat→Int) (k i j : Nat) := if j=k then (i:Int) else old j

def ReadyAt (s : Book P) (a : Nat→Int) :=
  ∀i,s.g.role i=.plus → a (s.g.block i)=s.gate (s.g.block i)

def Wired (h : Mem b) (s : Book P) := ReadyAt s (view h)
variable {p₀ : Nat→Int}

theorem wake (m : ReadyAt G p₀) (a : Roster) :
    ReadyAt (G.wake a r i) (assign p₀ (G.g.block i) i) := by
  intro j sj
  change assign _ _ _ (G.g.block j)=↑(if G.g.block j=G.g.block i then i else G.gate (G.g.block j))
  unfold assign
  split
  · rfl
  next ne=>exact m _ (by simp only [Book.wake,ite_eq_right ne] at sj;exact sj)

theorem turn (m : ReadyAt G p₀) :
    ReadyAt (G.reorient i) (assign p₀ (G.g.block i) i) := by
  intro j sj
  change assign _ _ _ (G.g.block j)=↑(if G.g.block j=G.g.block i then i else G.gate (G.g.block j))
  unfold assign
  split
  · rfl
  next ne=>exact m _ (by simp only [Book.reorient,ite_eq_right ne] at sj;exact sj)

theorem fold (m : ReadyAt G p₀) :
    ReadyAt (G.fold c t d) (assign p₀ (G.tipKey c) d) := by
  intro i si
  change assign _ _ _ _=↑(if (G.fold c t d).g.block i=G.tipKey c then d else G.gate _)
  unfold assign
  split
  · rfl
  next ne=>
    have off : ¬(i=t ∨ i=d):=fun h=>ne (ite_eq_left h)
    have away : ¬G.activeKey c (G.g.block i):=by
      intro u
      apply ne
      unfold Book.activeKey at u
      change (if i=t ∨ i=d then G.tipKey c else c.fuse G.g.block i)=_
      rw [ite_eq_right off,Cutout.fuse,ite_eq_left u]
      rfl
    have live : G.g.role i=.plus:=by
      simp only [Book.fold,ite_eq_right off,ite_eq_right away] at si;exact si
    have eq : (G.fold c t d).g.block i=G.g.block i:=by
      unfold Book.activeKey at away
      simp only [Book.fold,ite_eq_right off,Cutout.fuse,ite_eq_right away]
    rw [eq]
    exact m i live

def log (p : Nat→Int) (f : Nat→Nat) : Legs→Nat→Int
  | []=>p
  | (i,_)::xs=>log (assign p (f i) i) f xs

theorem cascade (m : ReadyAt l.desk.s p₀) :
    ReadyAt (Log.cascade q₀ pool l r xs).desk.s (log p₀ l.desk.s.g.block xs) := by
  induction xs generalizing l r p₀ with
  | nil=>exact m
  | cons z xs ih=>
    rcases z with ⟨i,j⟩
    exact ih (l:=l.wake (pool (q₀.key i)) r i) (r:=j) (wake m _)

theorem spread {z : RebuildLive.State F (Lex P)} {mk : k∈z.w.keys} {δ : Lex P}
    (m : ReadyAt l.desk.s p₀) :
    ReadyAt (l.openArm z k mk δ q₀ pool r p xs).desk.s
      (log p₀ (l.spread z k mk δ q₀ p xs.length).desk.s.g.block xs) := by
  apply cascade
  intro i si
  have active:=si
  rw [Log.splitRole] at active
  split at active
  · contradiction
  next ne=>
    rw [Log.splitKey,ite_eq_right ne]
    exact m i active

def setCmd := Double.putAt 19 (.reg .blocks) (.reg .ti)

theorem put {h : Mem b} (a : Const ρ) (blk : atReg ρ .blocks (k+1:Nat))
    (addr : atReg ρ .ti i) :
    ∃y,Exec h ρ setCmd y 59 ∧ Frame h y 8 19 ∧
      ∀j,Small b (j+1)→view y j=assign (view h) k i j := by
  refine ⟨_,.store (a.literal _ (by decide)) (a.literal _ (by decide)) (var_read blk) (var_read addr),
    Frame.id.put _ _,?_⟩
  intro j sj
  unfold view
  rw [read_put _ _ _ (a.space.down (by decide)) (a.space.down (by decide)) sj _ _ _ addr.fit]
  simp [assign]

#print axioms spread
#print axioms put
end Entry

end Tint
end WordRAM.Native.Low32.Chrono
