import WordGaugeActive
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

open Ordinary
open WordBootAuxCPU (atPC inst leAt jumpAt)
open WordBootGate (captureAt save ownEnv captured)
open WordBootCursor (bump addAt bump_other bump_read write_other write_read)
open Pane (Directory key address)
open Probe (index)
namespace Decode
variable {f₀ D pc : Nat} {C : Codec F f₀} {I : InputROM b f₀}
  {σ τ υ : State b f₀} {H L : File b} {prog : List Code}
  {X : RollCode.Tape F} {name : Nat→Nat} {s : Frontline F P} {ct : Ctrl F P}

open Scan (Keep Valid load ptr done loadAt exitAt)

def side (s : Frontline F P) (i : Nat) := if i∈s.desk.shelf.rows then 0 else 1

def draw : Cmd := .loop .old Scan.fetch
  (.both (.store .gram (lit 8) (lit 12) (.reg .inner) (.reg .outer))
  (.both (.store .gram (lit 8) (lit 13) (.reg .outer) (.reg .inner))
    (.store .gram (lit 8) (lit 14) (.reg .outer) (.test (.reg .seen) .zero (lit 1)))))

def table (h : Mem b) (s : Frontline F P) (name : Nat→Nat) (i : Nat) :=
  put (put (put h .gram 8 12 (name i) i) .gram 8 13 i (name i)) .gram 8 14 i (side s i)

structure Data (h : Mem b) (s : Frontline F P) (name : Nat→Nat) (i : Nat) : Prop where
  inv : get h .gram 8 12 (name i)=i
  fwd : get h .gram 8 13 i=name i
  row : get h .gram 8 14 i=side s i

structure Pad (h out : Mem b) : Prop where
  gr : ∀x,Small b x→∀y,Small b y→x≠8 ∨ y<12 ∨ 14<y→∀z,get out .gram x y z=get h .gram x y z
  other : ∀a,a≠.gram→out a=h a

theorem Pad.put (a : Pad old h) (z : Nat) (t : Int) (m : 12≤j) (l : j≤14) :
    Pad old (WordRAM.put h .gram 8 j z t) := by
  have d : Frame h (WordRAM.put h .gram 8 j z t) 8 j := Frame.id.put _ _
  exact ⟨fun x sx y sy ne z=>(d.gr _ sx _ sy (by omega) z).trans (a.gr _ sx _ sy ne z),
    fun _ e=>(d.other _ e).trans (a.other _ e)⟩

theorem stage (c : Const ρ) (a : Present h N s.desk.shelf.axes) (mi : i<N)
    (oi : atReg ρ .outer i)
    (e : i∈s.desk.shelf.axes → atReg ρ .inner (name i) ∧ ((ρ .seen).val=0 ↔ i∈s.desk.shelf.rows)) :
    ∃q,Exec h ρ draw (if i∈s.desk.shelf.axes then table h s name i else h) q ∧ q≤195 := by
  have x := Eval.load (a:=.gram) (c.literal (h:=h) (8:Nat) (by decide))
    (c.literal (3:Nat) (by decide)) (var_read oi)
  rw [a i mi] at x
  split
  next m =>
    rw [ite_eq_left m] at x
    obtain ⟨u,y⟩:=e m
    let r:=bind ρ .old (0:Nat)
    have f : Const r:=⟨c.one,c.neg,c.space⟩
    have v : atReg r .inner (name i):=u
    have w : atReg r .outer i:=oi
    have sideAt (H : Mem b) : ∃q,Eval H r (.test (.reg .seen) .zero (lit 1)) (side s i) q ∧ q≤5:=by
      unfold side
      split
      next z =>
        have h : Eval H r (.reg .seen) 0 1:=var_read (y.mpr z)
        exact ⟨_,.yes h zero_read,by decide⟩
      next z =>
        have h : (r .seen).val≠0:=mt y.mp z
        exact ⟨_,.no (.reg _) h (f.literal _ (by decide)),by decide⟩
    obtain ⟨q,t,l⟩:=sideAt (put (put h .gram 8 12 (name i) i) .gram 8 13 i (name i))
    refine ⟨_,.loop (k:=1) x (.step .start small_zero
      (.both (.store (f.literal _ (by decide)) (f.literal _ (by decide)) (var_read v) (var_read w))
      (.both (.store (f.literal _ (by decide)) (f.literal _ (by decide)) (var_read w) (var_read v))
        (.store (f.literal _ (by decide)) (f.literal _ (by decide)) (var_read w) t)))),by omega⟩
  next m =>
    rw [ite_eq_right m] at x
    exact ⟨_,.loop (k:=0) x .start,by decide⟩

theorem fresh (sm : Small b 66) (si : Small b i) (sn : Small b (name i))
    (a : Pad old h) (s : Frontline F P) :
    Pad old (table h s name i) ∧ Data (table h s name i) s name i ∧
    ∀j, j≠i→name j≠name i→Small b j→Small b (name j)→Data h s name j→Data (table h s name i) s name j := by
  have se : Small b (side s i):=sm.down (by unfold side;split <;> decide)
  refine ⟨((a.put _ _ (by decide) (by decide)).put _ _ (by decide) (by decide)).put _ _
    (by decide) (by decide),?_,?_⟩
  · constructor <;> unfold table <;>
      rw [read_put _ _ _ (sm.down (by decide)) (sm.down (by decide)) (by assumption) _ _ _ (nat_fits se),
          read_put _ _ _ (sm.down (by decide)) (sm.down (by decide)) (by assumption) _ _ _ (nat_fits sn),
          read_put _ _ _ (sm.down (by decide)) (sm.down (by decide)) (by assumption) _ _ _ (nat_fits si)] <;> simp
  intro j ne ni sj sz da
  constructor <;> unfold table <;>
    rw [read_put _ _ _ (sm.down (by decide)) (sm.down (by decide)) (by assumption) _ _ _ (nat_fits se),
        read_put _ _ _ (sm.down (by decide)) (sm.down (by decide)) (by assumption) _ _ _ (nat_fits sn),
        read_put _ _ _ (sm.down (by decide)) (sm.down (by decide)) (by assumption) _ _ _ (nat_fits si)] <;>
    simp [ne,ni,da.inv,da.fwd,da.row]

#print axioms stage
#print axioms fresh
end Decode
end WordRAM.Native.Low32.Chrono
