import PortSeatSpot
/-! Every painted compact stripe has the exact chronological membership semantics on its mask. -/
namespace PortSeat
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open ForestLine.Executable (Book Frontline Shelf Desk)
open PortChart.Replay (Untouched hop hopRun jumped)
open PortGauge.Form (Raw Patch fixed)
open PortGauge.Trim (rawMove Region)
open PortArm.Stack (Keep)
open PortRoster (Roster Layout Slot Encoded Shows)
set_option maxHeartbeats 1400000
set_option maxRecDepth 4800
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E H J K L M N R S T U V W X Y Z : Nat}
  {xs ys rs cs : List Nat} {f : Frontline F P} {a : Desk F P} {g : Shelf F}
  {p₀ : Region}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P}

open PortController (grand)
open PortChart.Exit (Books graph Vault)
open PortChart.Exit.Reopen (headKey bud tip cabin role marker desk stage)
open PortRecordStart (classAt xorWord)
open PortRole (Words bank)
open PortClockShift (code)
open PortScanArena (Arena mark)
open PortFreshBank (Space)
open PortArm (Directory slot owner)
open PortArm.Donor (Tagged)
open PortRoster.Stem (encode)
open ParityPrice (Lex)
variable {w : Books P} {routes : Nat→List Nat} {origin : Lex P}
open PortGauge.Reroll (takeWord takeWordRun)
open PortArm.Donor renaming bank → tagBank
open PortChart.Exit (Harvest)
open PortChart.Exit.Reopen
open PortChart.Exit.Reopen.Gauge (Pick Tray traverse visit)
open PortChart.Exit.Reopen.Gauge.Heritage (Log initialLog record listAt port write)
open PortChart.Exit.Compact (Alias paths ledger)
variable {a₀ b₀ : Alias} {f₀ : Pick F} {log₀ : Log F} {vis : Nat→Bool}
  {js : List (Nat × Option Nat)} {h : Harvest F P}
variable {pick : Option Nat} {O I : Nat}

def stripe := loop (.le 1 39) stroke

structure Slice (x y : Ctrl F P) (V O i : Nat) (f : Nat→Bool) : Prop where
  keep : ∀j,j<32 ∨ 43<j → j<V ∨ V+i≤j → j<O ∨ O+i≤j → y.index j=x.index j
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result
  flags : ∀j<i,y.index (V+j)=(f j).toNat
  list : ∀j<i,y.index (O+j)=(f j).toNat

theorem Slice.next {s : Nat→Bool} (a : Slice x y V O i s) (lo : 49≤O) (sep : O+i<V)
    (f : Stroke y z V O i) (b : z.index (V+i)=(s i).toNat) (c : z.index (O+i)=(s i).toNat) :
    Slice x z V O (i+1) s := by
  refine ⟨fun j l h₁ h₂=>(f.keep _ l (by omega) (by omega)).trans (a.keep _ l (by omega) (by omega)),
    f.field.trans a.field,f.val.trans a.val,f.res.trans a.res,?_,?_⟩
  · intro j hj
    by_cases e : j=i
    · subst j;exact b
    exact (f.keep _ (by omega) (by omega) (by omega)).trans (a.flags _ (by omega))
  intro j hj
  by_cases e : j=i
  · subst j;exact c
  exact (f.keep _ (by omega) (by omega) (by omega)).trans (a.list _ (by omega))

theorem Pen.keep (p : Pen x M I V O d i pick) (m : Untouched x y 41 43) : Pen y M I V O d i pick :=
  ⟨(m.same _ (by decide)).trans p.mark,(m.same _ (by decide)).trans p.tip,
    modeMove p.style (m.same _ (by decide)) (m.same _ (by decide)),(m.same _ (by decide)).trans p.atRaw,
    (m.same _ (by decide)).trans p.visible,(m.same _ (by decide)).trans p.target,
    (m.same _ (by decide)).trans p.cursor,(m.same _ (by decide)).trans p.zero⟩

theorem stripeRun (sc : Scalars P) (u : Input F P) (p : Pen x M I V O (tip w k) 0 pick)
    (dim : x.index 1=N) (lo : 49≤O) (sep : O+N≤I) (mid : I+N≤V) (top : V+N≤M)
    (on : ∀i<N,x.index (V+i)=(vis i).toNat)
    (bit : ∀i<N,x.index (M+i)=(w.sets k i).toNat)
    (a : stencil w routes vis k pick)
    (look : pick=none → ∀i<N,w.sets k i=true →
      O+N≤x.index (I+i) ∧ x.index (I+i)<V ∧ x.index (x.index (I+i))=(decide (i∈routes k)).toNat) :
    ∃y,Runs sc u stripe x y (N*24+1) ∧ Slice x y V O N (shine w routes vis k) ∧ y.index 38=O+N := by
  let Inv (i : Nat) (y : Ctrl F P) := Pen y M I V O (tip w k) i pick ∧ Slice x y V O i (shine w routes vis k)
  have init : Inv 0 x :=
    ⟨p,fun _ _ _ _=>rfl,rfl,rfl,rfl,fun _ h=>False.elim (by omega),fun _ h=>False.elim (by omega)⟩
  have step (i) (l : i<N) (y : Ctrl F P) (r : Inv i y) :
      ¬test y (.le 1 39) ∧ ∃z,Runs sc u stroke y z 22 ∧ Inv (i+1) z := by
    have live := (r.2.keep (V+i) (by omega) (by omega) (by omega)).trans (on i l)
    have mask := (r.2.keep (M+i) (by omega) (by omega) (by omega)).trans (bit i l)
    have access (e : pick=none) (s : w.sets k i=true) :
        49≤y.index (I+i) ∧ y.index (y.index (I+i))=(decide (i∈routes k)).toNat := by
      obtain ⟨o,h₁,h₂⟩:=look e _ l s
      rw [r.2.keep (I+i) (by omega) (by omega) (by omega),r.2.keep _ (by omega) (by omega) (by omega)]
      exact ⟨by omega,h₂⟩
    obtain ⟨z,t,c,b⟩:=readRun sc u r.1 (by omega) (by omega) live mask a access
    obtain ⟨v,d,s,k₁,m₁,m₂⟩:=drawRun sc u (r.1.keep c) lo (by omega)
    have joined : Stroke y v V O i :=
      ⟨fun j j₁ j₂ j₃=>(s.keep _ j₁ j₂ j₃).trans (c.same _ (by omega)),
        s.field.trans c.field,s.val.trans c.val,s.res.trans c.res⟩
    refine ⟨?_,v,t.seq d,k₁,r.2.next lo (by omega) joined (m₁.trans b) (m₂.trans b)⟩
    rw [test,r.1.cursor,r.2.keep _ (by omega) (by omega) (by omega),dim];omega
  have done (y) (r : Inv N y) : test y (.le 1 39) := by
    rw [test,r.1.cursor,r.2.keep _ (by omega) (by omega) (by omega),dim];exact Nat.le_refl _
  obtain ⟨y,t,r⟩:=iterate Inv init step done
  exact ⟨y,t,r.2,r.1.target⟩
#print axioms Slice.next
#print axioms Pen.keep
#print axioms stripeRun

end PortSeat
