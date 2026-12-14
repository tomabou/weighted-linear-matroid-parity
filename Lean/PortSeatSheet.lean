import PortSeatDock
import PortSeatSettle
/-! A single seven-word route card, with precise footprint for the old support table, cumulative visibility and one retained stripe. -/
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
variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

structure Paper (x : Ctrl F P) (N O I U T B J A E : Nat) (w : Books P)
    (routes : Nat→List Nat) (k : Nat) (pick : Option Nat) : Prop where
  source : Source x N O I U T B J A w routes k pick
  key : x.index (B+4)=k
  top : x.index (B+5)=tip w k
  donor : x.index (B+6)=bud w k
  high : E≤x.index (B+3)
  bit : ∀i<N,x.index (x.index (B+3)+i)=(w.sets k i).toNat

structure Delta (x y : Ctrl F P) (N O U V B : Nat) : Prop where
  keep : ∀j,j<10 ∨ 43<j → j<U ∨ U+N≤j → j<V ∨ V+N≤j → j<O ∨ O+N≤j →
    j≠B+1 → y.index j=x.index j
  point : y.index (B+1)=O
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

def bindCard := develop ;;ₚ closeCard

theorem sheetRun (sc : Scalars P) (u : Input F P) (p : Pegs x N B J E A T U I V O)
    (b : Bounds N O U I V T B E A)
    (h : Paper x N O I U T B J A E w routes k pick)
    (on : ∀i<N,x.index (V+i)=(vis i).toNat) (a : stencil w routes vis k pick) :
    ∃y,Runs sc u bindCard x y (N*31+39) ∧ Delta x y N O U V B ∧
      Pegs y N (B+7) J E (advanceLog B J A) T U I V (O+N) ∧
      (∀i<N,y.index (V+i)=(shine w routes vis k i).toNat) ∧
      (∀i<N,w.sets k i=true → y.index (O+i)=(decide (i∈routes k)).toNat) := by
  obtain ⟨z,g,c,d,l,t⟩:=developRun sc u p b h.source h.top h.high h.bit on a
  obtain ⟨lo,g₁,g₂,g₃,g₄,g₅,g₆,g₇⟩:=b
  have prev:=p.next (y:=z) (fun _ m=>c.keep _ (by omega) (by omega) (by omega) (by omega))
  obtain ⟨y,r,s,p',w'⟩:=closeRun sc u prev (by omega) t
  refine ⟨y,g.seq r,⟨?_,w',s.field.trans c.field,s.val.trans c.val,s.res.trans c.res⟩,p',?_,?_⟩
  · intro j h₁ h₂ h₃ h₄ h₅
    rw [s.same _ (by omega) (by omega),c.keep _ (by omega) h₂ h₃ h₄]
  · intro i m;rw [s.same _ (by omega) (by omega),d _ m]
  intro i m e
  rw [s.same _ (by omega) (by omega),l _ m,shine,ite_eq_left e]

def Bundle (x : Ctrl F P) (N O I U T J E : Nat) (w : Books P) (routes : Nat→List Nat) :
    Nat → Nat → List (Nat×Option Nat) → Prop
  | _,_,[] => True
  | B,A,(k,r)::ks => Paper x N O I U T B J A E w routes k r ∧
      Bundle x N O I U T J E w routes (B+7) (advanceLog B J A) ks

theorem Bundle.move (h : Bundle x N O I U T J E w routes B A js)
    (r : T+2*N≤B)
    (size : B+7*js.length=E) (high : E≤A)
    (old : ∀j,49≤j→j<O→y.index j=x.index j)
    (map : ∀j,I≤j→j<I+N→y.index j=x.index j)
    (raw : ∀j,T≤j→j<T+N→y.index j=x.index j)
    (all : ∀j,B≤j→y.index j=x.index j) :
    Bundle y N O I U T J E w routes B A js := by
  induction js generalizing B A with
  | nil => trivial
  | cons p js ih =>
    obtain ⟨k,pick⟩:=p
    rw [List.length_cons] at size
    have z : B+7≤E:=by omega
    have next : E≤advanceLog B J A:=by unfold advanceLog;split <;>omega
    have key:=h.1
    have hi:=key.high
    refine ⟨⟨?_,(all _ (by omega)).trans key.key,(all _ (by omega)).trans key.top,
      (all _ (by omega)).trans key.donor,?_,?_⟩,
      ih h.2 (by omega) (by omega) next (fun _ t=>all _ (by omega))⟩
    · have src:=key.source
      cases pick with
      | none =>
        obtain ⟨u₁,u₂,u₃,u₄⟩:=src
        simp only [Source,all (B+1) (by omega)]
        refine ⟨u₁,u₂,u₃,?_⟩
        intro i t f
        obtain ⟨j,j₁,j₂,j₃⟩:=u₄ i t f
        exact ⟨j,j₁,(map _ (by omega) (by omega)).trans j₂,(old _ (by omega) (by omega)).trans j₃⟩
      | some r₀ =>
        obtain ⟨u₁,j,h₁,h₂,h₃⟩:=src
        exact ⟨u₁,j,h₁,(all _ (by omega)).trans h₂,(raw _ (by omega) (by omega)).trans h₃⟩
    · rw [all _ (by omega)];exact hi
    intro i t
    rw [all (B+3) (by omega),all _ (by omega),key.bit i t]
#print axioms sheetRun
#print axioms Bundle.move

end PortSeat
