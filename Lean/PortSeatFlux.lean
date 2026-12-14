import PortSeatSheet
/-! Frame for an arbitrary sequence of card writes. Only the one pointer word per card is mutable. -/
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

structure Flux (x y : Ctrl F P) (N O U V B l : Nat) : Prop where
  keep : ∀j,j<10 ∨ 43<j → j<U ∨ U+N≤j → j<V ∨ V+N≤j → j<O ∨ O+N*l≤j →
    j<B ∨ B+7*l≤j ∨ (j-B)%7≠1 → y.index j=x.index j
  point : ∀i<l,y.index (B+7*i+1)=O+N*i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem Flux.next (a : Delta x y N O U V B) (b : Flux y z N (O+N) U V (B+7) l)
    (lo : 49≤O) (s : O+N+N*l≤U) (m : U+N≤V) (t : V+N≤B) :
    Flux x z N O U V B (l+1) := by
  refine ⟨?_,?_,b.field.trans a.field,b.val.trans a.val,b.res.trans a.res⟩
  · intro i e r₁ r₂ r₃ f
    rw [Nat.mul_succ] at r₃
    rw [b.keep _ e r₁ r₂ (by omega) (by omega),a.keep _ e r₁ r₂ (by omega) (by omega)]
  intro i e
  cases i with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero,b.keep _ (by omega) (by omega) (by omega) (by omega)
      (.inl (by omega)),a.point,Nat.mul_zero,Nat.add_zero]
  | succ i =>
    rw [Nat.mul_succ,show B+(7*i+7)=B+7+7*i by omega,b.point _ (by omega),Nat.mul_succ]
    omega

theorem Paper.raise (h : Paper x N L I U T B J A E w routes k pick) (s : L≤O) :
    Paper x N O I U T B J A E w routes k pick := by
  refine ⟨?_,h.key,h.top,h.donor,h.high,h.bit⟩
  have e:=h.source
  cases pick with
  | none => exact ⟨e.1,e.2.1,Nat.le_trans e.2.2.1 s,e.2.2.2⟩
  | some r => exact e

theorem Paper.face (h : Paper x (physical n) L I U T B J A E w routes k pick)
    (a : Delta x y (physical n) O U V B) (b : Flux y z (physical n) (O+physical n) U V (B+7) l)
    (lo : 49≤O) (s : O+physical n+physical n*l≤U)
    (m : U+physical n≤V) (t : V+physical n≤B) (size : B+7+7*l=E)
    (gap : R+281*physical n≤O)
    (on : ∀i<physical n,w.sets k i=true→y.index (O+i)=(decide (i∈routes k)).toNat) :
    Face n R z B w routes k := by
  have f:=Flux.next a b lo s m t
  have atCard (j : Nat) (e : 2≤j ∧ j<7) : z.index (B+j)=x.index (B+j) :=
    f.keep _ (by omega) (by omega) (by omega) (by rw [Nat.mul_succ];omega) (by omega)
  have ptr : z.index (B+1)=O := by
    simpa only [Nat.mul_zero,Nat.add_zero] using! f.point 0 (by omega)
  have bit:=h.high
  have key:=atCard 3 (by decide)
  refine ⟨by omega,(atCard 4 (by decide)).trans h.key,(atCard 6 (by decide)).trans h.donor,
    by omega,by omega,?_,?_⟩
  · intro i r
    rw [key,f.keep _ (by omega) (by omega) (by omega) (by rw [Nat.mul_succ];omega) (by omega),
      h.bit i r]
  intro i r e
  rw [ptr,b.keep _ (by omega) (by omega) (by omega) (by omega) (by omega),on i r e]

#print axioms Flux.next
#print axioms Paper.raise
#print axioms Paper.face

end PortSeat
