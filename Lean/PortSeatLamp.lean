import PortSeatTrace
/-! The actual route-bit rule. A retained card reads its old route through an inverse site pointer; a newly born card excludes its tip and the selected gate. -/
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

def saved := block [.get 43 36,.get 42 43]
def dimmed := block [.lit 42 0]
def light := equal 39 33 dimmed (equal 39 35 dimmed skip)
def lamp := fork (.le 41 40) skip (fork (.le 34 40) saved light)

def mode (x : Ctrl F P) : Option Nat → Prop
  | none => x.index 34=0
  | some r => x.index 34=1 ∧ x.index 35=r

theorem lightRun (sc : Scalars P) (u : Input F P)
    (idx : x.index 39=i) (r₀ : x.index 35=r) (tp : x.index 33=tip w k)
    (on : x.index 42=(vis i).toNat) (ms : w.sets k i=true)
    (a : stencil w routes vis k (some r)) :
    ∃y,Runs sc u light x y 9 ∧ Untouched x y 42 43 ∧
      y.index 42=(shine w routes vis k i).toNat := by
  have p : Runs sc u dimmed x (setI x 42 0) 1:=straight sc u x _
  have f : Untouched x (setI x 42 0) 42 43:=
    ⟨fun _ b=>set_ne _ _ (by omega),rfl,rfl,rfl⟩
  have eh : (i∈routes k ↔ i≠tip w k ∧ i≠r ∧ vis i=true):=a i ms
  by_cases b : i=tip w k
  · refine ⟨_,(Runs.eq (by rw [idx,tp,b]) p _).mono (by decide),f,?_⟩
    have no : i∉routes k :=fun m=>(eh.mp m).1 b
    rw [set_eq,shine,ite_eq_left ms,decide_eq_false no]
    rfl
  have ne : x.index 39≠x.index 33 := by rw [idx,tp];exact b
  by_cases c : i=r
  · refine ⟨_,(Runs.ne ne (Runs.eq (by rw [idx,r₀,c]) p _) _).mono (by decide),f,?_⟩
    have no : i∉routes k :=fun m=>(eh.mp m).2.1 c
    rw [set_eq,shine,ite_eq_left ms,decide_eq_false no]
    rfl
  have nd : x.index 39≠x.index 35 := by rw [idx,r₀];exact c
  refine ⟨x,(Runs.ne ne (Runs.ne nd (Runs.skip sc u x) _) _).mono (by decide),
    ⟨fun _ _=>rfl,rfl,rfl,rfl⟩,?_⟩
  rw [on,shine,ite_eq_left ms]
  apply congrArg Bool.toNat
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,eh]
  exact ⟨fun m=>⟨b,c,m⟩,fun m=>m.2.2⟩

theorem lampRun (sc : Scalars P) (u : Input F P)
    (idx : x.index 39=i) (tp : x.index 33=tip w k) (zero : x.index 40=0)
    (kind : mode x pick)
    (on : x.index 42=(vis i).toNat) (bit : x.index 41=(w.sets k i).toNat)
    (a : stencil w routes vis k pick)
    (reading : pick=none → w.sets k i=true →
      49≤x.index (x.index 36) ∧
      x.index (x.index (x.index 36))=(decide (i∈routes k)).toNat) :
    ∃y,Runs sc u lamp x y 13 ∧ Untouched x y 42 43 ∧
      y.index 42=(shine w routes vis k i).toNat := by
  cases b : w.sets k i with
  | false =>
    have h₁ : test x (.le 41 40):=by rw [test,bit,b,zero];decide
    refine ⟨x,(Runs.yes h₁ (Runs.skip sc u x) _).mono (by decide),
      ⟨fun _ _=>rfl,rfl,rfl,rfl⟩,?_⟩
    rw [shine,ite_eq_right (by rw [b];decide)];exact on
  | true =>
    have h₁ : ¬test x (.le 41 40):=by rw [test,bit,b,zero];decide
    cases pick with
    | none =>
      have flag : x.index 34=0:=kind
      have h₂ : test x (.le 34 40):=by rw [test,flag,zero];decide
      have p : Runs sc u saved x (after sc x [.get 43 36,.get 42 43]) 2:=straight sc u x _
      obtain ⟨lo,e⟩:=reading rfl b
      refine ⟨_,(Runs.no h₁ (Runs.yes h₂ p _) _).mono (by decide),
        ⟨fun _ l=>(set_ne _ _ (by omega)).trans (set_ne _ _ (by omega)),rfl,rfl,rfl⟩,?_⟩
      change (setI x 43 (x.index (x.index 36))).index (x.index (x.index 36))=_
      rw [set_ne _ _ (by omega),e,shine,ite_eq_left b]
    | some r =>
      have h₂ : ¬test x (.le 34 40):=by rw [test,kind.1,zero];decide
      obtain ⟨y,q,f,e⟩:=lightRun sc u idx kind.2 tp on b a
      exact ⟨y,(Runs.no h₁ (Runs.no h₂ q _) _).mono (by decide),f,e⟩
#print axioms lightRun
#print axioms lampRun

end PortSeat
