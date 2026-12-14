import PortSeatReady
import PortAliasChart
import PortChartGaugeGenerated
/-! Read the exact chronological selector trace from a re-entry replay; no guessed fresh masks. -/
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
def shine (w : Books P) (routes : Nat→List Nat) (vis : Nat→Bool) (k i : Nat) : Bool :=
  if w.sets k i then decide (i∈routes k) else vis i

def stencil (w : Books P) (routes : Nat→List Nat) (vis : Nat→Bool) (k : Nat) : Option Nat → Prop
  | none => True
  | some r => ∀i,w.sets k i=true → (i∈routes k ↔ i≠tip w k ∧ i≠r ∧ vis i=true)

def Script (w : Books P) (routes : Nat→List Nat) : (Nat→Bool) → List (Nat×Option Nat) → Prop
  | _,[] => True
  | v,(k,e)::ks => stencil w routes v k e ∧ Script w routes (shine w routes v k) ks

def alias (a b : Alias) (e : Nat×Option Nat) : Nat×Option Nat :=
  (b.put e.1,e.2.map a.put)

theorem aliased (a b : Alias) (m : Script w routes vis js) (keys : js.map Prod.fst ⊆ w.cs) :
    Script (ledger a b w) (paths a b routes) (fun i=>vis (a.get i)) (js.map (alias a b)) := by
  induction js generalizing vis with
  | nil => trivial
  | cons e js ih =>
    obtain ⟨k,v⟩:=e
    have mk : k∈w.cs:=keys (List.mem_cons.mpr (.inl rfl))
    have push : shine (ledger a b w) (paths a b routes) (fun i=>vis (a.get i)) (b.put k) =
        fun i=>shine w routes vis k (a.get i) := by
      funext i
      simp only [shine,paths,ledger,b.decode,a.inverse]
    rw [List.map_cons]
    change stencil _ _ _ (b.put k) (v.map a.put) ∧ Script _ _ (shine _ _ _ (b.put k)) _
    rw [push]
    refine ⟨?_,ih m.2 (fun _ l=>keys (List.mem_cons_of_mem _ l))⟩
    cases v with
    | none => trivial
    | some r =>
      intro i mi
      rw [←a.encode i] at mi ⊢
      have read := m.1 (a.get i)
      simp only [ledger,b.decode,a.decode] at mi
      rw [paths,b.decode,a.mem,PortChart.Exit.Compact.tip_eq a b mk]
      simpa only [ne_eq,a.put_eq,a.decode] using! read mi

variable [DecidableEq P]

def births (w : Books P) (f : Pick F) : Tray F → List Nat → List (Nat×Option Nat)
  | _,[] => []
  | g,k::ks => (k,f g k)::births w f (visit w f g k) ks

theorem keys (w : Books P) (f : Pick F) (g : Tray F) (xs : List Nat) :
    (births w f g xs).map Prod.fst=xs := by
  induction xs generalizing g with
  | nil => rfl
  | cons k ks ih => rw [births,List.map_cons,ih]

theorem visited (w : Books P) (f : Pick F) (g : Tray F) (k : Nat) :
    (visit w f g k).axes=g.axes := by
  unfold visit
  split
  · rfl
  split
  · exact (Gauge.runLayout g w _ _ _).axes
  rfl

theorem freshScript (vault : Vault sc u g w) (log : Log F) (f : Pick F)
    (size : log.tray.axes=g.axes) (unique : xs.Nodup) (sub : xs⊆w.cs) :
    Script w (write w f log xs).table log.visible (births w f log.tray xs) := by
  induction xs generalizing log with
  | nil => trivial
  | cons k ks ih =>
    have mk : k∈w.cs:=sub List.mem_cons_self
    let c:=record w f log k
    let z:=write w f c ks
    change stencil w z.table log.visible k (f log.tray k) ∧
      Script w z.table (shine w z.table log.visible k) (births w f c.tray ks)
    have eq : z.table k=listAt w f log k :=
      (Gauge.Heritage.retained w f c (List.nodup_cons.mp unique).1).trans (ite_eq_left rfl)
    have here : shine w z.table log.visible k=c.visible := by
      funext i
      change (if w.sets k i then decide (i∈z.table k) else log.visible i)=
        if w.sets k i then Gauge.Heritage.marker (listAt w f log k) i else log.visible i
      rw [eq]
      split
      · apply Bool.eq_iff_iff.mpr
        rw [decide_eq_true_eq,Gauge.Heritage.marked]
      rfl
    rw [here]
    refine ⟨?_,ih c ((visited w f log.tray k).trans size)
      (List.nodup_cons.mp unique).2 (fun _ m=>sub (List.mem_cons_of_mem _ m))⟩
    cases hj : f log.tray k with
    | none => trivial
    | some r =>
      intro i active
      have m : i∈log.tray.axes:=size ▸ vault.scope _ mk _ active
      rw [eq,listAt,hj]
      simp only [List.mem_filter,port,Bool.and_eq_true,decide_eq_true_eq,m,active,true_and,and_assoc]
#print axioms aliased
#print axioms keys
#print axioms visited
#print axioms freshScript

end PortSeat
