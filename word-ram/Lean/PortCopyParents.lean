import PortBirth
import PortTwinHarvest
import PortRawPath
/-! Only a touch of an existing parent authorizes the pair of extra
rank operations for its reserved copy. Here chronological external names
are injected into the final forest. Registering the parent makes no
phantom search: its list of local events is initially empty. -/
namespace PortCopyLedger
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortLedger (Record Valid Local history Outside UniqueIn names absorbed expanded created)
open PortTrace (slots rankSlot Schedule Ticket reservations)
open PortBill (lines physical)
open PortPrefix (Book Extends size Certified spent diff)
open PortPivotBook (held)
open PortTwin (ops Output)
open PortBirth (Grow)
open ParityPeelPass (Gate)
open ParityInstall (Tags)
open FiveStore (Store eval)
open FiveStoreBudget (run tick adds)
open TensorBlocks (Table)
set_option maxHeartbeats 1000000
set_option maxRecDepth 4200
set_option linter.unusedSectionVars false

variable {F P : Type} {u : Input F P} {t : Table} {x y : Ctrl F P}
    {N M A J E k i j n d g : Nat} {ps : List (Gate Nat)} {p : Gate Nat}
    {a : Tags Nat} {m : Nat→Nat} {s s₁ s₂ : Store F} {l : Nat}
    {v : Book F P} {z : Record}

def parent (i : Nat) : Local := ⟨i,[]⟩
def book (z : Record) (n : Nat) :=
  {z with inside:=((z.out.flatMap Outside.create).take n).map parent}

theorem idle (z : Record) (n : Nat) : (book z n).localEvents=[] := by
  unfold Record.localEvents history book
  apply List.flatMap_eq_nil_iff.mpr
  intro i h
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
  rfl

theorem same (none : z.inside=[]) : z.localEvents=[] := by
  rw [Record.localEvents,none,history,List.flatMap_nil]

theorem count (scope : n≤(z.out.flatMap Outside.create).length) :
    (book z n).inside.length=n := by
  simp only [book,List.length_map,List.length_take,Nat.min_eq_left scope]

theorem valid (good : Valid g z) (n : Nat) : Valid g (book z n) := by
  have empty (ys : List Nat) : UniqueIn [] ys := ⟨.nil,List.nil_subset _⟩
  refine ⟨good.initial,good.final,good.lines,good.survives,good.old,good.once,
    good.discovered,good.promoted,good.linked,?_,?_,good.firstUnits,?_,?_⟩
  · simp only [book,List.map_map,show Local.parent ∘ parent=id from rfl,List.map_id]
    exact ⟨List.Nodup.sublist (List.take_sublist n _) good.survives.1,
      (List.take_sublist n _).subset.trans good.survives.2⟩
  · intro p hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    trivial
  · rw [idle,List.flatMap_nil];exact empty _
  · rw [idle,List.flatMap_nil];exact List.nil_subset _

theorem numbers (none : z.inside=[]) (scope : n≤(z.out.flatMap Outside.create).length) :
    Grow z (book z n) ∧ created (book z n)=created z ∧ names g (book z n)=names g z+2*n := by
  have eq : created (book z n)=created z := by rw [created,created,idle,same none];rfl
  refine ⟨⟨rfl,by rw [same none,idle],?_,?_,?_,Nat.le_refl _⟩,eq,?_⟩
  · rw [absorbed,absorbed,expanded,expanded,idle,same none,none,count scope]
    simp [book]
  · simp only [expanded,none,book,List.length_nil];omega
  · rw [none,List.length_nil];exact Nat.zero_le _
  · rw [names,names,count scope,none,List.length_nil,eq]
    simp [book]

theorem lane (z : Record) (x : PortTrace.Exchange) :
    (3,i,j)∈reservations z x ↔ i<z.inside.length ∧ j<2 := by
  simp [reservations,PortBirth.slot]

theorem distinct (n : Nat) : (slots 3 n 2).Nodup :=
  List.Pairwise.map _ (fun _ _ ne e=>ne (Prod.mk.inj e).2)
    (FiveScan.distinct List.nodup_range List.nodup_range)

#print axioms valid
#print axioms numbers
#print axioms distinct
end PortCopyLedger
