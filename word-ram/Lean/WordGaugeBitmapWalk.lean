import WordGaugeGiftReturn
import PortBitmap
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
set_option maxRecDepth 7600
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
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


namespace Alumni
open Salary.Roster
open WordOrbit.Packed (previous back)
open PortBill (physical)
open Flat (atAxis baseBook fromAxis fromCut)
open Ingest (Same)
variable {c:Cursor sc u} {U:Harvest F P} {B H:File b} {L₀:Nat→Nat→Int} {K R₀ w₀:Nat}
variable {xs:List Nat}

open WordRAM.Native.Low32.Chrono.Tint.Archive (count size)
local notation "totalC" => WordRAM.Native.Low32.Chrono.Tint.Archive.count
local notation "totalT" => WordRAM.Native.Low32.Chrono.Tint.Archive.size
open Ingest (addr sw)
open WordRAM.FieldCPU.Gift (Charged Trail)
open Salary.Carry (turns)
namespace Flag
open PortEpoch.Physical.Sparse (hitCuts expand complete rearrange)
variable {name:Nat→Nat} {col:Bool} {l:Nat}


def axes (U:Harvest F P) (col:Bool):=if col then U.board.Y else U.board.X

theorem member (ok : U.Contact sc u) :
    U.board.X⊆U.front.desk.shelf.rows ∧ U.board.Y⊆U.front.desk.shelf.cols := by
  have ax : U.front.desk.shelf.rows.Perm U.board.beforeRows ∧
      U.front.desk.shelf.cols.Perm U.board.beforeCols :=
    ⟨(swapOrder U.front.desk.shelf.D U.walk).append_left _,
      (swapOrder U.front.desk.shelf.E U.walk).append_left _⟩
  constructor
  · intro i hi
    apply ax.1.symm.subset
    rcases List.mem_append.mp hi with on|on
    · exact List.mem_append_left _ (ok.annotation.labels.labels.old.mem_iff.mpr (List.mem_append_right _ on))
    exact List.mem_append_right _ (List.mem_append_right _ on)
  intro j hj
  apply ax.2.symm.subset
  rcases List.mem_append.mp hj with on|on
  · exact List.mem_append_left _ (ok.annotation.labels.labels.enter on)
  exact List.mem_append_right _ (List.mem_append_right _ on)

theorem oriented (ok:U.Contact sc u) (col:Bool) :
    i∈axes U col ↔ i∈U.walk ∧ Decode.side U.front i=col.toNat:=by
  have nd:= (Compact.Indexed.station ok.phase.base ok.phase.even).disjoint
  have p:= (List.nodup_append.mp nd).2.2
  have r (m:i∈U.board.X) : Decode.side U.front i=0:=ite_eq_left ((member ok).1 m)
  have l (m:i∈U.board.Y) : Decode.side U.front i=1:=
    ite_eq_right (fun h=>p i h i ((member ok).2 m) rfl)
  rw [ok.exact.2.2.1.mem_iff,List.mem_append]
  cases col
  · change i∈U.board.X ↔ _ ∧ _=0
    constructor
    · intro m;exact ⟨.inl m,r m⟩
    rintro ⟨m|m,g⟩
    · exact m
    have:=l m;omega
  change i∈U.board.Y ↔ _ ∧ _=1
  constructor
  · intro m;exact ⟨.inr m,l m⟩
  rintro ⟨m|m,g⟩
  · have:=r m;omega
  exact m

theorem pair (c:Cursor sc u) (m:j<totalC c):
    (∃z:Bool,prior c (side c j z)=i) ↔ ((src c).ledger.link (fromCut c j)).1=i ∨
      ((src c).ledger.link (fromCut c j)).2=i:=by
  have e:=WordOrbit.Packed.couple (WordRelative.Source.cycle c).1.restart m
  change (prior c (side c j false),prior c (side c j true))=
    if WordOrbit.Packed.flip (src c) (fromCut c j) then
      (((src c).ledger.link (fromCut c j)).2,((src c).ledger.link (fromCut c j)).1)
      else (src c).ledger.link (fromCut c j) at e
  rw [Bool.exists_bool]
  split at e <;>rw [Prod.ext_iff] at e <;>dsimp only at e
  · rw [e.1,e.2];exact or_comm
  rw [e.1,e.2]

theorem walk (c:Cursor sc u) :
    i∈(src c).walk ↔ (i<span u ∧ turns (src c) i=true) ∨
       ∃j<totalC c,baseRow c j≠0 ∧ ∃ z:Bool,prior c (side c j z)=i:=by
  have ok:(src c).Restart sc u (contactAt c).x.routes:=(WordRelative.Source.cycle c).1.restart
  have perm:=complete ok.contact ok.busy (rearrange ok.contact)
  have lr:=listAt ok.contact
  have real : i∈(src c).board.R++(src c).board.Z ↔ i<span u ∧ turns (src c) i=true:=by
    simp only [turns,decide_eq_true_eq]
    refine (and_iff_right_of_imp ?_).symm
    intro m
    rcases List.mem_append.mp m with h|h
    · exact lr.2.1 i (List.mem_filter.mp h).1
    exact lr.2.2 i (List.mem_filter.mp h).1
  rw [←perm.mem_iff,PortEpoch.Physical.Sparse.expand,List.mem_append,←real]
  refine or_congr Iff.rfl ?_
  simp only [List.mem_append,List.mem_map,hitCuts,List.mem_filter]
  have yes (j:Nat) : baseRow c j≠0 ↔ hits (src c) (fromCut c j)=true:=by
    unfold baseRow hint;cases hits (src c) (fromCut c j) <;>simp
  constructor
  · rintro (⟨k,⟨m,o⟩,g⟩|⟨k,⟨m,o⟩,g⟩)
    · obtain ⟨j,mj,rfl⟩:=Signals.allCuts c m
      exact ⟨j,mj,(yes j).mpr o,(pair c mj).mpr (.inl g)⟩
    obtain ⟨j,mj,rfl⟩:=Signals.allCuts c m
    exact ⟨j,mj,(yes j).mpr o,(pair c mj).mpr (.inr g)⟩
  rintro ⟨j,mj,o,g⟩
  have on:fromCut c j∈(src c).ledger.cs:=back ok mj
  rcases (pair c mj).mp g with h|h
  · exact .inl ⟨_,⟨on,(yes _).mp o⟩,h⟩
  exact .inr ⟨_,⟨on,(yes _).mp o⟩,h⟩
#print axioms walk

end Flag
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
