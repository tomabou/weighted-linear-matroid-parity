import WordGaugeBitmapKeep
import WordGaugeDeckTags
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

open WordBootAuxCPU (atPC)
open WordBootGate (save)
open WordRAM.FieldCPU.DonorScan.Deck (read Site Pad)
open WordRAM.FieldCPU.DonorScan.Deck.Bits (loader transfer Stable)
set_option maxHeartbeats 2000000
variable {d₀ M:Nat} {τ:Ordinary.State b f₀}
open WordRAM.FieldCPU.DonorScan.Deck.Issue (cmds len putIx Provides perform frame)
open WordRAM.FieldCPU.DonorScan.Deck (Ink compute)
open WordBootCursor (write write_read write_other)
open WordBootGate (ownEnv captureAt)
open StencilPort (header)
open PortChart (queueBase)
local notation "nodes" => ParityPriceDigits.count
open WordRAM.Native.Consult (Display lowerDisplay)
open StencilStartup (directory)
open StencilRelink (Buffer)
open RollCode (Tape pack)
open WordRAM.FieldCPU (state Start)
open WordRAM.FieldCPU.Arena (Shown liftTape)
variable {ctrl:Ctrl F P} {X:RollCode.Tape F} {S:FiveStore.Store F} {Z:File b}
   {front back:List Code} {logical:Bool} {fuel top:Nat}
open WordRAM.FieldCPU

open WordRAM.FieldCPU.DonorScan (stateIndex)
open WordRAM.FieldCPU.Gift.Restore (raiseDir)

namespace Fresh

def endpoint (c:Cursor sc u) (col:Bool) (j:Nat):=fromAxis c (side c j (!col))
def extra (c:Cursor sc u) (col:Bool):=if col then (src c).board.T else (src c).board.C
def projected (c:Cursor sc u) (col:Bool) (k:Nat):=if col then ((src c).board.active k).row
    else ((src c).board.active k).col

theorem endpointEq (hj:j<totalC c) (col:Bool):
    endpoint c col j=projected c col (fromCut c j):=by
  let U:=src c
  let k:=fromCut c j
  have a:U.Restart sc u (contactAt c).x.routes:=(WordRelative.Source.cycle c).1.restart
  have idx:=Compact.Indexed.station a.present.base a.present.even
  have mk:=idx.recoverCut hj
  have ⟨l,v⟩:=idx.links mk
  rw [(Compact.cut (reserve U.board)).encode] at l v
  have raw:(fromAxis c (span u+2*j),fromAxis c (span u+2*j+1))=twin U.board k:=by
    unfold fromAxis baseBook
    change ((Compact.axis (span u) (reserve U.board)).get _,
      (Compact.axis (span u) (reserve U.board)).get _)=_
    rw [←v,←l,(Compact.axis (span u) (reserve U.board)).decode,(Compact.axis (span u) (reserve U.board)).decode]
    rfl

  cases col
  · exact congrArg Prod.snd raw
  exact congrArg Prod.fst raw

theorem emitted (c:Cursor sc u) (col:Bool) :
    extra c col=(src c).board.new.map (projected c col):=by
  cases col <;> exact List.map_map

theorem cover (c:Cursor sc u) (col:Bool) (l:Nat):
    l∈extra c col ↔ ∃j<totalC c,baseRow c j≠0 ∧ endpoint c col j=l:=by
  rw [emitted,List.mem_map]
  constructor
  · rintro ⟨k,m,rfl⟩
    have ok:=(WordRelative.Source.cycle c).1.restart
    have own:k∈(reserve (src c).board).cs:=List.mem_reverse.mpr
      (List.mem_append.mpr (.inr m))
    have ix:=Compact.Indexed.station ok.present.base ok.present.even
    obtain ⟨j,mj,h⟩:∃j<totalC c,fromCut c j=k:=
      ⟨(Compact.cut (reserve (src c).board)).put k,ix.cutSmall.mpr own,
       (Compact.cut (reserve (src c).board)).decode k⟩
    rw [←h] at m ⊢
    exact ⟨j,mj,(born mj).mpr m,endpointEq mj col⟩
  rintro ⟨j,mj,on,rfl⟩
  exact ⟨_,(born mj).mp on,(endpointEq mj col).symm⟩

def usedFresh (c:Cursor sc u) (col:Bool) (l j:Nat):=
   decide (baseRow c j≠0) && decide (endpoint c col j=l)
def test (c:Cursor sc u) (col:Bool) (l j:Nat):=right c id col l j || usedFresh c col l j
def both (c:Cursor sc u) (col:Bool):=axes (src c) col ++ extra c col

theorem classify (c:Cursor sc u) (col:Bool) (l:Nat):
    l∈both c col ↔ (∃i<span u,left c id col l i=true) ∨ ∃j<totalC c,test c col l j=true:=by
  have e:=answer c id col l
  rw [List.map_id] at e
  rw [both,List.mem_append,e,cover]
  simp only [test,Bool.or_eq_true,usedFresh,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ((m|⟨j,n,h⟩)|⟨j,n,h⟩)
    · exact .inl m
    · exact .inr ⟨j,n,.inl h⟩
    exact .inr ⟨j,n,.inr h⟩
  rintro (m|⟨j,n,h|h⟩)
  · exact .inl (.inl m)
  · exact .inl (.inr ⟨j,n,h⟩)
  exact .inr ⟨j,n,h⟩

#print axioms classify
end Fresh

end Flag
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
