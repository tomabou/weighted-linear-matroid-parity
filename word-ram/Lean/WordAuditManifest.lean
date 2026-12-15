import WordGaugePeel
import WordAuditFacade
namespace WordAudit.Pairs
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open PortEpoch.Physical.Sparse (bitReal doorBits)
open WordAudit.Foreign.Weave (response)
open WordAudit.Foreign.Notify (entry)
open WordOrbit.Address (axes)
open WordRAM WordRAM.Native WordRAM.Native.Low32
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {bill : Bill} {D E : Record}
  {b k d i j l N:Nat} {name:Nat→Nat} {M h:Mem b} {t:WordAudit.Tick F P} {δ:ParityPrice.Lex P}
local notation "Q" => (qtile u x k)

open BoardWalk
open Doorway.Resident (Panel)
variable {q:Tiles} {s:Frontline F P} {E₀:Nat→Prop} {w:Int}

/-- The row/column code in physical-address order; unused cells must be zero. -/
def mark (s:Frontline F P) (i:Nat):Int:=if i∈s.desk.shelf.rows then 1 else 2

structure Flags (h:Mem b) (N:Nat) (s:Frontline F P) (name:Nat→Nat) (E:Nat→Prop) : Prop where
  property:∀p<N,∀v:Int,v≠0→
    (get h .gram 8 26 p=v ↔ ∃i∈s.desk.shelf.axes,name i=p ∧ E i ∧ mark s i=v)

def visible (q:Tiles) (i:Nat):Prop:=i∈q.ports ∧ i≠q.g
def pick (h:Mem b) (N:Nat) (v:Int):=(List.range N).filter fun i=>decide (get h .gram 8 26 i=v)
def source (h:Mem b) (p:Nat):=(get h .gram 8 12 p).toNat

theorem picked : i∈pick h N w ↔ i<N ∧ get h .gram 8 26 i=w:=by
  simp [pick]

theorem lifted {l:List Nat} (f:Nat→Nat) (nd:(l.map f).Nodup) :l.Nodup:=by
  induction l with
  | nil =>exact List.nodup_nil
  | cons i l ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    exact List.nodup_cons.mpr ⟨fun hi=>nd.1 (List.mem_map_of_mem hi),ih nd.2⟩

theorem ordering (rows:Flags h N s name (visible q))
    (live:∀i∈q.ports,i∈s.desk.shelf.axes)
    (cap:∀i∈s.desk.shelf.axes,name i<N)
    (decode:∀i∈s.desk.shelf.axes,Chrono.Decode.Data h s name i) :
    ∃R C,Panel q s.desk.shelf R C ∧ R.map name=pick h N 1 ∧ C.map name=pick h N 2 ∧
      (R++C).length≤N:=by
  have inv (i:Nat) (mi:i∈s.desk.shelf.axes):source h (name i)=i:=by
    rw [source,(decode i mi).inv]
    simp
  let xs:=pick h N 1
  let ys:=pick h N 2
  have toName (w:Int) (nz:w≠0):((pick h N w).map (source h)).map name=pick h N w:=by
    rw [List.map_map]
    refine Eq.trans (List.map_congr_left ?_) (List.map_id (l:=pick h N w))
    intro p mp
    obtain ⟨lt,eq⟩:=picked.mp mp
    obtain ⟨i,mi,rfl,_,_⟩:=(rows.property p lt w nz).mp eq
    exact congrArg name (inv _ mi)
  have membership (w:Int) (nz:w≠0) (i:Nat):i∈(pick h N w).map (source h) ↔
      visible q i ∧ mark s i=w:=by
    constructor
    · intro mi
      obtain ⟨p,mp,rfl⟩:=List.mem_map.mp mi
      obtain ⟨lt,eq⟩:=picked.mp mp
      obtain ⟨i,ok,rfl,vis,on⟩:=(rows.property p lt w nz).mp eq
      rw [inv _ ok]
      exact ⟨vis,on⟩
    rintro ⟨vis,on⟩
    have mi:=live _ vis.1
    exact List.mem_map.mpr ⟨name i,picked.mpr ⟨cap _ mi,(rows.property _ (cap _ mi) w nz).mpr
      ⟨i,mi,rfl,vis,on⟩⟩,inv i mi⟩
  have nd:(xs++ys).Nodup:=by
    refine List.nodup_append.mpr ⟨List.nodup_range.filter _,List.nodup_range.filter _,?_⟩
    rintro p mp _ my rfl
    have:= (picked.mp mp).2
    have:= (picked.mp my).2
    omega
  have back:((xs.map (source h) ++ ys.map (source h)).map name)=xs++ys:=by
    rw [List.map_append,toName _ (by decide: (1:Int)≠0),toName _ (by decide:(2:Int)≠0)]
  have len:(xs++ys).length≤N:=by
    rw [←List.length_range (n:=N)]
    exact nd.length_le_of_subset (List.append_subset.mpr
      ⟨fun _ m=>(List.mem_filter.mp m).1,fun _ m=>(List.mem_filter.mp m).1⟩)
  refine ⟨_,_,⟨lifted name (back.symm ▸ nd),?_,?_,?_⟩,toName _ (by decide),toName _ (by decide),?_⟩
  · intro i mi
    have z:=(membership 1 (by decide) i).mp mi
    unfold mark at z
    split at z
    · assumption
    omega
  · intro i mi
    have z:=(membership 2 (by decide) i).mp mi
    have on:=List.mem_append.mp (live _ z.1.1)
    unfold mark at z
    split at z
    · omega
    exact on.resolve_left (by assumption)
  · intro i
    rw [List.mem_append,membership 1 (by decide),membership 2 (by decide)]
    change _ ↔ visible q i
    unfold mark
    split <;> simp
  rw [←List.length_map (f:=name),back]
  exact len

#print axioms ordering
end WordAudit.Pairs
