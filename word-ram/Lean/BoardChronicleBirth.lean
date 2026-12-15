import BoardChronicleInsert
import PortChartLatchNaming
import BoardEscortsFold
namespace PortChart.Exit.Chronicle
open Lean.Grind ParityCode ParityPrice ParityBud ParityConnectGate ParityPeelPass
  ForestLine.Executable
open Reopen Reopen.Gauge Reopen.Gauge.Heritage
open PortController (grand)
open FiveRoundsLedger (Family Fork below nodes kids)
open PortLedger (Forest Valid Record cuts FamilyDrop)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
variable {F P : Type} [IntModule P] [LE P] {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w v : Books P}
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {h : Harvest F P}
  {k l i j x y a b g : Nat} {L : List Nat} {f : Family} {d : Record} {label : Nat→Nat}
variable [Field F] [DecidableEq F] [DecidableLE P] [DecidableEq P]
  [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {D r t : Nat} {c : Cutout}
open PortPivot ParityLayout
open ForestLine.Executable (Cutout)
local notation "At" => s.desk.s.g.block
local notation "Gate" => s.desk.s.gate
local notation "Span" => c.keys s.desk.s.g.block
local notation "New" => w.folder s.desk c t b
local notation "K" => Desk.spare w.cs

def token (s:Frontline F P) (w:Books P) (label:Nat→Nat) (D:Nat) :=
  match s.mark D with
  | none => s.desk.s.gate D / 2
  | some d => label (Gauge.Names.key w d)

structure Birth (sc:Scalars P) (u:Input F P) (s:Frontline F P)
    (w:Books P) (c:Cutout) (t b r:Nat) : Prop where
  frame : Archive.Frame sc u s w
  plain : Exit.Plain u s.desk s.mark
  even : u.m%2=0
  stem : s.desk.s.before c=some r
  fresh : s.desk.shelf.Fresh (s.desk.tag c t b)
  unique : (c.keys s.desk.s.g.block).Nodup
  live : c.keys s.desk.s.g.block≠[]
  named : ∀ D d,s.mark D=some d →∃j∈w.cs,bud w j=d
  gate : ∀ D∈c.keys s.desk.s.g.block,
    s.desk.s.gate D∈s.desk.shelf.axes ∧ s.desk.s.g.block (s.desk.s.gate D)=D
  finder : ∀j∈w.cs,Gauge.Names.key w (bud w j)=j
  marked : ∀j,Child (w.folder s.desk c t b) j (Desk.spare w.cs) ↔
    j∈w.cs ∧ ∃D∈c.keys s.desk.s.g.block,s.mark D=some (bud w j)
  bare : ∀i,Gauge.Plain u (w.folder s.desk c t b) (Desk.spare w.cs) i ↔
    Ground u (w.folder s.desk c t b) (Desk.spare w.cs) i ∧
      s.mark (s.desk.s.g.block (2*i))=none

namespace Birth
variable (h₀:Birth sc u s w c t b r)
include h₀
theorem naked (m:D∈(Span)) (off:s.mark D=none) :
    let i := (Gate) D/2
    Gauge.Plain u (New) (K) i ∧ (At) (2*i)=D := by
  obtain ⟨axis,eq⟩:=h₀.gate D m
  obtain ⟨e,me,tiny⟩:=h₀.plain.tiny _ axis (eq.symm ▸ off)
  obtain ⟨j,rfl⟩:=PortPivot.aligned h₀.even e me
  have on:=(tiny _ axis).mp rfl
  change (Gate) D=2*j ∨ (Gate) D=2*j+1 at on
  have div:(Gate) D/2=j:=by omega
  have real:= (bothEnds me).1
  have ax:=Desk.realAxis (h₀.frame.table.part.subset real)
  have same:(At) (2*j)=D:=((tiny _ ax).mpr (.inl rfl)).trans eq
  dsimp only
  rw [div,h₀.bare]
  refine ⟨⟨⟨real,?_⟩,same.symm ▸ off⟩,same⟩
  rw [(w.pushNew h₀.stem h₀.fresh).2.1]
  exact decide_eq_true (.inr ⟨ax,same.symm ▸ m⟩)

theorem plainKey (n:Gauge.Plain u (New) (K) i) :
    (At) (2*i)∈(Span) ∧ s.mark ((At) (2*i))=none ∧
      (Gate) ((At) (2*i))/2=i := by
  obtain ⟨⟨real,on⟩,off⟩:=(h₀.bare _).mp n
  have ax:=Desk.realAxis (h₀.frame.table.part.subset real)
  rw [(w.pushNew h₀.stem h₀.fresh).2.1] at on
  have key:=((_root_.of_decide_eq_true on).resolve_left (Shelf.freed h₀.fresh ax).1).2
  obtain ⟨axis,eq⟩:=h₀.gate _ key
  obtain ⟨e,me,tiny⟩:=h₀.plain.tiny _ ax off
  obtain ⟨j,rfl⟩:=PortPivot.aligned h₀.even e me
  have a:=(tiny _ ax).mp rfl
  have z:=(tiny _ axis).mp eq
  change 2*i=2*j ∨ 2*i=2*j+1 at a
  change (Gate) ((At) (2*i))=2*j ∨ (Gate) ((At) (2*i))=2*j+1 at z
  exact ⟨key,off,by omega⟩

theorem index (D : Nat) (m:D∈(Span)) :
    Names u (New) label (K) (token s w label D) := by
  unfold token
  cases e:s.mark D with
  | none => exact .inl (h₀.naked m e).1
  | some d =>
    obtain ⟨j,mj,rfl⟩:=h₀.named _ _ e
    exact .inr ⟨j,(h₀.marked j).mpr ⟨mj,D,m,e⟩,congrArg label (h₀.finder _ mj).symm⟩

theorem exactSlots : i∈(Span).map (token s w label) ↔ Names u (New) label (K) i := by
  constructor
  · intro m
    obtain ⟨D,n,rfl⟩:=List.mem_map.mp m
    exact h₀.index D n
  rintro (p|⟨j,c,rfl⟩)
  · obtain ⟨m,z,h⟩:=h₀.plainKey p
    exact List.mem_map.mpr ⟨_,m,by rw [token,z];exact h⟩
  obtain ⟨mj,D,m,e⟩:=(h₀.marked _).mp c
  exact List.mem_map.mpr ⟨_,m,by simp only [token,e,h₀.finder _ mj]⟩
end Birth

#print axioms Birth.exactSlots
end PortChart.Exit.Chronicle
