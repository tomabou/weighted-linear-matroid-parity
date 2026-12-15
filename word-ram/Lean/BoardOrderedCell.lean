import BoardBasisDoor
/-!
On every completely unoccupied part the two labels are ordinary
paired endpoints. Hence all pieces are singletons. The proof does
not assume a child selected from either endpoint in advance.
-/
namespace PortChart.Exit.Station
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
  RebuildGeometry RebuildLive RebuildRetire RebuildBorder RebuildGraftDual
  RebuildMachine RebuildBorderShape RebuildRep BoardCalendar ParityBR ParitySenderCuts BoardWalk
open RebuildMove (bud tip)
open ForestLine (Touch)
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {s : Frontline F P} {w : Books P}
  {i j k g r e p t d : Nat} {l : Log F P} {a : Diary} {L : List Nat}
  (h : Station sc u s w) (mk : k∈w.cs) (pay : w.falling s.desk s.mark k = true)
local notation "D" => (bud h.board.w k)
local notation "T" => (tip h.board.w k)
local notation "A" => s.desk.s
local notation "Y" => (s.desk.s.entry D)
local notation "W" => (w.wires s.desk)
variable {key mate : Nat → Nat} {pool : Nat → Roster}
open PortController
variable {δ : Lex P} 
  (even : u.m%2=0) (routes : Nat→List Nat)
local notation "Next" => (w.tick s.desk s.mark δ)
local notation "Q" => (bookTiles L T Y key pool mate)
local notation "R" => (father s.desk D)
local notation "Prior" => (l.before (h.shiftBoard δ) δ)
local notation "Key" => (splitKey u w k)
local notation "Pack" => (splitPool u w k routes)
open RebuildGeometry (slot)

variable (v : Door h k L) (plan : KeyPlan h k key pool) (index : Nat)
  (cell0 : cell L (tip h.board.w k) key index)
include h mk pay

structure Row (L : List Nat) (t : Nat) (key : Nat→Nat) (pool : Nat→Roster)
    (G : ParityBR.Graph Nat) (b : Nat) : Prop where
  root : (pool b).stem ∈ L ∧ (pool b).stem≠t ∧ key (pool b).stem=b
  occupied : ∃ i∈L, piece key pool t b i
  mark : (∀ i∈L, piece key pool t b i → ∀ j∈L, piece key pool t b j → i=j) ∨
    ∃ S : Nat → Bool, G.pos (fun i=>S i=true) ∧ ∀ i∈L, S i=true ↔ piece key pool t b i

variable (full : ∀ e∈graph u,e.1∈L++[bud h.board.w k] ↔ e.2∈L++[bud h.board.w k])
  (visited : w.Visits (L++[bud h.board.w k])) (mass : Substantial s.desk s.mark w)
include v plan cell0

include full in
omit pay in
theorem realRow (free : occupied w k key index=false) :
    Row L T key pool (W) index := by
  obtain ⟨i,mi,nt,eq⟩ := cell0
  subst index
  obtain ⟨m,on⟩ := v.reach _ mi
  obtain ⟨z,mz,id,diff,both⟩ := plan.pair i m on nt free
  obtain ⟨lf,lt⟩ := h.realGate mk (i:=z.1) (ParityTight.ends_iff.mpr ⟨z,mz,.inl rfl⟩)
  obtain ⟨rf,rt⟩ := h.realGate mk (i:=z.2) (ParityTight.ends_iff.mpr ⟨z,mz,.inr rfl⟩)
  have linked : z.1∈L ↔ z.2∈L := by
    constructor
    · intro m
      exact (List.mem_append.mp ((full _ mz).mp (List.mem_append_left _ m))).resolve_right
        (fun eq=>rf (List.mem_singleton.mp eq))
    intro m
    exact (List.mem_append.mp ((full _ mz).mpr (List.mem_append_left _ m))).resolve_right
      (fun eq=>lf (List.mem_singleton.mp eq))
  have seen : z.1∈L := by
    rcases (both i).mp rfl with e|e
    · exact e ▸ mi
    exact linked.mpr (e ▸ mi)
  refine ⟨?_,⟨z.2,linked.mp seen,rt,(both _).mpr (.inr rfl),?_⟩,.inl ?_⟩
  · rw [id];exact ⟨seen,lt,(both _).mpr (.inl rfl)⟩
  · rw [id];exact diff.symm
  intro x _ hx y _ hy
  have eqx := ((both _).mp hx.2.1).resolve_left (fun n=>hx.2.2 (n.trans id.symm))
  have eqy := ((both _).mp hy.2.1).resolve_left (fun n=>hy.2.2 (n.trans id.symm))
  exact eqx.trans eqy.symm

#print axioms realRow
end PortChart.Exit.Station
