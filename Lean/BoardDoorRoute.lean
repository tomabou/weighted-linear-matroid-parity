import BoardSlices
import BoardRawChild
/-!
The transported prerequisites are now on the old desk: physical labels
of the constituent supports, the port census and reversal of the word.
No matching, oddness, singularity test or path predicate is requested.
-/
namespace PortChart.Exit.Station
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
  RebuildGeometry RebuildLive RebuildRetire RebuildBorder RebuildGraftDual
  RebuildMachine BoardCalendar ParityBR ParitySenderCuts BoardWalk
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

def shelters (h : Station sc u s w) (key : Nat → Nat) :=
  ∀ j∈w.cs, 0<w.q j → ∀ i∈h.board.w.panel, ∀ y∈h.board.w.panel,
    w.sets j i=true → w.sets j y=true → key i=key y

def labeled (h : Station sc u s w) (k : Nat) (L : List Nat) (key : Nat→Nat)
    (pool : Nat→Roster) :=
  ∀ i∈L, piece key pool (tip h.board.w k) (key i) i →
    i=s.desk.s.entry (bud h.board.w k) ∨
      (∃ j∈L, (j=tip h.board.w k ∨ key j≠key i) ∧ Touch s.desk.shelf.M i j) →
    i∈(pool (key i)).ports

variable {h} (v : Door h k L)
local notation "Q" => (bookTiles L T Y key pool mate)
variable [Std.IsLinearOrder P]

theorem shelters.nonzero (a : shelters h key) (mj : j∈w.cs) (nz : w.q j ≠ 0)
    (mi : i∈h.board.w.panel) (mg : g∈h.board.w.panel) (ci : w.sets j i=true)
    (cg : w.sets j g=true) : key i=key g := by
  have pos := h.escrow.ledger.nonneg j mj
  exact a j mj (by grind) i mi g mg ci cg

theorem shelters.intact (a : shelters h key) : Intact l h.board k (Q) := by
  intro j mj _ nz i mi y my ii iy _ _
  exact a.nonzero mj nz mi my ii iy

include v
theorem Door.inside (z : Parts L T key pool (W)) (a : shelters h key)
    (read : Match (W) (stays L (· = Y)) mate) : Inside (Q) (W) h.board k Y := by
  have word : ∀ S, (W).pos (fun i=>S i=true) → ParitySenderCuts.Odd S L := by
    rintro S ⟨j,mj,pos,eq⟩
    have same : S=w.sets j := by funext x;exact Bool.eq_iff_iff.mpr (Iff.of_eq (congrFun eq x))
    exact same.symm ▸ v.odd j mj pos
  refine ⟨z.layout v.nd v.gate v.terminal v.diff word read,rfl,rfl,v.reach,?_,?_⟩
  · exact fun _ _ e => ⟨e.1,e.2.symm⟩
  intro j mj i mi y my ii iy
  by_cases nz : w.q j = 0
  · exact .inr nz
  exact .inl (a.nonzero mj nz (v.reach i mi).1 (v.reach y my).1 ii iy)

theorem Door.rigid : Rigid (Q) (W) h.board := by
  refine ⟨v.unique,fun _ _ x y => ⟨x,y.symm⟩,?_⟩
  rintro _ ⟨j,mj,pos,e⟩
  exact ⟨j,mj,fun zero => pos.2 (by change w.q j=0 at zero;rw [zero];exact Std.le_refl _),e⟩

omit v [Std.IsLinearOrder P] in
theorem named (label : labeled h k L key pool)
    (apart : ∀ l, cell L T key l → (pool l).stem ∉ (pool l).ports) :
    Faces (Q) h.board.M pool := by
  have valid : ∀ l∈boxes L T key pool, cell L T key l := by
    intro l hl
    obtain ⟨i,mi,k⟩ := List.mem_map.mp hl
    obtain ⟨p,q⟩ := List.mem_filter.mp mi
    exact ⟨i,p,(_root_.of_decide_eq_true q).1,k⟩
  refine ⟨fun _ _ => rfl,fun i mi => apart _ (valid _ mi),?_,?_⟩
  · intro l _ hit
    obtain ⟨m,p⟩ := sliced.mp hit
    change Y ∈ L at m
    change piece key pool T l Y at p
    have eq := p.2.1
    subst l
    exact label _ m p (.inl rfl)
  intro l _ i mi j mj h0 touch
  obtain ⟨mem,r⟩ := sliced.mp mi
  change piece key pool T l i at r
  have eq := r.2.1
  subst l
  exact label _ mem r (.inr ⟨j,mj,h0,touch⟩)

#print axioms Door.inside
#print axioms Door.rigid
#print axioms named
end PortChart.Exit.Station
