import BoardDoorClock
/-!
Only positive *proper* descendants of the releasing key matter in
its pre-clock partition. A mask changing on this block must be the
outer key itself. This also transports old slot traces and their
uniquely selected port at a simultaneous cap event.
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

variable {δ : Lex P}
local notation "Next" => (w.tick s.desk s.mark δ)
local notation "G" => (Books.wires (w.tick s.desk s.mark δ) (s.desk.bump δ))
def Cohort (h : Station sc u s w) (k : Nat) (key : Nat → Nat) :=
  ∀ j∈w.cs, j≠k → 0<w.q j → ∀ i∈h.board.w.panel, ∀ y∈h.board.w.panel,
    w.sets k i=true → w.sets k y=true → w.sets j i=true → w.sets j y=true → key i=key y

include h mk pay

theorem buried (mj : j∈w.cs) (diff : j≠k)
    (on : (A).g.block (w.link j).1=(A).g.block D) :
    (Next).q j=w.q j := by
  obtain ⟨z,mz,mask,_,fixed⟩ := h.ports.owner h.escrow.toNetwork (h.flag mk pay).1 δ
  have a := h.escrow.toNetwork.axes mk
  have yes : z=k := by
    apply (h.escrow.own z mz k mk).mp
    have x : w.sets z (w.link k).1 = w.sets k (w.link k).1 :=
      Bool.eq_iff_iff.mpr ((mask _ a.1).trans (h.tagAll mk pay a.1).symm)
    have y : w.sets z (w.link k).2 = w.sets k (w.link k).2 :=
      Bool.eq_iff_iff.mpr ((mask _ a.2).trans (h.tagAll mk pay a.2).symm)
    rw [x,y]; exact (h.escrow.own _ mk _ mk).mpr rfl
  exact fixed j mj (fun e=>diff (e.trans yes)) on

theorem PartsAfter (v : Door h k L) (z : Parts L T key pool (W)) :
    Parts L T key pool (G) := by
  refine ⟨z.root,z.occupied,?_⟩
  intro b mb
  rcases z.mark _ mb with simple|⟨S,⟨j,mj,pos,eq⟩,cut⟩
  · exact .inl simple
  obtain ⟨x,mx,c⟩ := z.occupied _ mb
  have on : w.sets j x=true := (Iff.of_eq (congrFun eq x)).mp ((cut x mx).mpr c)
  have top : j≠k := by
    intro same
    obtain ⟨mr,_,_⟩ := z.root _ mb
    have tr : w.sets j (pool b).stem=true := same.symm ▸ (v.reach _ mr).2
    exact ((cut _ mr).mp ((Iff.of_eq (congrFun eq _)).mpr tr)).2.2 rfl
  have axis := (h.escrow.atKey mj on).trans (v.locations mk pay mx).2.1
  have price : 0<(Next).q j := by rw [h.buried mk pay mj top axis];exact pos
  exact .inr ⟨S,⟨j,mj,price,eq⟩,cut⟩

variable [Std.IsLinearOrder P]
theorem Cohort.intact (next : Station sc u (s.shift δ) (Next))
    (same : l.desk=s.desk) (a : Cohort h k key) {q : Tiles}
    (keys : q.key=key) : Intact l next.board k q := by
  intro j mj diff nz i mi y my ii iy bi by0
  rw [same] at bi by0
  have axis := (h.escrow.atKey mj ii).trans bi
  have unchanged := h.buried (δ:=δ) mk pay mj diff axis
  have positive : 0<w.q j := by
    have nn := h.escrow.ledger.nonneg j mj
    change (Next).q j≠0 at nz
    rw [unchanged] at nz
    grind
  have blank := (h.escrow.marks _ _ (h.flag mk pay).1).2.2 j mj
  have inside : w.sets k i=true := (h.tagAll mk pay (h.rowOrder.mem_iff.mpr mi)).mpr
    ⟨bi,fun e=>Bool.false_ne_true (blank.symm.trans (e ▸ ii))⟩
  have inside' : w.sets k y=true := (h.tagAll mk pay (h.rowOrder.mem_iff.mpr my)).mpr
    ⟨by0,fun e=>Bool.false_ne_true (blank.symm.trans (e ▸ iy))⟩
  rw [keys]
  exact a j mj diff positive i mi y my inside inside' ii iy


local notation "Q" => (bookTiles L T Y key pool mate)
variable [OrderedAdd P]

theorem Cohort.inside (next : Station sc u (s.shift δ) (Next))
    (price : w.q k+w.q k=δ+δ) (a : Cohort h k key)
    (v : Door h k L) (z : Parts L T key pool (W))
    (read : Match (W) (stays L (· = Y)) mate) : Inside (Q) (G) next.board k Y := by
  have dv := v.clock mk pay next
  have word : ∀ S, (G).pos (fun i=>S i=true) → ParitySenderCuts.Odd S L := by
    rintro S ⟨j,mj,pos,eq⟩
    have same : S=w.sets j := by funext x;exact Bool.eq_iff_iff.mpr (Iff.of_eq (congrFun eq x))
    exact same.symm ▸ dv.odd j mj pos
  have post := h.PartsAfter (δ:=δ) mk pay v z
  have layout := post.layout v.nd v.gate v.terminal v.diff word (v.stored mk pay read)
  refine ⟨layout,rfl,rfl,dv.reach,fun _ _ e=>⟨e.1,e.2.symm⟩,?_⟩
  intro j mj i mi y my ii iy
  have geo := a.intact (q:=(Q)) h mk pay next (l:=init s.desk) rfl rfl
  by_cases off : (Next).q j=0
  · exact .inr off
  have diff : j≠k := fun eq=>off (eq.symm ▸ Books.zeroAt h.escrow.toNetwork mk pay price)
  exact .inl (geo j mj diff off _ (v.reach _ mi).1 _ (v.reach _ my).1 ii iy
    (v.locations mk pay mi).2.1 (v.locations mk pay my).2.1)

#print axioms PartsAfter
#print axioms Cohort.intact
#print axioms Cohort.inside
end PortChart.Exit.Station
