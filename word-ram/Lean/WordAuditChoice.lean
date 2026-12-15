import PortPeelLead
import PortChartRelease
import BoardPagePin
import WordAuditRead

/-! Projected declarations from PortOwnerFloor and PortDoorData through
PortDoorChoice. No shape or old physical run is taken as an axiom. -/
namespace PortOwnerView
open PortChart.Exit
open PortChart.Exit.Reopen (bud)
theorem direction (w : Books P) (j : Nat) :
    bud w j=(w.link j).1 ∨ bud w j=(w.link j).2 := by
  unfold bud
  split <;>simp

end PortOwnerView

namespace PortChart.Exit.Doorway
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
  RebuildGeometry RebuildLive RebuildRetire RebuildBorder RebuildGraftDual
  RebuildMachine BoardCalendar ParityBR ParitySenderCuts
open RebuildMove (bud tip)
open ForestLine (Touch)
open ParityNonzero BoardWalk Station
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [Std.IsLinearOrder P] [OrderedAdd P]
    {sc : Scalars P} {u : Input F P} {s : Frontline F P} {w : Books P}
    {i j k l g t r e N : Nat} {L rows cols : List Nat} {h : Station sc u s w}
    {q : Tiles} {G : Graph Nat}
open PortEpoch.Physical.Sparse (requestDoor lookup)
open PortController (grand)
open Reopen.Gauge.Heritage (Child)
open Chronicle (tileRequest)
open Reopen (H cabin)
variable [DecidableEq P] [LT P] [Std.LawfulOrderLT P]
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {δ : Lex P}
  {a : RoundState sc u s w routes storage} {l₀ : Log F P} {p₀ : Pocket F P}
  {u₀ d₀ : Nat}
local notation "TQ" => tileRequest u s w routes storage k
local notation "L₀" => requestDoor s w storage k
local notation "D₀" => w.stalk k
local notation "Y" => s.desk.s.entry (D₀)
local notation "T" => w.tip k
theorem slice (p : RoundInvariant sc u s w routes storage) (m : k∈w.cs)
    (pay : w.falling s.desk s.mark k=true) : Slice u s w k (L₀) := by
  have h:=p.mounted.st
  have marks : s.mark (s.desk.s.g.block (w.stalk k))=some (w.stalk k):=(h.flag m pay).1
  have plus : s.desk.s.g.role (w.stalk k)=.plus:=(h.flag m pay).2
  have prev:= (h.returning m pay).1
  have enter:=h.armed.ready.live.book.entrance plus prev
  have mb:= (congrArg s.mark enter.2).trans marks
  obtain ⟨m₀,eq₀⟩:=lookup (i:=Y) h.escrow.toNetwork h.ports mb
  have occKey:=p.prior.main.member (Y) (w.stalk k) (.inl enter.1) mb
    (h.entryDistinct plus prev) _ m₀ eq₀
  obtain ⟨vol,_,axis⟩:=p.prior.main.stored _ m₀ _ occKey
  have z : Slice u s w (PortEpoch.Physical.Sparse.locate s w (Y)) (indexWords s w storage (Y)) := Slice.ofVolume vol axis
  have eq : (L₀)=indexWords s w storage (Y) := (signedNotes.reversed marks _).1
  have id:=Slice.oneMark h m m₀ (PortOwnerView.direction w k)
    (show Slice.Mark w _ (w.stalk k) by have q:=PortOwnerView.direction w (PortEpoch.Physical.Sparse.locate s w (Y)); exact (Or.imp (fun e=>eq₀.trans e) (fun e=>eq₀.trans e) q))
  rw [←id] at z
  rw [eq]
  exact z

theorem layout (old:RoundState.Release a l₀ δ u₀ d₀ k p₀) (event:RoundState.Trigger a δ)
    (same:l₀.desk=s.desk) :
    Door a.mounted.st k (L₀) ∧ (TQ).Layout (w.wires s.desk) ∧
    Carriers a.mounted.st k := by
  have h:=a.mounted.st
  have mk:=old.mature.1
  have pay:=old.mature.2.1
  have stock:=a.mounted.stock
  have words:=(a.prior.main.read h.escrow.toNetwork h.ports).words
  obtain ⟨v,all⟩:=h.throughSigned mk pay stock.cab words
  have next:=h.advance event.closed event.timed event.pos
  obtain ⟨_,_,clean,cal⟩ := h.paidRefresh same stock.cab stock.vault stock.prior
    event.closed event.timed event.pos mk pay old.mature.2.2
  have paid:=h.paidStock next stock
  have newPlan : KeyPlan next.refreshed k (splitKey u w k) (splitPool u w k routes) :=
    next.refreshed.planActual (q:=(TQ)) (pool:=splitPool u w k routes) (xs:=[]) (p:=0)
      mk pay a.even routes clean cal paid.cab.top
  have plan:=h.originalPlan mk pay next newPlan
  have parts:=h.structuralParts mk pay v plan all.real all.saved stock.mass
  have word : ∀ S, (w.wires s.desk).pos (fun i=>S i=true) → ParitySenderCuts.Odd S (L₀) := by
    rintro S ⟨j,mj,pos,eq⟩
    have eq₁ : S=w.sets j := by funext x;exact Bool.eq_iff_iff.mpr (Iff.of_eq (congrFun eq x))
    exact eq₁.symm ▸ v.odd j mj pos
  have lay:=parts.layout v.nd v.gate v.terminal v.diff word v.mate
  refine ⟨v,lay,?_⟩
  intro i mi active ax
  have acts:=next.refreshed.carriers (q:=(TQ)) (pool:=splitPool u w k routes) (xs:=[]) (p:=0)
    mk pay a.even clean cal paid.cab.top
  rcases acts i mi active ax with flat|⟨j,n⟩
  · exact .inl ⟨flat.small,flat.keys,flat.bare⟩
  exact .inr ⟨j,n.key,n.owned,n.home,n.clear⟩

#print axioms slice
#print axioms layout
end PortChart.Exit.Doorway

/- Logical sites exposed by a release. -/
namespace PortChart.Exit.Doorway
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
  RebuildGeometry RebuildLive RebuildRetire RebuildBorder RebuildGraftDual
  RebuildMachine BoardCalendar ParityBR ParitySenderCuts
open RebuildMove (bud tip)
open ForestLine (Touch)
open ParityNonzero BoardWalk Station
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [Std.IsLinearOrder P] [OrderedAdd P]
    {sc : Scalars P} {u : Input F P} {s : Frontline F P} {w : Books P}
    {i j k l g t r e N : Nat} {L rows cols : List Nat} {h : Station sc u s w}
    {q : Tiles} {G : Graph Nat}
open PortEpoch.Physical.Sparse (requestDoor lookup)
open PortController (grand)
open Reopen.Gauge.Heritage (Child)
open Chronicle (tileRequest)
open Reopen (H cabin)
variable [DecidableEq P] [LT P] [Std.LawfulOrderLT P]
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {δ : Lex P}
  {a : RoundState sc u s w routes storage} {l₀ : Log F P} {p₀ : Pocket F P}
  {u₀ d₀ : Nat}
local notation "TQ" => tileRequest u s w routes storage k
local notation "L₀" => requestDoor s w storage k
local notation "D₀" => w.stalk k
local notation "Y" => s.desk.s.entry (D₀)
local notation "T" => w.tip k
open PortEpoch.Physical.Sparse (raw_iff)
open Reopen (cabin_iff)
structure Sites (a : RoundState sc u s w routes storage) (k : Nat) : Prop where
  mem : k∈w.cs
  pay : w.falling s.desk s.mark k=true
  door : Door a.mounted.st k (requestDoor s w storage k)
  lay : (tileRequest u s w routes storage k).Layout (w.wires s.desk)
  car : Carriers a.mounted.st k

theorem sites (old:RoundState.Release a l₀ δ u₀ d₀ k p₀) (event:RoundState.Trigger a δ)
    (same:l₀.desk=s.desk) : Sites a k :=
  let v:=layout old event same; ⟨old.mature.1,old.mature.2.1,v.1,v.2.1,v.2.2⟩

theorem realOfSmall {x y:Nat} (h : x/2<y) : x<2*y:=by omega

variable (c : Sites a k)
include c
theorem Sites.classify (m : i∈L₀) (nt : i≠T) :
    (PlainCase u w k i ∧ (TQ).key i=i/2) ∨
    ∃j,Child w j k ∧ cabin w j i=true ∧ (TQ).key i=grand u+j := by
  have h:=a.mounted.st
  obtain ⟨mi,on⟩:=c.door.reach i m
  rcases c.car i mi on nt with flat|⟨j,b⟩
  · exact .inl ⟨flat,flat.keys _ rfl⟩
  have y:=b.home _ b.owned
  have d:=h.splitCode c.mem a.even a.mounted.stock.cab.top c.car mi on nt
  rcases d with d|⟨l,d,e⟩
  · have small:=d.1
    rw [y.2.2] at small
    exact False.elim ((Nat.not_lt_of_ge (Nat.le_add_right (grand u) j)) small)
  have eq := Nat.add_left_cancel (e.symm.trans y.2.2)
  exact .inr ⟨j,eq ▸ d,b.owned,y.2.2⟩

theorem Sites.real (low : i<2*grand u) : i∈ends (graph u) := by
  exact _root_.of_decide_eq_true ((raw_iff a.even i).mpr low)

theorem Sites.under (m : i∈L₀) (nt : i≠T) (d : Child w j k) :
    (TQ).key i=grand u+j ↔ cabin w j i=true := by
  rcases c.classify m nt with ⟨flat,e⟩|⟨l,f,own,e⟩
  · have lo:=flat.small
    have off:=flat.bare j (a.mounted.st.escrow.unique.mem_erase_iff.mpr ⟨d.ne,d.key⟩)
    have no:=Slice.noMark a.mounted.st d.key (c.real (i:=i) (realOfSmall lo))
    constructor
    · intro eq
      exact False.elim ((Nat.not_lt_of_ge (Nat.le_add_right (grand u) j))
        (Eq.mp (congrArg (·<grand u) (e.symm.trans eq)) lo))
    intro on
    rcases cabin_iff.mp on with bad|eq
    · exact False.elim (Bool.false_ne_true (off.symm.trans bad))
    exact False.elim (no (Or.imp (fun z=>eq.trans z) (fun z=>eq.trans z)
      (PortOwnerView.direction w j)))
  constructor
  · intro key
    have id:=Nat.add_left_cancel (e.symm.trans key)
    exact id ▸ own
  intro on
  have v:=Slice.shell a.mounted.st a.mounted.stock.cab
  have eq:l=j:=by
    rcases v.comparable f.key d.key own on with x|x
    · exact ((f.direct _ d.key x d.below).resolve_right d.ne).symm
    exact (d.direct _ f.key x f.below).resolve_right f.ne
  exact eq ▸ e

theorem Sites.anchor (j : Nat) : (TQ).base (grand u+j)=w.stalk j := by
  change (splitPool u w k routes (grand u+j)).stem=_
  rw [splitPoolAt]

theorem Sites.slot (d : Child w j k) :
    (TQ).slot (grand u+j)=(L₀).filter (w.sets j) := by
  refine List.filter_congr ?_
  intro i mi
  change decide (piece (Station.splitKey u w k) (splitPool u w k routes) (T) (grand u+j) i)=_
  rw [Bool.eq_iff_iff,decide_eq_true_eq]
  change (i≠T ∧ (TQ).key i=grand u+j ∧ i≠(TQ).base (grand u+j)) ↔ _
  rw [c.anchor]
  constructor
  · rintro ⟨nt,e,ne⟩
    exact (cabin_iff.mp ((c.under mi nt d).mp e)).resolve_right ne
  intro on
  have h:=a.mounted.st
  have off : w.sets j (T)=false:=h.atTip c.mem c.pay (h.escrow.unique.mem_erase_iff.mpr ⟨d.ne,d.key⟩)
  have nt:i≠T:=fun e=>Bool.false_ne_true (off.symm.trans (e ▸ on))
  exact ⟨nt,(c.under mi nt d).mpr (cabin_iff.mpr (.inl on)),fun e=>
    Bool.false_ne_true ((h.escrow.toNetwork.stalk d.key).2.2.symm.trans (e ▸ on))⟩

#print axioms sites
#print axioms realOfSmall
#print axioms Sites.classify
#print axioms Sites.real
#print axioms Sites.under
#print axioms Sites.anchor
#print axioms Sites.slot
end PortChart.Exit.Doorway

namespace PortChart.Exit.Doorway
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
  RebuildGeometry RebuildLive RebuildRetire RebuildBorder RebuildGraftDual
  RebuildMachine BoardCalendar ParityBR ParitySenderCuts
open RebuildMove (bud tip)
open ForestLine (Touch)
open ParityNonzero BoardWalk Station
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [Std.IsLinearOrder P] [OrderedAdd P]
    {sc : Scalars P} {u : Input F P} {s : Frontline F P} {w : Books P}
    {i j k l g t r e N : Nat} {L rows cols : List Nat} {h : Station sc u s w}
    {q : Tiles} {G : Graph Nat}
open PortEpoch.Physical.Sparse (requestDoor lookup)
open PortController (grand)
open Reopen.Gauge.Heritage (Child)
open Chronicle (tileRequest)
open Reopen (H cabin)
variable [DecidableEq P] [LT P] [Std.LawfulOrderLT P]
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {δ : Lex P}
  {a : RoundState sc u s w routes storage} {l₀ : Log F P} {p₀ : Pocket F P}
  {u₀ d₀ : Nat}
local notation "TQ" => tileRequest u s w routes storage k
local notation "L₀" => requestDoor s w storage k
local notation "D₀" => w.stalk k
local notation "Y" => s.desk.s.entry (D₀)
local notation "T" => w.tip k
open PortEpoch.Physical.Sparse (raw_iff)
open Reopen (cabin_iff)
variable (c : Sites a k)
local notation "J" => (grand u+j)
local notation "W" => (w.tick s.desk s.mark δ)
local notation "N₀" => (PortBill.physical u.n)
local notation "sub" => (List.filter (w.sets j) (L₀))
theorem cutMatch (v : q.Layout G) (m : j∈q.units) :
    Match G (ParityBRUnique.holes (q.slot j) (q.port j)) q.mate := by
  refine ParityBR.strip v.matching (v.domain _ m) (v.cut _ m)
    (fun _ _ _ _ l r=>l.2.trans r.2.symm) (v.simple _ m) (v.odd _ m) ?_
  obtain ⟨m,e⟩:=v.point m
  by_cases p:q.port j=q.g
  · exact .inr ⟨m,p⟩
  exact .inl ⟨m,p,e.resolve_left p⟩

include c
theorem Sites.phase (d : Child w j k) (on : w.sets j i=true) :
    (W).p i=w.p i ∧ H (W) i - H (W) (w.tip j) = H w i - H w (w.tip j) := by
  have h:=a.mounted.st
  have net:=h.escrow.toNetwork
  have ports:=h.ports
  obtain ⟨r,owner⟩:=ports.cover j d.key
  have tag:= (congrArg s.mark (net.atKey d.key on).symm).trans owner
  have ne : i≠r:=fun e=>Bool.false_ne_true (((net.marks _ _ tag).2.2 _ d.key).symm.trans (e ▸ on))
  have y:=Reopen.Gauge.Stack.innerHeight ports net d.key owner on δ
  have z:=Reopen.Gauge.Stack.innerHeight ports net d.key owner (net.tipData d.key).2 δ
  constructor
  · change w.p i+velocity _ _ _ _=_
    simp only [velocity,tag,ite_eq_right ne]
    grind
  rw [y,z]
  grind

local notation "pt" => Tiles.port (TQ) (J)
theorem Sites.bill (d : Child w j k) (m : (J)∈(TQ).units) :
    H (W) (pt) - H (W) (w.tip j)=price (W).p (Slice.reals u w j (sub)) := by
  have h:=a.mounted.st
  have cab:=a.mounted.stock.cab
  have D:=Slice.docket h cab
  have v:=c.lay
  have slot:=c.slot d
  have mp:=(v.point m).1
  rw [slot] at mp
  have mm:=cutMatch v m
  rw [slot] at mm
  obtain ⟨mem,on⟩:=List.mem_filter.mp mp
  have page:=slice a.toRoundInvariant c.mem c.pay
  have seen:=page.descSeen h c.mem d.key d.below mem on
  have z:=page.subSlice h c.mem cab d.key seen
  have fee:=z.realFee h d.key D mp mm
  rw [←D.fromTip d.key] at fee
  rw [(c.phase (δ:=δ) d on).2]
  refine fee.trans ?_
  unfold ParityBud.price
  refine congrArg List.sum (List.map_congr_left ?_)
  intro i mi
  exact (c.phase (δ:=δ) d (List.mem_filter.mp (z.realCount h d.key mi)).2).1.symm

theorem Sites.candidate (d : Child w j k) (m : (J)∈(TQ).units)
    (off : w.sets j (Y)=false) : (pt)=w.tip j ∨ (pt)∈routes j := by
  obtain ⟨on,fly⟩:=c.lay.point m
  have live:=c.lay.domain _ m on
  have p:=c.slot d
  rw [p] at on
  have inJ:=(List.mem_filter.mp on).2
  have neq : (pt)≠(TQ).g:=by
    intro e
    have v:(pt)=Y:=e
    rw [v,off] at inJ;contradiction
  have mt:=c.lay.matching.maps _ ⟨live,neq⟩
  have out : w.sets j ((TQ).mate (pt))=false:=by
    apply Bool.eq_false_iff.mpr
    intro hit
    exact (fly.resolve_left neq) (p.symm ▸ List.mem_filter.mpr ⟨mt.1,hit⟩)
  exact Slice.outsideClass d.key (a.folios.stored j d.key) a.both inJ out
    (c.lay.matching.edge _ ⟨live,neq⟩).1

#print axioms cutMatch
#print axioms Sites.phase
#print axioms Sites.bill
#print axioms Sites.candidate
end PortChart.Exit.Doorway

namespace PortChart.Exit.Doorway
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
  RebuildGeometry RebuildLive RebuildRetire RebuildBorder RebuildGraftDual
  RebuildMachine BoardCalendar ParityBR ParitySenderCuts
open RebuildMove (bud tip)
open ForestLine (Touch)
open ParityNonzero BoardWalk Station
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [Std.IsLinearOrder P] [OrderedAdd P]
    {sc : Scalars P} {u : Input F P} {s : Frontline F P} {w : Books P}
    {i j k l g t r e N : Nat} {L rows cols : List Nat} {h : Station sc u s w}
    {q : Tiles} {G : Graph Nat}
open PortEpoch.Physical.Sparse (requestDoor lookup)
open PortController (grand)
open Reopen.Gauge.Heritage (Child)
open Chronicle (tileRequest)
open Reopen (H cabin)
variable [DecidableEq P] [LT P] [Std.LawfulOrderLT P]
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {δ : Lex P}
  {a : RoundState sc u s w routes storage} {l₀ : Log F P} {p₀ : Pocket F P}
  {u₀ d₀ : Nat}
local notation "TQ" => tileRequest u s w routes storage k
local notation "L₀" => requestDoor s w storage k
local notation "D₀" => w.stalk k
local notation "Y" => s.desk.s.entry (D₀)
local notation "T" => w.tip k
open PortEpoch.Physical.Sparse (raw_iff)
open Reopen (cabin_iff)
variable (c : Sites a k)
local notation "J" => (grand u+j)
local notation "W" => (w.tick s.desk s.mark δ)
local notation "N₀" => (PortBill.physical u.n)
local notation "sub" => (List.filter (w.sets j) (L₀))
local notation "pt" => Tiles.port (TQ) (J)

def opens (j t g i : Nat) (w : Books P) (L : List Nat) (routes : Nat→List Nat) :=
  if w.sets j g then i=g else w.sets j i=true ∧ (i=t ∨ i∈routes j) ∧
    H w i=H w t+price w.p L

include c
theorem Sites.selected (d : Child w j k) : (J)∈(TQ).units ↔ w.stalk j∈L₀ := by
  constructor
  · intro m
    have p:=(c.lay.anchor _ m).1
    rw [c.anchor] at p
    exact p
  intro live
  have diff : w.stalk j≠T:=by
    intro eq
    have hit:=Slice.oneMark a.mounted.st d.key c.mem
      (PortOwnerView.direction w j)
      (Or.imp (fun v=>eq.trans v) (fun v=>eq.trans v) (Slice.innerTip (w:=w) (j:=k)))
    exact d.ne hit
  have e:=(c.under live diff d).mpr (cabin_iff.mpr (.inr rfl))
  exact e ▸ c.lay.covered _ live diff

theorem Sites.choose (d : Child w j k) (m : (J)∈(TQ).units) :
    opens j (w.tip j) (Y) i (W) (Slice.reals u w j (sub)) routes ↔ i=(pt) := by
  have m₀:=c.slot d
  have atP:=(c.lay.point m).1
  rw [m₀] at atP
  have on:=(List.mem_filter.mp atP).2
  unfold opens
  change (if w.sets j (Y) then i=(Y) else w.sets j i=true ∧ _) ↔ _
  split
  next yes =>
    have slot:(Y)∈(TQ).slot (J):=by
      rw [m₀]
      exact List.mem_filter.mpr ⟨c.lay.gate,yes⟩
    exact Iff.of_eq (congrArg (i=·) (c.lay.sole m slot (.inl rfl)))
  next no =>
    have eq:=c.bill (δ:=δ) d m
    have off:=Bool.eq_false_iff.mpr no
    have ck:=c.candidate d m off
    constructor
    · rintro ⟨on',eligible,due⟩
      have one:=(c.phase (δ:=δ) d on).2
      have two:=(c.phase (δ:=δ) d on').2
      apply Slice.byHeight (Slice.docket a.mounted.st a.mounted.stock.cab) d.key
        (a.folios.stored j d.key) eligible ck
      grind only
    rintro rfl
    exact ⟨on,ck,by grind only⟩

#print axioms Sites.selected
#print axioms Sites.choose
end PortChart.Exit.Doorway
