import PortDoorSites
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
open PortOwnerView (Reveal)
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
