import BoardGaugeSigns
/-!
An immediate normal child's old local node is already at exactly the
right price. Its only surviving ancestor before release is the parent
being retired. Hence both ends of its tag acquire the same signed
correction; every advertised site and every former exterior crossing is
identified by its actual physical label.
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

open Reopen.Gauge (Settled ancestorPay start place exposed)
open Reopen (H cabin headKey)
open ParityShieldPort (depth)
open ForestChain
open ForestLine (coeff)
variable {z x : Nat}


variable (settled : Backed sc u s w routes) (font : Typeface u s.desk)
  (dir : HeadCase u w k i j)
include h mk pay settled dir

theorem nestedWall (edge : Touch h.board.M i x)
    (far : x=T ∨ w.sets k x=false ∨ (Key) x≠(Key) i) :
    ((Pack) ((Key) i)).site i := by
  have idx := (dir.home i dir.owned).2.2
  rw [idx,splitPoolAt]
  rcases Reopen.cabin_iff.mp dir.owned with active|same
  · refine .inr ((h.keeps mk pay routes settled dir).2 i active ⟨x,?_,edge⟩)
    apply Bool.eq_false_iff.mpr
    intro own
    obtain ⟨on,nt,eq⟩ := dir.home x own
    exact far.elim nt (fun v=>v.elim (fun e=>Bool.false_ne_true (e.symm.trans on))
      (fun miss=>miss (eq.trans idx.symm)))
  exact .inl same

include font in
theorem nestedNode :
    InChild h.refreshed k (Key) ((Pack) ((Key) i)) ((Key) i) := by
  have idx := (dir.home i dir.owned).2.2
  rw [idx,splitPoolAt]
  have good := h.keeps mk pay routes settled dir
  have old := List.mem_of_mem_erase dir.key
  refine ⟨fun m=>Bool.false_ne_true ((h.escrow.stalk old).2.2.symm.trans
    (good.1.inner _ m)),good.1.occupied,?_,?_⟩
  · intro y my
    have own : cabin w j y=true := Reopen.cabin_iff.mpr
      (my.elim Or.inr (fun m=>Or.inl (good.1.inner _ m)))
    exact ⟨h.rowOrder.mem_iff.mp (h.unowned mk pay dir.key own).1,dir.home y own⟩
  change ∃ n : Node Nat (A).ls (fun y=>(A).Own ((A).g.block D) y ∧
      (Key) (2*y)=grand u+j), (∀y,n.live y ↔ y∈routes j) ∧ n.Normal (A).sign ∧
        n.Price sc (fun x=> H w x + w.q k) (-(H w (w.stalk j)+w.q k))
  rw [font.list,font.sign]
  have sub : ∀ y∈List.range (grand u),place w j y →
      (A).Own ((A).g.block D) y ∧ (Key) (2*y)=grand u+j := by
    intro y my loc
    obtain ⟨inside,_,eq⟩ := dir.home (2*y) (Reopen.cabin_iff.mpr (.inl loc))
    exact ⟨(font.owner _ my).trans (((h.tagAll mk pay
      (h.escrow.loc.scope _ mk _ inside)).mp inside).1),eq⟩
  obtain ⟨n,support,normal,price⟩ := good.1.node
  refine ⟨n.crop sub,support,fun y live=>(normal _ live).crop sub,?_⟩
  intro y my
  have was := price y my
  rw [Reopen.Gauge.start,h.correction mk dir] at was
  change ParityPriceRead.Enc sc ((H w y+w.q k)- -(H w (w.stalk j)+w.q k))
      (ParityRoute.code (n.tag y) (List.range (grand u)))
  rw [show (H w y+w.q k)- -(H w (w.stalk j)+w.q k) =
      H w y-(-H w (Reopen.bud w j)-(w.q k+w.q k)) by
        change (H w y+w.q k)- -(H w (w.stalk j)+w.q k) =
          H w y-(-H w (w.stalk j)-(w.q k+w.q k));grind only]
  exact was

#print axioms nestedWall
#print axioms nestedNode
end PortChart.Exit.Station
