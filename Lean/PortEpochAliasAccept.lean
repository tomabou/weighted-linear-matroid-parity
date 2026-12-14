import PortEpochMaterial
import PortEpochAliasWord
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Literal contact reader for a signed alias directory. -/
namespace PortEpoch.Physical.Reader
open Lean.Grind ParityCode ParityPrice ParityMachine
open PortChart hiding physical
open PortBill (physical)
open PeelArray (Block)
open PortChart.Exit (Harvest)
open ParityBud (ends)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P}
  {i j k r N n A B T R g q p : Nat} {L M : List Nat}

open PortChart.Replay (hop)
open PortController (grand)
open ForestLine.Executable (Desk)
open PortEpoch.Physical.Sparse
open PortArm (slot owner pointer Directory)
variable {a : Desk F P}

open PortChart.Exit (Books)
variable {w : Books P} {S U V J : Nat} {lst ks : List Nat}

open PortGauge.Trim.Yard.Files (Home rootCell links)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortScanArena (Arena mark)
open PortRefresh (Plan)
open PortScrub (atStep atRun Step)
open StencilPort (header)
open PortFreshBank (Space)
open PortChart.Replay (Untouched)
open PortRoster (Roster)
open ParityPriceDigits (count)
variable {h : Harvest F P} {t : TensorBlocks.Table} {rr : Roster}
  {f past : Nat→Nat} {s : FiveStore.Store F} {routes : Nat→List Nat} {storage : Nat→Nat→List Nat}

open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files.Repair (Authority)
open PortGauge.Trim.Yard.Files (priceAt masks)
open PortGauge.Reroll (control)


open PortChart.Exit (Library signedNotes indexWords)
open PortOwnerView (View)
variable {d₀ : Desk F P} {ds : Nat→Option Nat}

structure AcceptX (t : TensorBlocks.Table) (sc : Scalars P) (u : Input F P) (R : Nat) (x : Ctrl F P)
    (h : Harvest F P) (s : FiveStore.Store F) (rr : Roster)
    (routes : Nat→List Nat) (f past : Nat→Nat) (d₀ : Desk F P) (ds : Nat→Option Nat) : Prop where
  contact : h.Contact sc u
  busy : h.Busy u
  archive : ∃ storage : Nat→Nat→List Nat,Library u h.front h.ledger routes storage ∧
    h.diary=signedNotes h.front.desk h.front.mark (indexWords h.front h.ledger storage)
  view : View h.front.desk d₀ h.front.mark ds
  ready : PortGauge.Trim.Yard.Files.Repair.Ready t u R x s rr h.ledger d₀ ds f past
  hooks : PortSeat.Hooks x u.n R h.ledger routes
  loc : PortSeat.Locator x u.n R
  win : (x.index 106,x.index 107)=(h.v,h.z)

structure MadeX (t : TensorBlocks.Table) (u : Input F P) (R : Nat) (x y : Ctrl F P)
    (h : Harvest F P) (s : FiveStore.Store F) (rr : Roster)
    (routes : Nat→List Nat) (f past : Nat→Nat) (d₀ : Desk F P) (ds : Nat→Option Nat) : Prop where
  view : View h.front.desk d₀ h.front.mark ds
  ready : PortGauge.Trim.Yard.Files.Repair.Ready t u R y s rr h.ledger d₀ ds f past
  hooks : PortSeat.Hooks y u.n R h.ledger routes
  loc : PortSeat.Locator y u.n R
  old : y.index (control t u.n+15)=R+282*physical u.n
  ptr : y.index (control t u.n+16)=PortStrips.base u.n R
  selected : ∃ L,L.Perm h.walk ∧ Block y.index (queueBase t u) L ∧ y.index 22=L.length
  frame : Frame t u x y



theorem gateVia (h₀ : AcceptX t sc u R x h s rr routes f past d₀ ds) (e : Clean x y)
    (s0 : Live t u R (vault u.n R) h.ledger.cs.length y) :
    PortXGate u h d₀ y (physical u.n) (mark u.n R) (queueBase t u) := by
  have v:=h₀.ready.plan
  have a:=h₀.ready.bank
  obtain ⟨pos,fit,lo,le⟩:=extentBound v.space v.arena
  have age:=a.space.upper
  have top : queueBase t u+physical u.n≤mark u.n R:=by unfold mark;omega
  have press : 128≤mark u.n R:=by omega
  constructor
  · refine ⟨v.space.even,pos,fit,top,lo,s0.zero,s0.price,s0.marks,s0.cnt,s0.twice,
      v.dir.copy (fun j h _=>e.same _ (by omega)),v.bound,?_⟩
    intro i m
    rw [e.vals]
    exact congrArg Lex.aux (v.prices i m)
  · exact (e.same 106 (by decide)).trans (congrArg Prod.fst h₀.win)
  · exact (e.same 107 (by decide)).trans (congrArg Prod.snd h₀.win)
  · exact s0.count0
  · exact s0.first
  · exact s0.dim
  · exact s0.mask
  · exact s0.finish
  · intro i hi
    let k:=h.ledger.cs.reverse[i]
    have m : k∈h.ledger.cs:=List.mem_reverse.mp (List.getElem_mem _)
    obtain ⟨b,_,c,_⟩:=a.interval m
    have d:=a.data k m
    have ptr:=a.address i hi
    rw [s0.cards]
    refine ⟨by omega,_,_,by exact Nat.le_trans (by omega) b,by exact Nat.le_trans (by omega) c,?_,
      (e.same _ (by omega)).trans d.first,(e.same _ (by omega)).trans d.second,
      (e.same _ (by omega)).trans d.mask,fun j l=>(e.same _ (by omega)).trans (d.bits j l)⟩
    exact (e.same _ (by omega)).trans ptr.price
  · rw [s0.endAt,s0.cards,List.length_reverse]
  · exact a.short

theorem selectVia (h₀ : AcceptX t sc u R x h s rr routes f past d₀ ds) :
    ∃ y, Runs sc u (select t) x y (1200*(physical u.n*physical u.n)) ∧
      Written x y (queueBase t u) (physical u.n) (output sc u h) ∧
      (output sc u h).Perm h.walk := by
  have v:=h₀.ready.plan
  obtain ⟨p,_,_,_⟩:=extentBound v.space v.arena
  obtain ⟨z,r,c,d⟩:=locateRun sc v.space v.arena v.size h₀.ready.reg
  have gate:=gateVia h₀ c d
  obtain ⟨storage,lib,writable⟩:=h₀.archive
  have o:=derive h₀.contact h₀.busy lib writable (by rw [←h₀.view.shelf];exact v.bound)
  obtain ⟨y,s,q⟩:=readerVia h₀.contact h₀.view gate o
  refine ⟨_,(r.seq s).mono ?_,⟨⟨?_,?_⟩,q.data,q.len⟩,o.order⟩
  · have m:=Nat.le_mul_of_pos_left (physical u.n) p
    omega
  · exact (show Same x z from ⟨c.field,c.res,fun _ _=>congrFun c.vals _⟩).trans q.toSame
  exact fun j m b=>(q.same j m b).trans (c.same _ m)


theorem runVia (h₀ : AcceptX t sc u R x h s rr routes f past d₀ ds) :
    ∃ y, Runs sc u (readWalk t) x y (3000*(physical u.n*physical u.n)) ∧
      MadeX t u R x y h s rr routes f past d₀ ds := by
  have a:=h₀.ready.plan
  have d:=zone a
  obtain ⟨v,r,m⟩:=PortShadow.stampRun sc a.space a.arena a.size
  have k : Frame t u x v :=
    ⟨⟨m.field,m.res,fun i _=>congrFun m.val i⟩,fun i b _ e g=>m.index _ (by omega) e g⟩
  have next : AcceptX t sc u R v h s rr routes f past d₀ ds :=
    ⟨h₀.contact,h₀.busy,h₀.archive,h₀.view,k.ready h₀.ready,k.hooks d h₀.hooks,k.loc d h₀.loc,
      (k.win d).trans h₀.win⟩
  obtain ⟨y,t₁,w,order⟩:=selectVia next
  have c : Frame t u x y :=
    ⟨k.toSame.trans w.toSame,fun i a b p q=>(w.same i a b).trans (k.same i a b p q)⟩
  have l:=d.large;have e:=d.roster;have p:=d.pool;have hi:=d.page
  refine ⟨_,(r.seq t₁).mono ?_,h₀.view,c.ready h₀.ready,c.hooks d h₀.hooks,c.loc d h₀.loc,
    (w.same _ (by omega) (by omega)).trans m.old,
    (w.same _ (by omega) (by omega)).trans m.order,
    ⟨_,order,w.data,w.len⟩,c⟩
  have n:=(extentBound a.space a.arena).1
  have big:=Nat.le_mul_of_pos_left (physical u.n) n
  omega


#print axioms runVia
end PortEpoch.Physical.Reader
