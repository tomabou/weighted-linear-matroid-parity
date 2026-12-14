import PortEpochStartRead
import PortEpochWitness
/-! Reduce all staging assumptions to the actual current Ready live state.
The optional ghost archive appears exactly once, in the semantic lemma
`derive`. There are no page pointers or archive scans in this body. -/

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

theorem gateRun (h₀ : Accept t sc u R x h s rr routes f past) (e : Clean x y)
    (s0 : Live t u R (vault u.n R) h.ledger.cs.length y) :
    Gate u h y (physical u.n) (mark u.n R) (queueBase t u) := by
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

def select (t : TensorBlocks.Table) := locate t ;;ₚ reader

theorem selectRun (h₀ : Accept t sc u R x h s rr routes f past) :
    ∃ y, Runs sc u (select t) x y (1200*(physical u.n*physical u.n)) ∧
      Written x y (queueBase t u) (physical u.n) (output sc u h) ∧
      (output sc u h).Perm h.walk := by
  have v:=h₀.ready.plan
  obtain ⟨p,_,_,_⟩:=extentBound v.space v.arena
  obtain ⟨z,r,c,d⟩:=locateRun sc v.space v.arena v.size h₀.ready.reg
  have gate:=gateRun h₀ c d
  obtain ⟨storage,lib,writable⟩:=h₀.archive
  have o:=derive h₀.contact h₀.busy lib writable v.bound
  obtain ⟨y,s,q⟩:=readerRun h₀.contact gate o
  refine ⟨_,(r.seq s).mono ?_,⟨⟨?_,?_⟩,q.data,q.len⟩,o.order⟩
  · have m:=Nat.le_mul_of_pos_left (physical u.n) p
    omega
  · exact (show Same x z from ⟨c.field,c.res,fun _ _=>congrFun c.vals _⟩).trans q.toSame
  exact fun j m b=>(q.same j m b).trans (c.same _ m)

#print axioms selectRun

end PortEpoch.Physical.Reader

