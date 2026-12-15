import PortCueLayout

/-! Charge the actual physical sweep sequence once, via its equivalent
compressed Store history. Its original receipt is reused, and the
only incoming ownership predicate concerns the current live claims. -/
namespace PortCue
open Lean.Grind ParityCode ParityPrice FiveStore
open PortChart.Exit.Sweeper
open PortChart.Exit (Station Books)
open ForestLine.Executable (Frontline)
open PortPrefix (Book Certified Extends size spent diff)
open PortBill (physical lines cost)
open PortClip (Linked)
open PortPivotBook (held)
open PortTrace (Schedule)
open TensorBlocks (Table)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6500

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {f : Frontline F P} {w : Books P}
  {N : Nat} {s z : Store F} {v : Book F P}

theorem batchRules (h : Station sc u f w) (play : Plays N s (deck f (order f)) z)
    (g : FiveRoundsWork.Batch) (m : g∈packets (donorList N f (deck f (order f))) (deck f (order f))) :
    let own := PortOwnership.Named f.desk.s.g.block f.mark
    PortOwnership.Free own g.d ∧ PortOwnership.Claims own g.d g.body := by
  let es := deck f (order f)
  have design := donorsOrdered f es N (allLegal play)
  obtain ⟨d,md,rfl⟩ := List.mem_map.mp m
  obtain ⟨e,he,ed⟩ := design.real _ md
  have mark := actualMarks h he
  change PortOwnership.Free (PortOwnership.Named f.desk.s.g.block f.mark) d ∧
    PortOwnership.Claims (PortOwnership.Named f.desk.s.g.block f.mark) d (packet d es).body
  refine ⟨PortOwnership.free (ed ▸ mark),?_⟩
  intro i mi
  obtain ⟨a,ma,atI⟩ := List.mem_map.mp mi
  obtain ⟨yes,eq⟩ := inOwned.mp ma
  have x := (facts h).roles _ yes
  have gate := actualMarks h yes
  have y := (facts h).block _ yes
  refine ⟨?_,?_⟩
  · intro e
    have bad := atI.trans (e.trans eq.symm)
    exact x.1 (bad ▸ x.2)
  rw [←atI,←y,gate,eq]

structure SpentCue (u : Input F P) (f : Frontline F P) (v : Book F P)
    (z : Store F) (rec : PortLedger.Record) : Prop where
  linked : Linked u
    (append v (packets (donorList (physical u.n) f (deck f (order f))) (deck f (order f)))) rec
  certified : Certified u.m u.n
    (append v (packets (donorList (physical u.n) f (deck f (order f))) (deck f (order f))))
  held : PortPivotBook.held u.n
    (append v (packets (donorList (physical u.n) f (deck f (order f))) (deck f (order f)))) z
  extends0 : Extends v
    (append v (packets (donorList (physical u.n) f (deck f (order f))) (deck f (order f))))
  owners : ClaimOwners
    ((append v (packets (donorList (physical u.n) f (deck f (order f))) (deck f (order f)))).log.edits.foldl
      FiveStoreLayout.record FiveStoreLayout.empty)
    (PortOwnership.Named f.desk.s.g.block f.mark)
  tariff : ∀ t : Table, ∀ c deg R,0<u.n→StencilShearLoop.factor t≤c→deck f (order f)≠[]→
    PortChart.Exit.Sweeper.Driver.price t (FiveBound.width u.n) (deck f (order f)).length ≤
      cost (diff (spent u.n
        (append v (packets (donorList (physical u.n) f (deck f (order f))) (deck f (order f)))))
        (spent u.n v)) (PortFuel.prices u.n c deg R)

theorem payActual (h : Station sc u f w) (play : Plays (physical u.n) s (deck f (order f)) z)
    (ledger : Schedule (lines u.m u.n) (physical u.n) v.log)
    {e : PortTrace.Search (Lex P)} (r : Receipt ledger.searches e) (blank : e.jobs=[])
    (old : held u.n v s) (low : width s<FiveBound.width u.n)
    (owners : ClaimOwners (v.log.edits.foldl FiveStoreLayout.record FiveStoreLayout.empty)
      (PortOwnership.Named f.desk.s.g.block f.mark)) :
    SpentCue u f v z ledger.record := by
  let cs := deck f (order f)
  let bs := packets (donorList (physical u.n) f cs) cs
  obtain ⟨_,steps,geom,num⟩ := groupedExact h play
  have ⟨layout,finish⟩ := owners.continue (F:=F) (bs:=bs) (PortOwnership.single _ _)
    (fun g m=>batchRules h play g m)
  have allowed := appendLayout ledger.layout layout
  have geom' : FiveRoundsWork.Visits (physical u.n) f.desk.s.g.block [] (e.jobs++bs) := by
    rw [blank,List.nil_append]
    exact geom
  obtain ⟨linked,cert,now,grew⟩ := certified ledger r geom' allowed old low steps
  refine ⟨linked,cert,now,grew,?_,?_⟩
  · change ClaimOwners ((v.log.edits++bs.map (opcode F)).foldl _ _) _
    rw [List.foldl_append]
    exact finish
  intro t c deg R hn cap notEmpty
  change widthWords bs=cs.length at num
  have active : bs≠[] := by
    intro zero
    rw [zero] at num
    exact notEmpty (List.length_eq_zero_iff.mp num.symm)
  change PortChart.Exit.Sweeper.Driver.price t _ cs.length ≤
    cost (diff (spent u.n (append v bs)) (spent u.n v)) _
  rw [←num]
  exact pay t hn bs active v cap deg R

#print axioms payActual
end PortCue
