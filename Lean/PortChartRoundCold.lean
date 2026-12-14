import BoardChronicleEdit
import PortChartRoundPlanned
import PortChartSweepWeather
/-! Cold cuts, including currently buried descendants of a reversed
owner. Cold slots are spent on swings and on genuine cap removals;
they can never be replenished by a recut. -/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable
open ParityDefect (defect)
open ParityBridge (Basis)
open PortPivot (normalized)
open Reopen Reopen.Gauge Reopen.Gauge.Heritage Reopen.Gauge.Mixed
open PortController (span)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
set_option maxRecDepth 7000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w : Books P}
  {xs routes : Nat→List Nat} {h : Harvest F P} {i j : Nat} {storage : Nat→Nat→List Nat}
variable {z : Frontline F P} {b : Books P} {k t d : Nat} {δ : Lex P}
open ParityGuard (Closed)
open ParityGuard ParityBud ParitySenderTrack BoardCalendar
open Station (forgetKey)
variable {l : Log F P} {q : Pocket F P} {r : Nat} {c : Cutout}

open Sweeper (Pass Clear sweep order)
open Chronicle
open PortController (grand)
variable {L:List Nat} {D E:PortLedger.Record} {label tag:Nat→Nat}

namespace RoundState

def cold (s:Frontline F P) (w:Books P) := w.cs.filter fun k=>
  match s.mark (s.desk.s.g.block (w.link k).1) with
  | none=>true
  | some d=>decide (s.desk.s.g.role d≠.minus)

theorem coldMem : k∈cold s w ↔ k∈w.cs ∧ ¬Sealed s w k := by
  unfold cold Sealed
  rw [List.mem_filter]
  cases s.mark (s.desk.s.g.block (w.link k).1) <;> simp <;> grind

theorem coldNd (h:Station sc u s w) : (cold s w).Nodup :=
  h.escrow.unique.filter _

theorem coldBelow (h:Station sc u z b) (off:∀i∈cold z b,i∈cold s w) :
    (cold z b).length ≤ (cold s w).length :=
  PortLedger.placed ⟨coldNd h,fun i m=>off i m⟩

theorem coldDrop (h:Station sc u z b) (off:∀i∈cold z b,i∈cold s w)
    (m:k∈cold s w) (n:k∉cold z b) :
    (cold z b).length < (cold s w).length := by
  have p:PortLedger.UniqueIn (k::cold z b) (cold s w) := by
    refine ⟨List.nodup_cons.mpr ⟨n,coldNd h⟩,?_⟩
    intro i v
    exact (List.mem_cons.mp v).elim (fun e=>e.symm ▸ m) (off i)
  exact PortLedger.placed p

theorem coldSwing (h:Station sc u s w)
    (own:s.mark (s.desk.s.g.block i)=some i) (turn:s.desk.s.Turning sc i r)
    (after:Station sc u ⟨s.desk.swing i r,s.mark,s.pool⟩ w) :
    (cold ⟨s.desk.swing i r,s.mark,s.pool⟩ w).length < (cold s w).length := by
  obtain ⟨l,ml,id,_⟩:=h.ports.top _ _ own
  have m:s.mark (s.desk.s.g.block (w.link l).1)=some i:=by
    rcases id with e|e
    · rw [←e];exact own
    rw [h.escrow.inner _ ml,←e];exact own
  apply coldDrop (k:=l) after
  · intro j hj
    obtain ⟨mj,nj⟩:=coldMem.mp hj
    exact coldMem.mpr ⟨mj,fun p=>nj (p.turn h.escrow.toNetwork own _)⟩
  · refine coldMem.mpr ⟨ml,?_⟩
    rintro ⟨_,d,key,minus⟩
    have eq:=Option.some.inj (m.symm.trans key)
    subst d
    rw [turn.sends] at minus
    contradiction
  intro q
  apply (coldMem.mp q).2
  refine ⟨ml,i,m,?_⟩
  change (s.desk.s.reorient i).g.role i=.minus
  simp [Book.reorient]

theorem coldShift (δ:Lex P) :
    cold (s.shift δ) (w.tick s.desk s.mark δ)=cold s w := rfl

variable {a:RoundState sc u s w routes storage}
theorem Release.coldLess (old:Release a l δ t d k q) (event:Trigger a δ)
    (same:l.desk=s.desk) (names:q.result.spent=true → l.FreePair t d) :
    (cold q.result.front q.result.book).length < (cold s w).length := by
  apply coldDrop (k:=k) old.state.mounted.st
  · intro i m
    obtain ⟨on,off⟩:=coldMem.mp m
    have pre := (old.afterCap on).resolve_right off
    exact coldMem.mpr ⟨List.mem_of_mem_erase pre,fun v=>off (v.release old event same names)⟩
  · exact coldMem.mpr ⟨old.mature.1,fun p=>p.notMature old.mature⟩
  intro m
  obtain ⟨on,off⟩:=coldMem.mp m
  exact a.mounted.st.escrow.unique.not_mem_erase ((old.afterCap on).resolve_right off)

theorem coldJoin (h:Station sc u s w) (hit:s.desk.meet=some (i,j))
    (same:s.desk.ancestorAt i=s.desk.ancestorAt j)
    (fr:s.desk.shelf.Fresh (s.desk.tag (s.desk.indexedFork i j) t d)) :
    (cold (s.fuseAt i j t d) (w.fuse s i j t d)).length≤(cold s w).length := by
  apply coldBelow (h.fuseAt hit same fr).1
  intro x m
  obtain ⟨on,off⟩:=coldMem.mp m
  refine coldMem.mpr ⟨?_,fun p=>off (p.fuseAt h hit same fr)⟩
  rcases Sealed.bornCase h hit same t d (w:=w) with old|⟨eq,new⟩
  · exact old ▸ on
  rw [eq,List.mem_cons] at on
  exact on.resolve_left (fun e=>off (e.symm ▸ new))

theorem coldRise (h:Station sc u s w) (hit:s.desk.discover=some (i,j)) :
    (cold (s.rising i j) w).length≤(cold s w).length := by
  apply PortLedger.placed
  refine ⟨h.escrow.unique.filter _,?_⟩
  intro x m
  obtain ⟨on,off⟩:=coldMem.mp m
  exact coldMem.mpr ⟨on,fun p=>off (p.wake h hit)⟩

#print axioms coldMem
#print axioms coldNd
#print axioms coldBelow
#print axioms coldDrop
#print axioms coldSwing
#print axioms coldShift
#print axioms Release.coldLess
#print axioms coldJoin
#print axioms coldRise
end RoundState
end PortChart.Exit
