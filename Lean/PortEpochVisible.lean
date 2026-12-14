import PortEpochRecover

/-! Collapse a marked arm to its two physical endpoint heights.
Neither a cut price sum nor a per-query cut search is needed. -/

namespace PortEpoch.Physical.Sparse
open Lean.Grind ParityCode ParityPrice ParityGuard
open ForestLine.Executable (Desk Diary Frontline pointOn)
open PortChart.Exit
open PortChart.Exit.Reopen.Gauge (Docket)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {s : Frontline F P} {w : Books P}
  {h : Harvest F P} {routes : Nat→List Nat} {storage : Nat→Nat→List Nat}
  {i b k j r : Nat} {q : Key} {L : List Nat} {qs : List Key}

open ParityBud (ends)
open ParitySenderTrack (generated)
open ParityGrowthFork (prior)

open Reopen (H)
open ParityShieldPort (depth)
open PortController (grand)
open ParityPivotDual (col)

def digits (sc : Scalars P) (u : Input F P) (μ : Lex P) :=
  ends ((Slice.reader sc (grand u) (μ+μ).aux).reverse.map ParityCode.pair)

def payload (sc : Scalars P) (u : Input F P) (a : Desk F P) (i : Nat) :=
  let e:=a.s.entry i
  if raw u e && raw u i then [e,i]
  else digits sc u (a.s.g.h i+a.s.g.h e)

theorem leaf (v : Harvest.Present sc u s w) (hi : i∈s.desk.shelf.axes)
    (bare : s.mark (s.desk.s.g.block i)=none) : raw u i=true := by
  obtain ⟨e,m,both⟩:=v.base.plain.tiny _ hi bare
  exact decide_eq_true (ParityTight.ends_iff.mpr ⟨e,m,(both _ hi).mp rfl⟩)

theorem off (v : Harvest.Present sc u s w)
    (mb : s.mark (s.desk.s.g.block i)=some b) :
    raw u b=false := by
  obtain ⟨m,hit⟩:=lookup v.base.escrow.toNetwork v.base.ports mb
  apply _root_.decide_eq_false
  intro z
  have r:=v.base.armed.ready.table.part.subset z
  have nd:=(List.nodup_append.mp
    (v.base.escrow.layout.order.nodup_iff.mp v.base.armed.ready.table.sparse.1)).2.2
  apply nd b r b _ rfl
  rw [hit]
  apply ParityTight.ends_iff.mpr
  refine ⟨_,List.mem_map_of_mem m,?_⟩
  unfold Books.stalk
  split <;> simp

theorem fromPrices (v : Harvest.Present sc u s w)
    (hi : s.desk.s.candidate i=true) (hb : s.desk.s.candidate b=true)
    (mb : s.mark (s.desk.s.g.block i)=some b) :
    real sc u s w i=digits sc u (s.desk.s.g.h i+s.desk.s.g.h b) := by
  obtain ⟨m,hit⟩:=lookup v.base.escrow.toNetwork v.base.ports mb
  have clear:=(v.base.escrow.marks _ _ mb).2.2
  have zero : depth w.sets w.q w.cs b=0 := by
    generalize w.cs=A at clear ⊢
    induction A with
    | nil => rfl
    | cons j A ih =>
      rw [depth,clear _ List.mem_cons_self,ih (fun _ he=>clear _ (List.mem_cons_of_mem _ he))]
      simp only [Bool.false_eq_true,↓reduceIte]
      grind only
  have eq : Reopen.Gauge.start w (locate s w i) = -H w b := by
    change -H w (w.stalk (locate s w i)) -
      (depth w.sets w.q w.cs (w.stalk (locate s w i))+
      depth w.sets w.q w.cs (w.stalk (locate s w i)))=_
    rw [←hit,zero]
    grind only
  have left : s.desk.s.g.h i=H w i := v.base.escrow.ledger.prices _ hi
  have right : s.desk.s.g.h b=H w b := v.base.escrow.ledger.prices _ hb
  have src : H w i - Reopen.Gauge.start w (locate s w i)=H w i+H w b := by
    rw [eq];grind only
  unfold real Slice.readReal digits
  rw [left,right,src]

theorem direct_ok (v : Harvest.Present sc u s w) (si : s.desk.s.g.role i=.plus)
    (base : s.desk.s.prev (s.desk.s.g.block i)=none) :
    selectedReal sc u s w (false,i)=[i] := by
  have free:=v.base.plain.root _ si base
  have bare:=leaf v (v.base.armed.ready.live.live si) free
  simp [selectedReal,free,direct,bare]

theorem payload_ok (v : Harvest.Present sc u s w) (si : s.desk.s.g.role i=.plus)
    (gate : s.desk.s.prev (s.desk.s.g.block i)=some r) :
    selectedReal sc u s w (true,i)++selectedReal sc u s w (false,i)=payload sc u s.desk i := by
  have h:=v.base.armed.ready.live
  have enter:=h.book.entrance si gate
  have sender:=h.book.candidate si
  cases mb : s.mark (s.desk.s.g.block i) with
  | none =>
    have a:=leaf v (h.live si) mb
    have b : raw u (s.desk.s.entry i)=true:=leaf v (h.bound _ enter.1) ((congrArg s.mark enter.2).trans mb)
    simp [selectedReal,direct,payload,mb,a,b]
  | some b =>
    have nb:=off v mb
    by_cases same : b=i
    · subst b
      have m:= (congrArg s.mark enter.2).trans mb
      have eq:=fromPrices (i:=s.desk.s.entry i) v enter.1 sender m
      rw [AddCommMonoid.add_comm] at eq
      simp [selectedReal,direct,payload,mb,nb,eq]
    have turn:=v.base.gateOfOther si gate mb same
    have eq:=fromPrices v sender (turn ▸ enter.1) mb
    simp [selectedReal,direct,payload,mb,nb,turn,same,eq]

#print axioms payload_ok
#print axioms direct_ok
end PortEpoch.Physical.Sparse
