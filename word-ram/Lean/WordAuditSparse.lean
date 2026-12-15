import PortLibraryRead
import PortChartContactRotate
import BoardVolumeRead
import PortChartRoundRelease

/-! Small projection from the published parity library. The omitted epoch
machine proving old price instructions is not used in the word model. -/
namespace PortEpoch.Physical
open Lean.Grind ParityCode PortChart.Exit ForestLine.Executable
variable {F P : Type}
abbrev Key := Bool × Nat

def armKeys (a : Desk F P) (v : Nat) : List Key :=
  let p := a.trackAt v
  (false,p.1)::p.2.flatMap (fun i => [(true,i),(false,i)])

def keys (h : Harvest F P) :=
  armKeys h.front.desk h.v ++ armKeys h.front.desk h.z

def page (d : Diary) (q : Key) := if q.1 then d.I q.2 else d.J q.2

theorem arm (d : Diary) (a : Desk F P) (v : Nat) :
    (armKeys a v).flatMap (page d)=d.armAt a v := by
  simp only [armKeys,Diary.armAt,List.flatMap_cons,List.flatMap_assoc,
    List.flatMap_nil,List.append_nil,page,Bool.false_eq_true,ite_false,ite_true]

theorem selected (h : Harvest F P) :
    (keys h).flatMap (page h.diary)=h.walk := by
  rw [keys,List.flatMap_append,arm,arm]
  rfl

end PortEpoch.Physical

/-! Only at an actual cross-root contact: the just-current ledger
recovers each requested support from the price, even when its
archived order came from an older phase or a reversed contraction.
No page contents, matching or archive position is supplied at runtime. -/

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


def locate (s : Frontline F P) (w : Books P) (i : Nat) := (indexKeys s w i).headD 0
def real (sc : Scalars P) (u : Input F P) (s : Frontline F P) (w : Books P) (i : Nat) :=
  Slice.readReal sc u w (locate s w i) i
def word (sc : Scalars P) (u : Input F P) (s : Frontline F P) (w : Books P) (i : Nat) :=
  Slice.readWord sc u w (locate s w i) i

theorem lookup (net : Network u s.desk s.mark w) (ports : Ports s.desk s.mark w)
    (mb : s.mark (s.desk.s.g.block i)=some b) :
    locate s w i ∈ w.cs ∧ b=w.stalk (locate s w i) := by
  obtain ⟨a,ma,d⟩:=ports.top _ _ mb
  have off:=(net.marks _ _ mb).2.2 _ ma
  have ne:=(net.own _ ma _ ma).mpr rfl
  have eq : b=w.stalk a := by unfold Books.stalk;split<;>grind
  have mem : a∈indexKeys s w i := List.mem_filter.mpr ⟨ma,by simp [mb,eq]⟩
  have hit : locate s w i∈indexKeys s w i := by
    unfold locate
    cases e : indexKeys s w i with
    | nil => rw [e] at mem; contradiction
    | cons => exact List.mem_cons_self
  obtain ⟨m,t⟩ := List.mem_filter.mp hit
  exact ⟨m,Option.some.inj (mb.symm.trans (of_decide_eq_true t))⟩

structure Recovered (L M : List Nat) (count : Nat) : Prop where
  same : L.Perm M
  nonempty : 0<L.length
  real : count≤L.length+1

theorem reconstruct (v : Harvest.Present sc u s w) (d : Docket w)
    (lib : Library u s w routes storage) (use : InPlay s.desk i)
    (mb : s.mark (s.desk.s.g.block i)=some b) (ne : i≠b) :
    Recovered (indexWords s w storage i) (word sc u s w i) (real sc u s w i).length := by
  obtain ⟨m,hit⟩:=lookup v.base.escrow.toNetwork v.base.ports mb
  have key:=lib.member _ _ use mb ne _ m hit
  obtain ⟨vol,occ,axis⟩:=lib.stored _ m _ key
  have a : Slice u s w (locate s w i) (indexWords s w storage i) := Slice.ofVolume vol axis
  obtain ⟨_,mat,_⟩:=vol.only
  have perm:=a.readPerm v.base m d v.even v.free vol.here mat occ
  have len:=(a.realPerm v.base m d v.even v.free vol.here mat).length_eq
  have page:=(a.paired v.base m).length_eq
  rw [List.length_cons,List.length_append] at page
  refine ⟨perm,List.length_pos_of_mem vol.here,?_⟩
  unfold real
  omega

#print axioms reconstruct
end PortEpoch.Physical.Sparse

/-! Decode just the selected real lines at a contact. There is no
scan of the dummy cut list nested inside a page's real-label list. -/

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

def raw (u : Input F P) (i : Nat) := decide (i∈ends (graph u))
abbrev direct (u : Input F P) (i : Nat) := [i].filter (raw u)

theorem project (v : Harvest.Present sc u s w) (d : Docket w)
    (lib : Library u s w routes storage) (use : InPlay s.desk i)
    (mb : s.mark (s.desk.s.g.block i)=some b) (ne : i≠b) :
    ((indexWords s w storage i).filter (raw u)).Perm (real sc u s w i) ∧
      0<(indexWords s w storage i).length := by
  obtain ⟨m,hit⟩:=lookup v.base.escrow.toNetwork v.base.ports mb
  have key:=lib.member _ _ use mb ne _ m hit
  obtain ⟨vol,occ,axis⟩:=lib.stored _ m _ key
  have a : Slice u s w (locate s w i) (indexWords s w storage i) := Slice.ofVolume vol axis
  obtain ⟨_,mat,_⟩:=vol.only
  have perm:=a.realPerm v.base m d v.even v.free vol.here mat
  have nd:=(List.nodup_append.mp ((a.paired v.base m).nodup_iff.mp a.nd)).1
  refine ⟨List.Perm.trans ?_ perm,List.length_pos_of_mem vol.here⟩
  apply ParityInitBest.rearrange ((List.nodup_cons.mp a.nd).2.filter _) nd
  intro x
  rw [List.mem_filter,raw,decide_eq_true_eq]
  exact ⟨fun z=>Slice.mem_reals.mpr ⟨z.2,List.mem_cons_of_mem _ z.1⟩,
    fun z=>⟨a.realCount v.base m z,(Slice.mem_reals.mp z).1⟩⟩

def selectedReal (sc : Scalars P) (u : Input F P) (s : Frontline F P)
    (w : Books P) (q : Key) : List Nat :=
  let i:=q.2
  let tag:=s.mark (s.desk.s.g.block i)
  if q.1 then
    let z:=s.desk.s.entry i
    if tag=some i then real sc u s w z else direct u z
  else
    match tag with
    | none => direct u i
    | some b => if b=i then direct u i else real sc u s w i

structure Allowed (s : Frontline F P) (q : Key) : Prop where
  sender : s.desk.s.g.role q.2=.plus
  gate : q.1=true → ∃r,s.desk.s.prev (s.desk.s.g.block q.2)=some r

theorem active (v : Harvest.Present sc u s w) (send : s.desk.s.g.role i=.plus)
    (mem : q∈armKeys s.desk i) : Allowed s q := by
  let run:=v.base.armed.ready.live
  have way:= (generated run.family send).2
  unfold armKeys at mem
  rw [run.trackRead send] at mem
  rcases List.mem_cons.mp mem with rfl | z
  · exact ⟨ParitySenderTrack.start way,fun e=>by cases e⟩
  obtain ⟨x,m,h⟩:=List.mem_flatMap.mp z
  have good := pointOn way m
  obtain ⟨r,pre,_⟩:=prior way (List.mem_map_of_mem m)
  rcases List.mem_cons.mp h with rfl|h
  · exact ⟨good,fun _=>⟨r,pre⟩⟩
  obtain rfl := List.mem_singleton.mp h
  exact ⟨good,fun e=>by cases e⟩

theorem permitted (a : h.Contact sc u) (mem : q∈keys h) : Allowed h.front q := by
  have roots:=(a.phase.base.armed.ready.live.found a.collision).1
  rcases List.mem_append.mp mem with l|r
  · exact active a.phase roots.2.1 l
  exact active a.phase roots.2.2 r

theorem page_ok (v : Harvest.Present sc u s w) (d : Docket w)
    (lib : Library u s w routes storage) (ok : Allowed s q) :
    let D := signedNotes s.desk s.mark (indexWords s w storage)
    ((page D q).filter (raw u)).Perm (selectedReal sc u s w q) ∧ 0<(page D q).length := by
  have g:=v.base.armed.ready.live.book
  rcases q with ⟨mode,i⟩
  have send : s.desk.s.g.role i=.plus:=ok.sender
  cases mode
  · cases mb : s.mark (s.desk.s.g.block i) with
    | none =>
      simp only [page,signedNotes,selectedReal,mb,Bool.false_eq_true,ite_false]
      exact ⟨.refl _,Nat.succ_pos 0⟩
    | some b =>
      by_cases ne : b=i
      · subst b
        simp only [page,signedNotes,selectedReal,mb,Bool.false_eq_true,↓reduceIte]
        exact ⟨.refl _,Nat.succ_pos 0⟩
      simpa [page,signedNotes,selectedReal,mb,ne] using
        project v d lib (.inl (g.candidate send)) mb (Ne.symm ne)
  obtain ⟨r,prev⟩:=ok.gate rfl
  by_cases mb : s.mark (s.desk.s.g.block i)=some i
  · have enter:=g.entrance send prev
    have rev := (congrArg s.mark enter.2).trans mb
    simpa [page,signedNotes,selectedReal,mb] using
      project (i:=s.desk.s.entry i) v d lib (.inl enter.1) rev (v.base.entryDistinct send prev)
  simp only [page,signedNotes,selectedReal,mb,ite_true,ite_false]
  exact ⟨.refl _,Nat.succ_pos 0⟩

#print axioms project
#print axioms page_ok
#print axioms permitted
end PortEpoch.Physical.Sparse

/-! The key economy: all requested real labels are first concatenated.
One cut pass against their union recovers every selected dummy pair.
There is no Cartesian product of requests × cuts × real labels. -/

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

def reals (sc : Scalars P) (u : Input F P) (h : Harvest F P) :=
  (keys h).flatMap (selectedReal sc u h.front h.ledger)

def hitCuts (w : Books P) (R : List Nat) := w.cs.filter (fun k=>R.any (w.sets k))

def expand (w : Books P) (R : List Nat) :=
  let cuts := hitCuts w R
  R ++ (cuts.map (fun k=>(w.link k).1) ++ cuts.map (fun k=>(w.link k).2))

def render (sc : Scalars P) (u : Input F P) (h : Harvest F P) :=
  expand h.ledger (reals sc u h)

theorem request (a : h.Contact sc u) (lib : Library u h.front h.ledger routes storage)
    (writable : h.diary=signedNotes h.front.desk h.front.mark
      (indexWords h.front h.ledger storage)) :
    (h.walk.filter (raw u)).Perm (reals sc u h) ∧ (keys h).length≤h.walk.length := by
  have run (A : List Key) (sub : A⊆keys h) :
      ((A.flatMap (page h.diary)).filter (raw u)).Perm
        (A.flatMap (selectedReal sc u h.front h.ledger)) ∧
      A.length≤(A.flatMap (page h.diary)).length := by
    induction A with
    | nil => exact ⟨.refl _,Nat.le_refl _⟩
    | cons q A ih =>
      obtain ⟨tail,m⟩:=ih (fun _ k=>sub (List.mem_cons_of_mem _ k))
      have pg : ((page h.diary q).filter (raw u)).Perm (selectedReal sc u h.front h.ledger q) ∧
          0<(page h.diary q).length := by
        rw [writable]
        exact page_ok a.phase (Docket.originalContact a) lib
          (permitted a (sub List.mem_cons_self))
      rw [List.flatMap_cons,List.flatMap_cons,List.filter_append,List.length_cons,List.length_append]
      exact ⟨pg.1.append tail,by have :=pg.2;omega⟩
  rw [←selected h]
  exact run _ (fun _ m=>m)

theorem rearrange (a : h.Contact sc u) :
    (h.walk.filter (raw u)).Perm (h.board.R++h.board.Z) := by
  have nd:=a.exact.2.2.1.nodup_iff.mpr a.exact.2.2.2.1
  have ordered := ParityLayout.grouping h.board.R h.board.Z h.board.U h.board.W
  have pts := (List.nodup_append.mp (ordered.nodup_iff.mp a.exact.2.2.2.1)).1
  apply ParityInitBest.rearrange (nd.filter _) pts
  intro i
  rw [List.mem_filter,raw,decide_eq_true_eq,a.selectedReal]
  exact and_comm

theorem paid (a : h.Contact sc u) (busy : h.Busy u)
    (p : (h.walk.filter (raw u)).Perm L) (m : k∈h.ledger.cs) :
    (L.any (h.ledger.sets k))=true ↔ (h.ledger.link k).1 ∈ h.walk := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i,mi,yes⟩
    have visit := (List.mem_filter.mp (p.mem_iff.mpr mi)).1
    exact (a.visited k m).2 i visit yes
  intro touched
  have nz := (a.visited.crosses a.phase.base.escrow.toNetwork m).mpr touched
  apply Classical.byContradiction
  intro none
  apply nz
  apply (ParityTight.zero _).mpr
  intro i mi yes
  obtain ⟨v,mv,g,inner⟩:=busy i mi
  exact none ⟨v,p.mem_iff.mp (List.mem_filter.mpr ⟨mv,decide_eq_true g⟩),inner k m yes⟩

theorem complete (a : h.Contact sc u) (busy : h.Busy u)
    (p : (h.walk.filter (raw u)).Perm L) : (expand h.ledger L).Perm h.walk := by
  have sel : hitCuts h.ledger L =
      h.ledger.cs.filter (fun k=>decide ((h.ledger.link k).1∈h.walk)) := by
    apply List.filter_congr
    intro k mk
    rw [Bool.eq_iff_iff,decide_eq_true_eq]
    exact paid a busy p mk
  obtain ⟨r,c,_⟩ := a.visited.subLists a.phase.base.escrow.toNetwork
  have rs : h.board.U=(hitCuts h.ledger L).map (fun k=>(h.ledger.link k).1) := by
    rw [sel]
    exact r
  have cs : h.board.W=(hitCuts h.ledger L).map (fun k=>(h.ledger.link k).2) := by
    rw [sel]
    exact c
  have sw := (ParityLayout.grouping h.board.R h.board.Z h.board.U h.board.W).symm
  have eq : (expand h.ledger L).Perm (h.board.R++h.board.Z++(h.board.U++h.board.W)) := by
    rw [rs,cs]
    exact (p.symm.trans (rearrange a)).append_right _
  exact (eq.trans sw).trans a.exact.2.2.1.symm

theorem recovered (a : h.Contact sc u) (busy : h.Busy u)
    (lib : Library u h.front h.ledger routes storage)
    (writable : h.diary=signedNotes h.front.desk h.front.mark
      (indexWords h.front h.ledger storage)) :
    (render sc u h).Perm h.walk ∧ (keys h).length≤h.walk.length ∧
      (reals sc u h).length≤h.walk.length ∧ (render sc u h).Nodup := by
  obtain ⟨r,k⟩:=request a lib writable
  have eq:=complete a busy r
  have lim : (reals sc u h).length≤h.walk.length := by
    rw [←r.length_eq]
    exact List.length_filter_le _ _
  exact ⟨eq,k,lim,eq.nodup_iff.mpr (a.exact.2.2.1.nodup_iff.mpr a.exact.2.2.2.1)⟩

#print axioms recovered
end PortEpoch.Physical.Sparse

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

namespace PortEpoch.Physical.Reader
open Lean.Grind ParityCode ParityBud ForestLine.Executable
variable {F P : Type} [IntModule P] [LE P] [DecidableLE P]
def labels (sc : Scalars P) (n : Nat) (p : P) :=
  ends ((PortChart.Exit.Slice.reader sc n p).map ParityCode.pair)
def amount (a : Desk F P) (i : Nat) :=
  let d:=(a.s.g.h i).aux+(a.s.g.h (a.s.entry i)).aux
  d+d

end PortEpoch.Physical.Reader
/-! A single negative unit before any price or owner change.  Recover all
real bits and the membership of both labels of any proper child from
ONE signed comparison walk.  No cost is claimed for traversing hidden
grandchildren; the caller requests only newly disclosed direct children. -/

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

open PortController (grand fullLabels totalColumns)
open PortEpoch.Physical.Reader (labels)



open PortEpoch.Physical.Reader (amount)
theorem raw_iff (ev : u.m%2=0) (i : Nat) : raw u i=true ↔ i<2*grand u := by
  rw [raw,decide_eq_true_eq,graph,fullLabels u ev,←totalColumns u ev,List.mem_range]

def requestDoor (s : Frontline F P) (w : Books P) (storage : Nat→Nat→List Nat) (k : Nat) :=
  (signedNotes s.desk s.mark (indexWords s w storage)).I (w.stalk k)

def bitReal (sc : Scalars P) (u : Input F P) (s : Frontline F P) (w : Books P) (k : Nat) :=
  labels sc (grand u) (amount s.desk (w.stalk k))

structure PageBits (u : Input F P) (w : Books P) (k : Nat) (L M : List Nat) : Prop where
  plain : ∀i,i∈M↔i∈L ∧ i<2*grand u
  child : ∀j,j∈w.cs→w.sets k (w.link j).1=true→w.sets k (w.link j).2=true→
    ((w.link j).1∈L ↔ M.any (w.sets j)=true) ∧
    ((w.link j).2∈L ↔ M.any (w.sets j)=true)

theorem doorBits (a : RoundInvariant sc u s w routes storage) (m : k∈w.cs)
    (pay : w.falling s.desk s.mark k=true) :
    PageBits u w k (requestDoor s w storage k) (bitReal sc u s w k) := by
  have h:=a.mounted.st
  have d:Docket w:=⟨a.mounted.stock.cab.top,h.escrow.unique,h.escrow.own,h.escrow.due⟩
  have marks : s.mark (s.desk.s.g.block (w.stalk k))=some (w.stalk k):=(h.flag m pay).1
  have plus : s.desk.s.g.role (w.stalk k)=.plus:=(h.flag m pay).2
  have prev:= (h.returning m pay).1
  have enter:=h.armed.ready.live.book.entrance plus prev
  have mb:= (congrArg s.mark enter.2).trans marks
  let g:=s.desk.s.entry (w.stalk k)
  obtain ⟨m₀,eq₀⟩:=lookup (i:=g) h.escrow.toNetwork h.ports mb
  have occKey:=a.prior.main.member g (w.stalk k) (.inl enter.1) mb
    (h.entryDistinct plus prev) _ m₀ eq₀
  obtain ⟨vol,occ,axis⟩:=a.prior.main.stored _ m₀ _ occKey
  have z : Slice u s w (PortEpoch.Physical.Sparse.locate s w g) (indexWords s w storage g) := Slice.ofVolume vol axis
  have eq : requestDoor s w storage k=indexWords s w storage g :=
    (signedNotes.reversed marks _).1
  rw [eq]
  have p₀:= (project a.present d a.prior.main (.inl enter.1) mb (h.entryDistinct plus prev)).1
  have f : (real sc u s w g).Perm (bitReal sc u s w k) := by
    rw [fromPrices (i:=g) a.present enter.1 (h.armed.ready.live.book.candidate plus) mb,
      AddCommMonoid.add_comm (s.desk.s.g.h g)]
    exact ParityLayout.ends_perm ((List.reverse_perm _).map _)
  have bits : ((indexWords s w storage g).filter (raw u)).Perm (bitReal sc u s w k):=p₀.trans f
  have plain (i : Nat) : i∈bitReal sc u s w k↔i∈indexWords s w storage g ∧ i<2*grand u := by
    rw [←bits.mem_iff,List.mem_filter,raw_iff a.even]
  have perm : (Slice.reals u w (PortEpoch.Physical.Sparse.locate s w g) (indexWords s w storage g)).Perm (bitReal sc u s w k):=by
    refine ParityInitBest.rearrange (List.nodup_append.mp ((z.paired h m₀).nodup_iff.mp z.nd)).1
      (bits.nodup_iff.mp ((List.nodup_cons.mp z.nd).2.filter _)) ?_
    intro i
    rw [←bits.mem_iff,List.mem_filter,raw,decide_eq_true_eq]
    exact ⟨fun h₁=>⟨z.realCount h m₀ h₁,(Slice.mem_reals.mp h₁).1⟩,
      fun m₀=>Slice.mem_reals.mpr ⟨m₀.2,List.mem_cons_of_mem _ m₀.1⟩⟩
  refine ⟨plain,?_⟩
  intro j mj x y
  have n1 : (w.link j).1 ≠ w.stalk k := fun e=>Bool.false_ne_true
    ((h.escrow.toNetwork.stalk m).2.2.symm.trans (e ▸ x))
  have n2 : (w.link j).2 ≠ w.stalk k := fun e=>Bool.false_ne_true
    ((h.escrow.toNetwork.stalk m).2.2.symm.trans (e ▸ y))
  have yes := congrArg (·=true) (z.realFlag m₀ d occ mj perm)
  have inner := (h.escrow.marks _ _ marks).2.2 j mj
  have pair:=(z.saved _ mj).1
  unfold Slice.included Slice.recorded at yes
  rw [←eq₀] at pair yes
  simp only [inner,Bool.not_false,Bool.true_and,decide_eq_true_eq,
    List.mem_cons,n1,false_or] at yes
  simp only [List.mem_cons,n1,n2,false_or] at pair
  exact ⟨Iff.of_eq yes,pair.symm.trans (Iff.of_eq yes)⟩

#print axioms doorBits
end PortEpoch.Physical.Sparse
