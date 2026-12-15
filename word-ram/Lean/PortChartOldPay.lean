import PortChartOldCross
import PortChartGaugeSpineLocal

/-! Restrict the actual old matching to the visited part of a cut.
There is exactly one unmatched inside endpoint. This file counts
only real cut crossings; it does not count a dummy pair twice. -/
namespace PortChart.Exit.OldCross
open Lean.Grind ParityCode ParityPrice ParityBud
open ForestLine.Executable
open Reopen (tip bud)
open Reopen.Gauge.Spine (localPay masked)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {s : Frontline F P} {w : Books P} {sc : Scalars P} {h : Harvest F P}
  {k l i j : Nat}

theorem edgeEqual (a : h.Sound sc u s w) (m : k∈h.ledger.cs)
    (same : h.ledger.sets k i=h.ledger.sets k j)
    (tight : sep h.ledger.sets h.ledger.q h.ledger.cs i j=h.ledger.p i+h.ledger.p j) :
    sep h.ledger.sets (fee h.ledger k) h.ledger.cs i j =
       localPay h.ledger k i+localPay h.ledger k j := by
  suffices ∀ bs : List Nat,bs⊆h.ledger.cs →
      sep h.ledger.sets (fee h.ledger k) bs i j =
        (if h.ledger.sets k i then sep h.ledger.sets h.ledger.q bs i j else 0) by
    rw [this _ (fun _ p=>p),tight,localPay,localPay,←same]
    split <;> grind
  intro bs
  induction bs with
  | nil => intro _;simp [sep]
  | cons l ls ih =>
    intro sub
    rw [sep,sep,ih (fun _ p=>sub (List.mem_cons_of_mem _ p))]
    by_cases c : h.ledger.sets l i=h.ledger.sets l j
    · simp only [ite_eq_left c]
      split <;> grind
    rw [ite_eq_right c,ite_eq_right c,edgeSide a m (sub List.mem_cons_self) same c]
    split <;> grind

theorem notVisited (a : h.Sound sc u s w) (m : l∈h.ledger.cs) (off : l∉h.board.new) :
    ParityBud.crosses (h.ledger.sets l) (edges h)=0 := by
  have none : (h.ledger.link l).1∉h.walk := by
    intro on
    apply off
    change l∈h.ledger.cs.reverse.filter
      (fun k=>decide ((h.ledger.link k).1∈h.walk ∧ h.ledger.q k≠0))
    have pos := a.paid l m
    exact List.mem_filter.mpr ⟨List.mem_reverse.mpr m,decide_eq_true ⟨on,by
      intro eq; exact pos.2 (by rw [eq];exact Std.le_refl _)⟩⟩
  have outside (i : Nat) (j : i∈h.sites) : h.ledger.sets l i=false :=
    Bool.eq_false_iff.mpr (fun yes=>none ((a.visited l m).2 _ (a.exact.2.2.1.mem_iff.mpr j) yes))
  have empty : (edges h).filter (fun e=>decide (h.ledger.sets l e.1≠h.ledger.sets l e.2))=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro e z
    obtain ⟨a,b,_,_⟩ := edgeEnds a z
    rw [outside _ a,outside _ b]
    decide
  rw [crosses_eq_length,empty];rfl

theorem priceAgree (p q : Nat→Lex P) {ls : List Nat} (eq : ∀ l∈ls,p l=q l) :
    price p ls=price q ls := by
  induction ls with
  | nil => rfl
  | cons i l ih =>
    change p i+price p l=q i+price q l
    rw [eq i List.mem_cons_self,ih (fun _ x=>eq _ (List.mem_cons_of_mem _ x))]

theorem sumFees (a : h.Sound sc u s w) :
    cost (sep h.ledger.sets (fee h.ledger k) h.ledger.cs) (edges h) =
      price (fee h.ledger k) h.board.new := by
  let H := h.ledger
  let f := fee H k
  let P := fun i=>if i∈h.board.new then f i else 0
  suffices ∀ bs : List Nat,bs⊆H.cs→cost (sep H.sets f bs) (edges h)=price P bs by
    rw [this _ (fun _ m=>m)]
    change price P h.board.cs=_
    rw [←price_perm P a.annotation.all,ParityOptimal.price_append]
    have nd := List.nodup_append.mp (a.annotation.all.nodup_iff.mpr a.annotation.ids)
    have left : price P h.board.old = price (fun _ => (0:Lex _)) h.board.old := by
      apply priceAgree
      intro l ml
      exact ite_eq_right (fun z=>nd.2.2 l ml l z rfl)
    have right : price P h.board.new=price f h.board.new := by
      exact priceAgree _ _ (fun i m=>ite_eq_left m)
    rw [left,right]
    suffices ∀ xs : List Nat,price (fun _ => (0:Lex _)) xs=0 by
      rw [this];change (0:Lex _)+price f h.board.new=price f h.board.new;grind
    intro xs
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      change (0:Lex _)+price (fun _=>0) xs=0
      rw [ih];grind
  intro bs
  induction bs with
  | nil => intro _;rw [cost_nil];rfl
  | cons l ls ih =>
    intro sub
    rw [cost_cons,ih (fun _ x=>sub (List.mem_cons_of_mem _ x))]
    have c := sub List.mem_cons_self
    change copies (f l) (ParityBud.crosses (H.sets l) (edges h)) + price P ls=P l+price P ls
    by_cases hit : l∈h.board.new
    · rw [countNew a hit,copies,copies]
      have z : P l=f l := ite_eq_left hit
      rw [z];grind
    rw [notVisited a c hit,copies]
    have z : P l=0 := ite_eq_right hit
    rw [z]

theorem pairFee (a : h.Sound sc u s w) (m : k∈h.ledger.cs) (n : l∈h.ledger.cs) :
    localPay h.ledger k (h.ledger.link l).1 + localPay h.ledger k (h.ledger.link l).2 =
      fee h.ledger k l+(if l=k then h.ledger.p (tip h.ledger k) else 0) := by
  let H := h.ledger
  have both : localPay H k (H.link l).1 + localPay H k (H.link l).2 =
      localPay H k (tip H l)+localPay H k (bud H l) := by
    unfold tip bud
    split <;> grind
  rw [both]
  by_cases eq : l=k
  · subst l
    obtain ⟨t,b,_⟩ := ownSides a m
    simp only [localPay,ite_eq_left t,b,Bool.false_eq_true,ite_false,fee,ne_eq,not_true_eq_false,
      false_and,ite_eq_left rfl,H]
    grind
  have pair := twinSame a m n (Ne.symm eq)
  change localPay H k (tip H l)+localPay H k (bud H l) =
    fee H k l+(if l=k then H.p (tip H k) else 0)
  rw [ite_eq_right eq,fee,localPay,localPay,←pair]
  have due := (ownSides a n).2.2
  cases z : H.sets k (tip H l) <;> simp [z,eq,due] <;> grind

theorem priceFees (a : h.Sound sc u s w) (m : k∈h.board.new) :
    price (localPay h.ledger k) h.sites =
      price h.board.a (h.cutReal k)+price (fee h.ledger k) h.board.new+
        h.ledger.p (tip h.ledger k) := by
  let b := h.board
  let H := h.ledger
  let p := localPay H k
  have reorder := ParityPeel.swap b.R b.U b.Z b.W
  change price p ((b.R++b.U)++(b.Z++b.W))=_
  rw [price_perm _ reorder,ParityOptimal.price_append p (b.R++b.Z) (b.U++b.W)]
  have reals : price p (b.R++b.Z)=price b.a (h.cutReal k) := by
    rw [masked,Harvest.cutReal]
    have m : (b.R++b.Z).filter (H.sets k)=(b.R++b.Z).filter (b.zones k) :=
      List.filter_congr (fun _ p=> (a.realZone (a.selectedReal.mp p).1).symm)
    rw [m]
    rfl
  have dummies : price p b.U + price p b.W =
      price (fun l=>fee H k l+(if l=k then H.p (tip H k) else 0)) b.new := by
    rw [←price_perm _ a.usedSlots.1,←price_perm _ a.usedSlots.2]
    exact pricePairs _ _ _ _ (fun l ml=>pairFee a (a.visitedFee m).1 (a.visitedFee ml).1)
  rw [reals,ParityOptimal.price_append p b.U b.W,AddCommMonoid.add_assoc,dummies]
  let z := H.p (tip H k)
  let f := fee H k
  have each : ∀ xs : List Nat,xs.Nodup →
      price (fun l=>f l+(if l=k then z else 0)) xs=
      price f xs+(if k∈xs then z else 0) := by
    intro xs
    induction xs with
    | nil => intro _;simp [price];grind
    | cons l ls ih =>
      intro nd
      have h := List.nodup_cons.mp nd
      change f l+(if l=k then z else 0)+price _ ls =
        f l+price f ls+(if k∈l::ls then z else 0)
      rw [ih h.2]
      by_cases eq : l=k
      · subst l
        rw [ite_eq_left rfl,ite_eq_right h.1,ite_eq_left List.mem_cons_self]
        grind
      simp only [ite_eq_right eq,List.mem_cons,or_iff_right (Ne.symm eq)]
      grind
  have nd := (List.nodup_append.mp (a.annotation.all.nodup_iff.mpr a.annotation.ids)).2.1
  have agg := each b.new nd
  rw [ite_eq_left m] at agg
  rw [agg]

#print axioms edgeEqual
#print axioms sumFees
#print axioms priceFees
end PortChart.Exit.OldCross
