import PortCueMerge
import PortSnoc
import PortClipBook

/-! Debit one compressed job per donor. A sweep is not a new calendar
event: attach its jobs to the observed external search that caused the
repair, ahead of untouched placeholders. No names or rank tickets are
minted and no new scan is charged. -/
namespace PortCue
open Lean.Grind ParityCode ParityPrice
open FiveStore (Store Op step run width)
open FiveAdaptive (Log)
open FiveRoundsWork (Batch Visits)
open FiveStoreBudget (tick)
open PortTrace (Schedule Search Annotation Good rankSlot stageSlot)
open PortPrefix (Book Certified Extends size spent diff)
open PortClip (Linked)
open PortBill (lines physical cost)
open FiveStoreLayout (Separate)
open PortPivotBook (held)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
variable {F P Q O : Type} [Field F] [DecidableEq F]

def opcode (F : Type) (b : Batch) : Op F := StencilGraft.op F (!b.row) b.d b.r b.body

theorem opcodeBatch (b : Batch) : FiveSchedule.batch (opcode F b)=some b := by
  cases b with
  | mk row r d H => cases row <;> rfl

def booked (F : Type) (t : Batch) : Annotation F := ⟨opcode F t,(0,0,0),0⟩

theorem neutral (t : Batch) :
    rankSlot (booked F t)=[] ∧ stageSlot (booked F t)=[] ∧
      FiveStoreBudget.credit (opcode F t)=0 ∧ FiveStoreBudget.force (opcode F t)=0 := by
  cases t with
  | mk row r d H => cases row <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem noPool (xs : List Batch) :
    ((xs.map (booked F)).flatMap rankSlot)=[] ∧ ((xs.map (booked F)).flatMap stageSlot)=[] := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons b bs ih => simp only [List.map_cons,List.flatMap_cons,(neutral b (F:=F)).1,
      (neutral b (F:=F)).2.1,ih.1,ih.2,List.nil_append,and_self]

theorem batchExact (xs : List Batch) : (xs.map (opcode F)).filterMap FiveSchedule.batch=xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih => simp [opcodeBatch,ih]

/-- A known exact cut in the chronological search list. Pending
future slots carry no jobs when this event has just finished. -/
structure Receipt {Q : Type} (ss : List (Search Q)) (curr : Search Q) where
  past : List (Search Q)
  future : List (Search Q)
  split : ss=past++curr::future
  empty : future.flatMap Search.jobs=[]

def Receipt.log {Q : Type} {ss : List (Search Q)} {c : Search Q}
    (r : Receipt ss c) (js : List Batch) (owner : Nat→Nat) :=
  r.past++{c with jobs:=c.jobs++js,owner:=owner}::r.future

theorem Receipt.calendar {Q : Type} {ss : List (Search Q)} {c : Search Q}
    (r : Receipt ss c) (js : List Batch) (owner : Nat→Nat) :
    (r.log js owner).map Search.event=ss.map Search.event := by
  calc
    _ = (r.past++c::r.future).map Search.event := by unfold Receipt.log; simp only [List.map_append,List.map_cons]
    _ = _ := congrArg (List.map Search.event) r.split.symm

theorem Receipt.lookups [IntModule Q] [DecidableEq Q] {ss : List (Search Q)} {c : Search Q}
    (r : Receipt ss c) (js : List Batch) (owner : Nat→Nat) :
    (r.log js owner).flatMap Search.reads=ss.flatMap Search.reads := by
  calc
    _ = (r.past++c::r.future).flatMap Search.reads := by unfold Receipt.log; simp only [List.flatMap_append,List.flatMap_cons]; rfl
    _ = _ := congrArg (List.flatMap Search.reads) r.split.symm

theorem Receipt.jobs {Q : Type} {ss : List (Search Q)} {c : Search Q}
    (r : Receipt ss c) (js : List Batch) (owner : Nat→Nat) :
    (r.log js owner).flatMap Search.jobs=ss.flatMap Search.jobs++js := by
  simp only [Receipt.log,r.split,List.flatMap_append,List.flatMap_cons,r.empty,List.append_nil,List.append_assoc]

variable [IntModule Q] [DecidableEq Q] [LE Q] [DecidableLE Q]
  {N g : Nat} {l : Log F Q O} {c : Search Q} {bs : List Batch} {owner : Nat→Nat}

def schedule (h : Schedule g N l) (r : Receipt h.searches c)
    (geom : Visits N owner [] (c.jobs++bs))
    (allowed : Separate FiveStoreLayout.empty (l.edits++bs.map (opcode F))) :
    Schedule g N {l with edits:=l.edits++bs.map (opcode F)} where
  record := h.record
  valid := h.valid
  exchange := h.exchange
  exchangeOK := h.exchangeOK
  edits := h.edits++bs.map (booked F)
  editEq := by simp only [List.map_append,h.editEq,List.map_map];rfl
  tickets := by
    unfold PortTrace.SeparateTickets
    rw [List.flatMap_append,List.flatMap_append,(noPool bs (F:=F)).1,(noPool bs (F:=F)).2,
      List.append_nil,List.append_nil]
    exact h.tickets
  layout := allowed
  searches := r.log bs owner
  eventEq := (r.calendar bs owner).trans h.eventEq
  indexed := by
    intro x hx
    rw [Receipt.log,List.mem_append,List.mem_cons] at hx
    have old : c∈h.searches := r.split.symm ▸ List.mem_append_right _ List.mem_cons_self
    rcases hx with inPast|rfl|inTail
    · exact h.indexed _ (r.split.symm ▸ List.mem_append_left _ inPast)
    · exact ⟨(h.indexed _ old).indexed,geom⟩
    exact h.indexed _ (r.split.symm ▸ List.mem_append_right _ (List.mem_cons_of_mem _ inTail))
  graftEq := by rw [List.filterMap_append,h.graftEq,batchExact,r.jobs]
  groups := h.groups
  sweep := h.sweep
  query := by rw [r.lookups];exact h.query
  out := h.out
  outEq := h.outEq
  outCalls := h.outCalls
  outAxis := h.outAxis
  outLink := h.outLink
  inside := h.inside
  inEq := h.inEq
  inCalls := h.inCalls
  inAxis := h.inAxis
  inLink := h.inLink

variable [IntModule P] [DecidableEq P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] [OrderedAdd P]
  {s z : Store F} {u : Input F P} {v : Book F P}
  {b : Nat}

def append (v : Book F P) (bs : List Batch) : Book F P :=
  {v with log := {v.log with edits:=v.log.edits++bs.map (opcode F)}}

theorem grows (v : Book F P) (bs : List Batch) :
    Extends v (append v bs) ∧ size (append v bs)=size v+bs.length := by
  refine ⟨⟨rfl,⟨_,rfl⟩,List.prefix_refl _,List.prefix_refl _,List.prefix_refl _⟩,?_⟩
  simp only [size,append,List.length_append,List.length_map]
  omega

theorem budgeted (low : width s<b) (p : run s (bs.map (opcode F))=some z) :
    FiveStoreBudget.run b s (bs.map (opcode F))=some (z,0) := by
  induction bs generalizing s z with
  | nil =>
    cases p
    rfl
  | cons x xs ih =>
    simp only [List.map_cons,run] at p
    cases edge : step s (opcode F x) with
    | none => rw [edge] at p; contradiction
    | some y =>
      rw [edge,Option.bind_some] at p
      have by1 := FiveStoreBudget.step_budget edge
      rw [(neutral x (F:=F)).2.2.1,Nat.add_zero] at by1
      have hy := Nat.lt_of_le_of_lt by1 low
      have move : tick b s (opcode F x)=some (y,0) := by
        unfold tick
        rw [edge,Option.map_some]
        have ok : ¬(0<b ∧ b≤width y) := fun h=>Nat.not_le_of_lt hy h.2
        simp only [FiveStoreBudget.rotate,ite_eq_right ok,
          (neutral x (F:=F)).2.2.2,Nat.add_zero]
      rw [List.map_cons,FiveStoreBudget.run,move,Option.bind_some,ih hy p,Option.map_some]
      rfl

theorem runMore {s y z : Store F} {b j k : Nat} {as bs : List (Op F)}
    (a : FiveStoreBudget.run b s as=some (y,j)) (d : FiveStoreBudget.run b y bs=some (z,k)) :
    FiveStoreBudget.run b s (as++bs)=some (z,j+k) := by
  induction as generalizing s j with
  | nil =>
    cases a
    simpa only [List.nil_append,Nat.zero_add] using d
  | cons o os ih =>
    rw [FiveStoreBudget.run] at a
    cases e : tick b s o with
    | none => rw [e] at a; contradiction
    | some q =>
      obtain ⟨v,r⟩ := q
      rw [e,Option.bind_some] at a
      cases e' : FiveStoreBudget.run b v os with
      | none => rw [e'] at a;contradiction
      | some v0 =>
        obtain ⟨v',r'⟩ := v0
        rw [e',Option.map_some] at a
        cases a
        rw [List.cons_append,FiveStoreBudget.run,e,Option.bind_some,ih e',Option.map_some,Nat.add_assoc]

theorem certified (h : Schedule (lines u.m u.n) (physical u.n) v.log)
    {c : Search (Lex P)} (r : Receipt h.searches c)
    {owner : Nat→Nat} (geom : Visits (physical u.n) owner [] (c.jobs++bs))
    (allowed : Separate FiveStoreLayout.empty (v.log.edits++bs.map (opcode F)))
    (old : held u.n v s) (low : width s<FiveBound.width u.n)
    (steps : run s (bs.map (opcode F))=some z) :
    Linked u (append v bs) h.record ∧
    Certified u.m u.n (append v bs) ∧ held u.n (append v bs) z ∧
    Extends v (append v bs) := by
  let next := schedule h r geom allowed
  have p := budgeted low steps
  have save : held u.n (append v bs) z := by
    unfold held at old ⊢
    change FiveStoreBudget.run _ (FiveStore.initial v.initial) (v.log.edits++bs.map (opcode F))=some (z,v.resets)
    simpa only [Nat.add_zero] using runMore old p
  exact ⟨⟨next,rfl⟩,⟨⟨next⟩,z,save⟩,save,(grows v bs).1⟩

#print axioms schedule
#print axioms certified
end PortCue
