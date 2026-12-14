import PortDispatchSteps

/-!
Transport of actual prefix certificates. Ordinary rank operations, either
kind of retirement, and manual flushes require no new sweep, graft or
search witness. A separately charged probe appends a genuine one-cell
sweep. The only accounting input is a fresh local reservation, never a
global bound on updates or reads.
-/
namespace PortSnoc
open Lean.Grind PortTrace
open FiveStore (Op)
open FiveStoreBudget (credit)
open FiveAdaptive (Log)
open FiveStoreLayout (Separate Allowed)
open FiveSchedule (batch)

variable {F Q O : Type} {g N : Nat} {l : Log F Q O}

theorem plain {ops extra : List (Op F)} {p : FiveStoreLayout.Book}
    (h : Separate p ops) (safe : ∀ o∈extra, batch o=none) :
    Separate p (ops++extra) := by
  induction ops generalizing p with
  | nil =>
    induction extra generalizing p with
    | nil => trivial
    | cons o tail ih =>
      have ok := safe o List.mem_cons_self
      have a : Allowed p o := by cases o <;> simp_all only [batch,Allowed,reduceCtorEq]
      exact ⟨a,ih (p:=FiveStoreLayout.record p o)
        (fun _ e => safe _ (List.mem_cons_of_mem _ e)) True.intro⟩
  | cons o ops ih =>
    exact ⟨h.1,ih h.2⟩

def label : List (Op F) → List Ticket → List (Annotation F)
  | o::ops,t::ts => ⟨o,t,0⟩ :: label ops ts
  | _,_ => []

theorem attach {ops : List (Op F)} {ts : List Ticket}
    (uniform : ∀ o∈ops, credit o=1) (same : ops.length=ts.length) :
    (label ops ts).map Annotation.op=ops ∧
    (label ops ts).flatMap rankSlot=ts ∧
    (label ops ts).flatMap stageSlot=[] ∧
    ∀ o∈ops, batch o=none := by
  induction ops generalizing ts with
  | nil =>
    cases ts with
    | nil => simp [label]
    | cons => simp at same
  | cons o ops ih =>
    cases ts with
    | nil => simp at same
    | cons t ts =>
      obtain ⟨a,b,d,e⟩ :=
        ih (fun _ h => uniform _ (List.mem_cons_of_mem _ h)) (Nat.succ.inj same : ops.length=ts.length)
      have one := uniform o List.mem_cons_self
      have slot : rankSlot (⟨o,t,0⟩ : Annotation F)=[t] ∧
          stageSlot (⟨o,t,0⟩ : Annotation F)=[] ∧ batch o=none := by
        cases o <;> simp [credit,rankSlot,stageSlot,batch] at one ⊢
      simp only [label,List.map_cons,List.flatMap_cons,a,b,d,slot.1,slot.2.1,
        List.cons_append,List.nil_append]
      exact ⟨True.intro,True.intro,True.intro,fun z hz => (List.mem_cons.mp hz).elim (fun h => h ▸ slot.2.2) (e z)⟩

theorem snocDistinct {A : Type} {xs : List A} {a : A} (d : xs.Nodup) (ne : a∉xs) :
    (xs++[a]).Nodup := by
  refine List.nodup_append.mpr ⟨d,by simp,?_⟩
  intro b hb k hk eq
  obtain rfl := List.mem_singleton.mp hk
  exact ne (eq ▸ hb)

theorem appendCovered {A : Type} {xs ys : List A} (h : Covered xs ys) (tail : List A) :
    Covered (xs++tail) (ys++tail) := by
  obtain ⟨rest,perm⟩ := h
  refine ⟨rest,?_⟩
  rw [List.append_assoc]
  apply List.Perm.trans (List.Perm.append_left xs List.perm_append_comm)
  rw [←List.append_assoc]
  exact perm.append_right _

variable [Field F] [DecidableEq F] [IntModule Q] [DecidableEq Q] [LE Q] [DecidableLE Q]

def appendEdits (h : Schedule g N l) (extra : List (Op F)) (tags : List (Annotation F))
    (ops : tags.map Annotation.op=extra)
    (valid : SeparateTickets (h.edits++tags) (reservations h.record h.exchange))
    (safe : ∀ o∈extra, batch o=none) :
    Schedule g N {l with edits:=l.edits++extra} where
  record := h.record
  valid := h.valid
  exchange := h.exchange
  exchangeOK := h.exchangeOK
  edits := h.edits++tags
  editEq := by simp only [List.map_append,h.editEq,ops]
  tickets := valid
  layout := plain h.layout safe
  searches := h.searches
  eventEq := h.eventEq
  indexed := h.indexed
  graftEq := by
    simp only [List.filterMap_append,List.filterMap_eq_nil_iff.mpr safe,List.append_nil,h.graftEq]
  groups := h.groups
  sweep := h.sweep
  query := h.query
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

def ranks (h : Schedule g N l) (ops : List (Op F)) (ts : List Ticket)
    (uniform : ∀ o∈ops, credit o=1) (same : ops.length=ts.length)
    (fresh : (h.edits.flatMap rankSlot++ts).Nodup)
    (pool : ts ⊆ reservations h.record h.exchange) :
    Schedule g N {l with edits:=l.edits++ops} :=
  let lab := attach uniform same
  appendEdits h ops (label ops ts) lab.1 (by
    unfold SeparateTickets
    rw [List.flatMap_append,List.flatMap_append,lab.2.1,lab.2.2.1,List.append_nil]
    exact ⟨fresh,List.append_subset.mpr ⟨h.tickets.2.1,pool⟩,h.tickets.2.2⟩) lab.2.2.2

def rank (h : Schedule g N l) (o : Op F) (t : Ticket)
    (one : credit o=1) (new : t ∉ h.edits.flatMap rankSlot)
    (ticket : t ∈ reservations h.record h.exchange) :
    Schedule g N {l with edits:=l.edits++[o]} :=
  ranks h [o] [t] (by simpa) rfl (snocDistinct h.tickets.1 new) (by simpa)

def reset (h : Schedule g N l) (i : Nat)
    (new : i ∉ h.edits.flatMap stageSlot) (lo : i<3) :
    Schedule g N {l with edits:=l.edits++[.reset]} :=
  appendEdits h [.reset] [⟨.reset,(0,0,0),i⟩] rfl (by
    simp only [SeparateTickets,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      rankSlot,stageSlot,List.append_nil]
    exact ⟨h.tickets.1,h.tickets.2.1,snocDistinct h.tickets.2.2.1 new,
      List.append_subset.mpr ⟨h.tickets.2.2.2,by simpa⟩⟩)
    (by simp [batch])

def probe (h : Schedule g N l) (key : Ticket × Nat) (i j : Nat)
    (new : key∉h.groups.map Sweep.key)
    (pool : key∈sweepKeys N (reservations h.record h.exchange)) (bound : j<N) :
    Schedule g N {l with queries:=l.queries++[(i,j)]} where
  record := h.record
  valid := h.valid
  exchange := h.exchange
  exchangeOK := h.exchangeOK
  edits := h.edits
  editEq := h.editEq
  tickets := h.tickets
  layout := h.layout
  searches := h.searches
  eventEq := h.eventEq
  indexed := h.indexed
  graftEq := h.graftEq
  groups := h.groups++[⟨key,true,i,[j]⟩]
  sweep := by
    constructor
    · rw [List.map_append]
      exact snocDistinct h.sweep.once new
    · rw [List.map_append]
      exact List.append_subset.mpr ⟨h.sweep.localKey,by simpa⟩
    intro x hx
    rcases List.mem_append.mp hx with he|he
    · exact h.sweep.coords x he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨by simp,by simpa⟩
  query := by
    rw [List.flatMap_append,←List.append_assoc]
    exact appendCovered h.query [(i,j)]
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

#print axioms ranks
#print axioms rank
#print axioms reset
#print axioms probe
end PortSnoc
