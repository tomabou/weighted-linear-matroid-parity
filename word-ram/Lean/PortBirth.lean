import PortSnoc

/-! Finalizing a provisional scan. Reattaching an event label does not
change any concrete read, graft, search axis, probe multiplicity or
booked ticket. Previously issued tickets stay available, and renewing
the final forest may give new tickets. -/
namespace PortBirth
open Lean.Grind PortTrace PortLedger
open FiveAdaptive (Log)
open FiveStore (Op)
open FiveStoreBudget (credit)

variable {F Q O : Type} {g N : Nat} {l : Log F Q O} {d e : Record}
  {x : Exchange} {u v w i j : Nat}

def ticket (i : Nat) : Ticket := (1,i,0)

theorem slot {a b : Nat} : (a,i,j) ∈ slots b u w ↔ a=b ∧ i<u ∧ j<w := by
  constructor
  · intro h
    obtain ⟨⟨m,n⟩,h,eq⟩ := List.mem_map.mp h
    cases eq
    exact ⟨rfl,List.mem_range.mp (FiveScan.inside.mp h).1,List.mem_range.mp (FiveScan.inside.mp h).2⟩
  rintro ⟨rfl,hi,hj⟩
  exact List.mem_map.mpr ⟨(i,j),FiveScan.inside.mpr ⟨List.mem_range.mpr hi,List.mem_range.mpr hj⟩,rfl⟩

theorem reserved : ticket i ∈ reservations d x ↔ i<created d := by
  simp [ticket,reservations,slot]

theorem wider (tag w : Nat) (h : u≤v) : slots tag u w ⊆ slots tag v w := by
  rintro ⟨a,i,j⟩ h'
  exact slot.mpr ⟨(slot.mp h').1,Nat.lt_of_lt_of_le (slot.mp h').2.1 h,(slot.mp h').2.2⟩

theorem cat {A : Type} {a b c d : List A} (h : a⊆b) (k : c⊆d) : a++c⊆b++d :=
  List.append_subset.mpr ⟨fun _ z=>List.mem_append_left _ (h z),fun _ z=>List.mem_append_right _ (k z)⟩

structure Grow (d e : Record) : Prop where
  out : d.out.length=e.out.length
  inside : d.localEvents.length=e.localEvents.length
  owners : absorbed d + expanded d ≤ absorbed e + expanded e
  drops : expanded d ≤ expanded e
  parents : d.inside.length ≤ e.inside.length
  last : (cuts d.last).length ≤ (cuts e.last).length

theorem Grow.retain (h : Grow d e) (more : created d≤created e) :
    reservations d x ⊆ reservations e x :=
  cat (cat (cat (cat (cat (cat (cat (cat (wider 0 2 h.owners) (wider 1 5 more))
    (wider 2 5 h.drops)) (wider 3 2 h.parents)) (List.Subset.refl _))
    (wider 5 2 h.parents)) (wider 6 4 h.parents)) (wider 7 2 h.last)) (List.Subset.refl _)

theorem exchange (h : Balanced g d x) (more : created d≤created e)
    (start : e.start=d.start) (parents : d.inside.length≤e.inside.length) :
    Balanced g e x := by
  refine ⟨h.1,h.2.1,fun i p=>List.mem_range.mpr ?_⟩
  have z := List.mem_range.mp (h.2.2 p)
  unfold names at z ⊢
  rw [start]
  omega

theorem swept {a b : List Ticket} (less : a⊆b) : sweepKeys N a ⊆ sweepKeys N b := by
  rintro ⟨t,i⟩ p
  obtain ⟨l,r⟩ := FiveScan.inside.mp p
  exact FiveScan.inside.mpr ⟨cat less (List.Subset.refl _) l,r⟩

def events (d : Record) := d.out.map Outside.event ++ [.idle] ++ d.localEvents

def assign (ss : List (Search Q)) (es : List Event) :=
  List.zipWith (fun s e => {s with event:=e}) ss es

variable [IntModule Q] [DecidableEq Q]

theorem assign_eq {ss : List (Search Q)} {es : List Event}
    (len : ss.length=es.length) (ok : ∀ s∈ss, Good N s) :
    (assign ss es).map Search.event=es ∧
    (∀ s∈assign ss es, Good N s) ∧
    (assign ss es).flatMap Search.jobs=ss.flatMap Search.jobs ∧
    (assign ss es).flatMap Search.reads=ss.flatMap Search.reads := by
  induction ss generalizing es with
  | nil =>
    cases es
    · exact ⟨rfl,by simp [assign],rfl,rfl⟩
    contradiction
  | cons s ss ih =>
    cases es with
    | nil => contradiction
    | cons e es =>
      obtain ⟨a,b,c,d⟩ := ih (es:=es) (Nat.succ.inj len)
        (fun _ h=>ok _ (List.mem_cons_of_mem _ h))
      change (Search.event _ :: _)=_ ∧ _
      refine ⟨congrArg (List.cons e) a,?_,congrArg (List.append s.jobs) c,
        congrArg (List.append s.reads) d⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl|h
      · have g := ok _ List.mem_cons_self
        exact ⟨g.indexed,g.graft⟩
      exact b _ h

variable [Field F] [DecidableEq F] [LE Q] [DecidableLE Q]

theorem retag (h : Schedule g N l) (grow : Grow h.record e) :
    (assign h.searches (events e)).map Search.event=events e ∧
    (∀ s∈assign h.searches (events e), Good N s) ∧
    (assign h.searches (events e)).flatMap Search.jobs=h.searches.flatMap Search.jobs ∧
    (assign h.searches (events e)).flatMap Search.reads=h.searches.flatMap Search.reads := by
  refine assign_eq ?_ h.indexed
  rw [←List.length_map (f:=Search.event),h.eventEq]
  simp only [events,List.length_append,List.length_map,grow.out,grow.inside]

def rebind (h : Schedule g N l) (valid : Valid g e) (start : e.start=h.record.start)
    (more : created h.record≤created e) (extra : Grow h.record e) :
    Schedule g N l where
  record := e
  valid := valid
  exchange := h.exchange
  exchangeOK := exchange h.exchangeOK more start extra.parents
  edits := h.edits
  editEq := h.editEq
  tickets := ⟨h.tickets.1,fun _ h' => extra.retain more (h.tickets.2.1 h'),h.tickets.2.2⟩
  layout := h.layout
  searches := assign h.searches (events e)
  eventEq := (retag h extra).1
  indexed := (retag h extra).2.1
  graftEq := h.graftEq.trans (retag h extra).2.2.1.symm
  groups := h.groups
  sweep := ⟨h.sweep.once,fun _ h'=>swept (extra.retain more) (h.sweep.localKey h'),h.sweep.coords⟩
  query := by rw [(retag h extra).2.2.2];exact h.query
  out := h.out
  outEq := h.outEq
  outCalls := h.outCalls.trans extra.out
  outAxis := h.outAxis
  outLink := h.outLink
  inside := h.inside
  inEq := h.inEq
  inCalls := h.inCalls.trans extra.inside
  inAxis := h.inAxis
  inLink := h.inLink

/-- The new ticket did not exist in the old reservation pool. -/
theorem fresh (h : Schedule g N l) : ticket (created h.record)∉h.edits.flatMap rankSlot :=
  fun p=>Nat.lt_irrefl _ (reserved.mp (h.tickets.2.1 p))

def issue (h : Schedule g N l) (valid : Valid g e) (start : e.start=h.record.start)
    (up : created e=created h.record+1) (extra : Grow h.record e)
    (o : Op F) (one : credit o=1) : Schedule g N {l with edits:=l.edits++[o]} :=
  PortSnoc.rank (rebind h valid start (by omega) extra) o (ticket (created h.record))
    one (fresh h) (reserved.mpr (show created h.record<created e by omega))

#print axioms reserved
#print axioms retag
#print axioms rebind
#print axioms issue
end PortBirth

