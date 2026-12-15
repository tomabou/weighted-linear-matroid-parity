import PortBirth

/-! Sparse releases consume two different lanes of each newly absorbed
child. A preceding creation rank spends a disjoint (tag 1) ticket. -/
namespace PortPulseRetire
open Lean.Grind PortLedger PortTrace
open FiveAdaptive (Log)
open FiveStore (Op)
open FiveStoreBudget (credit)

variable {F Q O : Type} {g N i j k n : Nat} {v : Log F Q O} {d e : Record}
    {x : Exchange} {o : Op F} {ds : List Nat}

def edge (d : Record) := absorbed d + expanded d

theorem sparse : (0,i,j) ∈ reservations d x ↔ i<edge d ∧ j<2 := by
  simp [reservations,PortBirth.slot,edge]

def tags (i : Nat) : Nat → List Ticket
  | 0 => []
  | n+1 => (0,i,0)::(0,i,1)::tags (i+1) n

theorem tagged (i n : Nat) : (tags i n).length=2*n ∧
    ∀ t∈tags i n, ∃ k j, t=(0,k,j) ∧ i≤k ∧ k<i+n ∧ j<2 := by
  induction n generalizing i with
  | zero => simp [tags]
  | succ n ih =>
    rw [tags]
    constructor
    · rw [List.length_cons,List.length_cons,(ih _).1];omega
    intro t p
    rcases List.mem_cons.mp p with rfl|q
    · exact ⟨i,0,rfl,by omega,by omega,by decide⟩
    rcases List.mem_cons.mp q with rfl|z
    · exact ⟨i,1,rfl,by omega,by omega,by decide⟩
    obtain ⟨k,j,h,l,u,r⟩ := (ih _).2 t z
    exact ⟨k,j,h,by omega,by omega,r⟩

theorem distinct (i n : Nat) : (tags i n).Nodup := by
  induction n generalizing i with
  | zero => exact .nil
  | succ n ih =>
    have later (b : Nat) : (0,i,b)∉tags (i+1) n := by
      intro m
      obtain ⟨k,j,eq,low,_⟩ := (tagged (i+1) n).2 _ m
      have h := (Prod.mk.inj (Prod.mk.inj eq).2).1
      omega
    exact List.nodup_cons.mpr ⟨fun p=>(List.mem_cons.mp p).elim (by simp) (later 0),
      List.nodup_cons.mpr ⟨later 1,ih _⟩⟩

def ops (F : Type) (ds : List Nat) : List (Op F) :=
  ds.flatMap (fun d=>[.retireRow d,.retireCol d])

theorem len (F : Type) (ds : List Nat) : (ops F ds).length=2*ds.length := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    change (Op.retireRow d::Op.retireCol d::ops F ds).length=_
    rw [List.length_cons,List.length_cons,ih,List.length_cons];omega

theorem ranks (m : o∈ops F ds) : credit o=1 := by
  obtain ⟨i,_,p⟩ := List.mem_flatMap.mp m
  rcases List.mem_cons.mp p with rfl|p
  · rfl
  rw [List.mem_singleton.mp p];rfl

variable [Field F] [DecidableEq F] [IntModule Q] [DecidableEq Q] [LE Q] [DecidableLE Q]

def Vacant (h : Schedule g N v) (i : Nat) :=
  ∀ k, i≤k → ∀ j, (0,k,j)∉h.edits.flatMap rankSlot

theorem stock (h : Schedule g N v) : Vacant h (edge h.record) :=
  fun _ le _ hit=>Nat.not_lt_of_ge le (sparse.mp (h.tickets.2.1 hit)).1

theorem fresh (h : Schedule g N v) (idle : Vacant h i) (n : Nat) :
    (h.edits.flatMap rankSlot ++ tags i n).Nodup := by
  refine List.nodup_append.mpr ⟨h.tickets.1,distinct _ _,?_⟩
  rintro t m u q rfl
  obtain ⟨k,j,rfl,lo,_⟩ := (tagged _ _).2 t q
  exact idle k lo j m

def release (h : Schedule g N v) (idle : Vacant h i) (ds : List Nat)
    (space : i+ds.length≤edge h.record) :
    Schedule g N {v with edits:=v.edits++ops F ds} :=
  PortSnoc.ranks h (ops F ds) (tags i ds.length) (fun _ m=>ranks m)
    ((len F ds).trans (tagged _ _).1.symm) (fresh h idle _) (by
      intro t m
      obtain ⟨k,j,rfl,_,u,hi⟩ := (tagged _ _).2 t m
      exact sparse.mpr ⟨Nat.lt_of_lt_of_le u space,hi⟩)

theorem unspent (h : Schedule g N v) (valid : Valid g e) (start : e.start=h.record.start)
    (up : created e=created h.record+1) (extra : PortBirth.Grow h.record e)
    (o : Op F) (one : credit o=1) :
    Vacant (PortBirth.issue h valid start up extra o one) (edge h.record) := by
  intro k le j
  change (0,k,j)∉(h.edits++[Annotation.mk o (PortBirth.ticket (created h.record)) 0]).flatMap rankSlot
  rw [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  intro mem
  rcases List.mem_append.mp mem with old|q
  · exact stock h k le j old
  cases o <;> simp [rankSlot,PortBirth.ticket] at q

#print axioms release
#print axioms unspent
end PortPulseRetire
