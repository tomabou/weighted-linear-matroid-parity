import PortCopyParents
import PortTwinPay
/-! Copy operations use exactly two disjoint rank lanes per touched
parent. The run is concatenated with the old actual store run, preserving
the exchange reservation and exposing the exact automatic rebuild count. -/
namespace PortCopyLedger
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortLedger (Record Valid Local history Outside UniqueIn names absorbed expanded created)
open PortTrace (slots rankSlot Schedule Ticket reservations)
open PortBill (lines physical)
open PortPrefix (Book Extends size Certified spent diff)
open PortPivotBook (held)
open PortTwin (ops Output)
open PortBirth (Grow)
open ParityPeelPass (Gate)
open ParityInstall (Tags)
open FiveStore (Store eval)
open FiveStoreBudget (run tick adds)
open TensorBlocks (Table)
set_option maxHeartbeats 1000000
set_option maxRecDepth 4200
set_option linter.unusedSectionVars false

variable {F P : Type} {u : Input F P} {t : Table} {x y : Ctrl F P}
    {N M A J E k i j n d g : Nat} {ps : List (Gate Nat)} {p : Gate Nat}
    {a : Tags Nat} {m : Nat→Nat} {s s₁ s₂ : Store F} {l : Nat}
    {v : Book F P} {z : Record}
variable [Field F] [DecidableEq F]

def assign (v : Book F P) (s : Store F) (a : Tags Nat) (m : Nat→Nat)
    (ps : List (Gate Nat)) (j : Nat) : Book F P :=
  {v with log:={v.log with edits:=v.log.edits++ops a m (eval s) ps},resets:=v.resets+j}

omit [DecidableEq F] in
theorem changes (v : Book F P) (s : Store F) (a : Tags Nat) (m : Nat→Nat)
    (ps : List (Gate Nat)) (j : Nat) :
    Extends v (assign v s a m ps j) ∧ size (assign v s a m ps j)=size v+2*ps.length := by
  refine ⟨⟨rfl,⟨ops a m (eval s) ps,rfl⟩,List.prefix_refl _,List.prefix_refl _,List.prefix_refl _⟩,?_⟩
  simp only [assign,size,List.length_append,(PortTwin.lengths a m (eval s) ps).1]
  omega

theorem concat {b : Nat} {as bs : List (FiveStore.Op F)} (h : run b s as=some (s₁,k))
    (g : run b s₁ bs=some (s₂,j)) : run b s (as++bs)=some (s₂,k+j) := by
  induction as generalizing s k with
  | nil =>
    rw [run] at h
    cases h
    simpa using g
  | cons a as ih =>
    rw [run] at h
    rw [List.cons_append,run]
    cases f : tick b s a with
    | none => rw [f] at h;contradiction
    | some w =>
      rw [f,Option.bind_some] at h
      cases r : run b w.1 as with
      | none => rw [r] at h;contradiction
      | some p =>
        obtain ⟨b,l⟩ := p
        rw [r,Option.map_some] at h
        cases h
        rw [Option.bind_some,ih r,Option.map_some]
        simp only [Nat.add_assoc]

theorem linked (old : held u.n v s) (out : Output t u s s₂ M A J x y a m ps j) :
    held u.n (assign v s a m ps j) s₂ :=
  concat old out.trace

variable [IntModule P] [DecidableEq P] [LE P] [DecidableLE P]

def after (h : Schedule g N v.log) (none : h.record.inside=[])
    (scope : ps.length≤(h.record.out.flatMap Outside.create).length)
    (s : Store F) (a : Tags Nat) (m : Nat→Nat) (j : Nat) :
    Schedule g N (assign v s a m ps j).log :=
  let growth := numbers (g:=g) none scope
  let r := PortBirth.rebind h (valid h.valid ps.length) rfl
    (Nat.le_of_eq growth.2.1.symm) growth.1
  let len := PortTwin.lengths a m (eval s) ps
  PortSnoc.ranks r _ (slots 3 ps.length 2) len.2.2.2
    (by rw [len.1,PortTrace.slot_count,Nat.mul_comm]) (by
      refine List.nodup_append.mpr ⟨h.tickets.1,distinct _,?_⟩
      rintro q hit p res rfl
      rcases q with ⟨tag,i,j⟩
      obtain ⟨rfl,_⟩:=PortBirth.slot.mp res
      have less := (lane _ _ |>.mp (h.tickets.2.1 hit)).1
      rw [none,List.length_nil] at less
      exact Nat.not_lt_zero _ less) (by
      rintro ⟨tag,i,j⟩ hit
      obtain ⟨rfl,l,u⟩ := PortBirth.slot.mp hit
      exact (lane _ _).mpr ⟨Nat.lt_of_lt_of_eq l (count scope).symm,u⟩)

theorem paid (h : Schedule (lines u.m u.n) (physical u.n) v.log)
    (none : h.record.inside=[]) (scope : ps.length≤(h.record.out.flatMap Outside.create).length)
    (old : held u.n v s) (out : Output t u s s₂ M A J x y a m ps j) :
    let v' := assign v s a m ps j
    held u.n v' s₂ ∧ Certified u.m u.n v' ∧
      ∃ w : Schedule (lines u.m u.n) (physical u.n) v'.log,
        w.record=book h.record ps.length ∧ w.exchange=h.exchange := by
  let w:=after h none scope s a m j
  have r:=linked old out
  exact ⟨r,⟨⟨w⟩,s₂,r⟩,w,rfl,rfl⟩

theorem invoice [Std.IsLinearOrder P] [OrderedAdd P] (n : Nat) (v : Book F P) (s : Store F) (a : Tags Nat) (m : Nat→Nat)
    (ps : List (Gate Nat)) (j : Nat) :
    let bill := diff (spent n (assign v s a m ps j)) (spent n v)
    bill.factors=2*ps.length ∧ bill.rebuilds=j := by
  change adds (v.log.edits++ops a m (eval s) ps)-adds v.log.edits=2*ps.length ∧
    v.resets+j-v.resets=j
  have h := (PortTwin.lengths a m (eval s) ps).2.1
  unfold adds at h ⊢
  rw [List.map_append,List.sum_append,h]
  omega

#print axioms changes
#print axioms linked
#print axioms paid
#print axioms invoice
end PortCopyLedger
