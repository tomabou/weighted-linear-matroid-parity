import WordClockGather
import WordAuditPaper
import WordAuditStroke

namespace WordAudit.Clock.Gather
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
set_option maxHeartbeats 600000
set_option maxRecDepth 2400
variable {s u:Slots} {i j q p k:Nat} {xs:List Nat} {name:Nat→Nat}




variable {lo hi l h d:Nat} {ok:Bool} {filter:Nat→Bool}

def Table (s:Slots) (xs:List Nat) (name:Nat→Nat) (filter:Nat→Bool):=
  ∀j i,xs[j]?=some i→Entry s (s 6+j) (name i) (filter i) (s 8) (s 8+(xs.filter filter).length)

theorem inheritRows (a:Table s (i::xs) name filter)
    (start:u 6=s 6+1) (z:u 8+(xs.filter filter).length=s 8+((i::xs).filter filter).length)
    (less:s 8≤u 8) (keep:∀j,safe j→(j<s 8∨s 8+((i::xs).filter filter).length≤j)→u j=s j)
    (low:16<s 8) : Table u xs name filter:=by
  intro j r hit
  obtain ⟨h,d,e⟩:=a (j+1) r (by simpa using hit)
  have v₀:=e.a₀; have v₁:=e.a₁; have v₂:=e.a₂
  have k1:=keep (s 6+(j+1)) (by unfold safe;omega)
    (by apply Classical.byContradiction; intro hn;exact (e.clean _ (by omega) (by omega)).1 rfl)
  have k2:=keep (h+1) (by unfold safe;omega)
    (by apply Classical.byContradiction; intro hn;exact (e.clean _ (by omega) (by omega)).2.1 rfl)
  have k3:=keep (h+2) (by unfold safe;omega)
    (by apply Classical.byContradiction; intro hn;exact (e.clean _ (by omega) (by omega)).2.2.1 rfl)
  have k4:=keep (d+1) (by unfold safe;omega)
    (by apply Classical.byContradiction; intro hn;exact (e.clean _ (by omega) (by omega)).2.2.2 rfl)
  rw [show u 6+j=s 6+(j+1) by omega]
  refine ⟨h,d,v₀,v₁,v₂,k1.trans e.head,?_,k3.trans e.dest,k4.trans e.value,?_⟩
  · rw [k2,keep 15 (by unfold safe;decide) (.inl (by omega))];exact e.mark
  intro t l h;exact e.clean _ (by omega) (by omega)

open Squeeze (row)

theorem sweep (a:Table s xs name filter) (low:16<s 8) (endAt:s 6+xs.length=s 7):
    ∃u,Paint gather s u (16*xs.length+1) ∧ u 6=s 7 ∧
      u 8=s 8+(xs.filter filter).length ∧
      row u (s 8) name (xs.filter filter) ∧
      u 10=((xs.filter filter).getLast?.map name).getD (s 10) ∧
      ∀j,safe j→(j<s 8∨s 8+(xs.filter filter).length≤j)→u j=s j:=by
  induction xs generalizing s with
  | nil=>
    refine ⟨s,⟨_,.done (by simpa using Nat.le_of_eq endAt.symm),by decide⟩,
      by simpa using endAt,by simp,?_,rfl,fun _ _ _=>rfl⟩
    intro d i h;simp at h
  | cons i xs ih=>
    obtain ⟨t,e,next,chosen,keep⟩:=step_run (a 0 i rfl) low
    have eq:t 8+(xs.filter filter).length=s 8+((i::xs).filter filter).length ∧ s 8≤t 8:=by
      rw [List.filter_cons];cases f:filter i <;> simp [f] at chosen ⊢ <;>omega
    have fixed:∀j,safe j→(j<s 8∨s 8+((i::xs).filter filter).length≤j)→t j=s j:=by
      intro j p m
      apply keep j p
      rw [List.filter_cons] at m
      by_cases f:filter i=true
      · rw [ite_eq_left f,List.length_cons] at m;exact .inl (by omega)
      exact .inr (Bool.eq_false_iff.mpr f)
    have tail:=inheritRows a next eq.1 eq.2 fixed low
    have k7:=fixed 7 (by unfold safe;decide) (.inl (by omega))
    rw [List.length_cons] at endAt ⊢
    obtain ⟨u,g,exit,finish,output,prior,frame⟩:=ih tail (by omega) (by omega)
    refine ⟨u,(Paint.more (i:=6) (j:=7) (by omega) e g).le (by omega),exit.trans k7,finish.trans eq.1,?_,?_,?_⟩
    · rw [List.filter_cons]
      split
      next yes=>
        rw [ite_eq_left yes] at chosen
        intro d j hit
        cases d with
        | zero=>
          have p:i=j:=by simpa using hit
          rw [Nat.add_zero,frame _ (by unfold safe;omega) (.inl (by omega)),chosen.2.1,p]
        | succ d=>
          rw [show s 8+d.succ=t 8+d by omega];exact output d j (by simpa using hit)
      next no=>
        rw [ite_eq_right no] at chosen
        rw [←chosen.1];exact output
    · rw [prior,List.filter_cons]
      split
      next yes=>
        rw [ite_eq_left yes] at chosen
        cases xs.filter filter with
        | nil=>exact chosen.2.2
        | cons j ys=>rfl
      next no=>rw [ite_eq_right no] at chosen;rw [chosen.2]
    intro j p m
    exact (frame j p (by omega)).trans (fixed j p m)

#print axioms sweep
end WordAudit.Clock.Gather
