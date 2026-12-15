import WordGrowRosterRead
namespace WordAudit.Foreign.Weave.Roster
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary
open Low32 Low32.Chrono Low32.Chrono.Tint
open WordWide (lit)
open Consult.Track.Flow
open Consult.Track.Flow.Fuse.Stage (plus mult scaleN count baseP reals high sheet prepared Crossed moved)
set_option maxHeartbeats 800000
set_option maxRecDepth 6400
set_option linter.unusedSectionVars false
variable {b D N n k i j r z:Nat} {H G J:File b} {e e₁ e₂:Expr}
variable {l:Labels}

theorem mainPlan (v:Stage H D N l) (fit:FitsN l N)
    (bound:D+49*N≤n) (cap:Small b n):
    Bank.Plan H (D+11*N) (37*N) n (l.arr D N) loadFirst:=by
  have sm:=cap.down bound
  have old:=fit.counts
  have top:=fit.top
  have x₀:Ask H (scaleN 4) (D+15*N):=by
    rw [show D+15*N=D+11*N+4*N by omega];exact v.scale (by decide) sm
  have x₁:Ask H scratchAt (D+48*N):=by
    rw [show D+48*N=(D+11*N+32*N)+5*N by omega]
    exact add (v.scale (by decide) sm)
      (times (literal v.fixed (by decide : 5≤32)) v.size (sm.down (by omega))) (sm.down (by omega))
  have x₂:=add x₀ v.basis (sm.down (by omega))
  have countOld:=v.stored (by decide : 0≤32) v.data.old
  have x₃:=add x₀ (add v.basis countOld (sm.down (by omega))) (sm.down (by omega))
  have x₄:=add x₀ (add v.real countOld (sm.down (by omega))) (sm.down (by omega))
  have x₅:=add x₀ (add v.real (add countOld countOld (sm.down (by omega)))
    (sm.down (by omega))) (sm.down (by omega))
  rw [←Nat.add_assoc] at x₃
  rw [show D+15*N+(l.basis+l.nonbasis+l.old)=D+15*N+l.basis+l.old+l.nonbasis by omega] at x₄
  rw [show D+15*N+(l.basis+l.nonbasis+(l.old+l.old))=
    D+15*N+l.basis+l.old+l.nonbasis+l.old by omega] at x₅
  have sr:=fit.row;have sc:=fit.col
  have x₇:=v.ret (by decide : 1≤32) v.data.row v.data.slotR sr sm
  have x₈:=v.ret (by decide : 2≤32) v.data.col v.data.slotC sc sm
  have ptr:Ask H sheet (Pane.address D N l.top):=
    add v.base (times (literal v.fixed (by decide : 3≤32)) v.top (sm.down (by omega)))
      (sm.down (by omega))
  have ptrC:Ask H (.add sheet (lit 3)) (Pane.address D N (l.top+1)):=by
    rw [show Pane.address D N (l.top+1)=Pane.address D N l.top+3 by unfold Pane.address;omega]
    exact add ptr (literal v.fixed (by decide : 3≤32)) (sm.down (by unfold Pane.address;omega))
  have x₉:Ask H (active sheet) (l.newR D N):=v.whenHot fit sm ptr
  have x₁₀:Ask H (active (.add sheet (lit 3))) (l.newC D N):=v.whenHot fit sm ptrC
  have last₀:=v.skip sm
  constructor
  · simp [loadFirst,Bank.Safe]
  intro a t
  simp only [loadFirst,List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals refine ⟨v.fixed.space.down (by decide),by assumption,?_⟩
  all_goals
    simp only [Bank.source,Labels.arr,Labels.newR,Labels.newC,Pane.address,ite_true]
    first | omega | split <;> omega

theorem finalPlan (v:Stage H D N l) (fit:FitsN l N)
    (bound:D+49*N≤n) (cap:Small b n):
    Bank.Plan H (D+11*N) (37*N) n (l.tail D N) loadLast:=by
  have sm:=cap.down bound
  have old:=fit.tip
  have top:=fit.top
  have hr:l.row≤N:=by unfold Labels.row;split<;>omega
  have hc:l.col≤N:=by unfold Labels.col;split<;>omega
  obtain ⟨r,c⟩:=v.tips fit sm
  have v₁:=add (v.skip sm) r (sm.down (by omega))
  have v₂:=add (v.skip sm) c (sm.down (by omega))
  have v₃:=v.top
  constructor
  · simp [loadLast,Bank.Safe]
  intro a h
  simp only [loadLast,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  all_goals refine ⟨v.fixed.space.down (by decide),by assumption,?_⟩
  all_goals simp only [Bank.source,Labels.tail,Pane.key,ite_true,Bool.false_eq_true,ite_false];omega

#print axioms mainPlan
#print axioms finalPlan
end WordAudit.Foreign.Weave.Roster
