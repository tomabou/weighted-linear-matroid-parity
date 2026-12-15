import WordGrowRosterPlan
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
variable {l:Labels} {e₃:Expr} {h:Mem b} {ρ:Env b}

theorem slotE (a:Reads h ρ e₁ i) (c:Reads h ρ e₂ j) (d:Reads h ρ e₃ k):
    Reads h ρ (.load .gram e₁ e₂ e₃) (get h .gram i j k):=by
  obtain ⟨_,x,p⟩:=a
  obtain ⟨_,y,q⟩:=c
  obtain ⟨_,z,t⟩:=d
  exact ⟨_,.load x y z,by rw [load];omega⟩

theorem loadE (a:Ask H e₁ i) (c:Ask H e₂ j) (d:Ask H e₃ k) (eq:get H.main .gram i j k=z):
    Ask H (.load .gram e₁ e₂ e₃) z:=by
  intro G f
  rw [←eq,←f.main]
  exact slotE (a _ f) (c _ f) (d _ f)

theorem Stage.stored (v:Stage H D N l) (le:i≤32) (eq:get H.main .gram 27 31 i=z):Ask H (saved i) z:=
  loadE (literal v.fixed (by decide : 27≤32)) (literal v.fixed (by decide : 31≤32))
    (literal v.fixed le) eq

theorem Stage.ret (v:Stage H D N l) (le:i≤32) (eq:get H.main .gram 27 31 i=j)
    (slot:get H.main .gram 27 13 j=z) (sz:z<N) (sm:Small b (D+49*N)):
    Ask H (retired i) (Pane.address D N z):=by
  have a:Ask H (lookup i) z:=loadE (literal v.fixed (by decide : 27≤32))
    (literal v.fixed (by decide : 13≤32)) (v.stored le eq) slot
  exact add v.base (times (literal v.fixed (by decide : 3≤32)) a (sm.down (by omega)))
    (sm.down (by omega))

theorem Stage.top (v:Stage H D N l):Ask H high l.top:=
  loadE (literal v.fixed (by decide : 13≤32)) (fun _ _=>.zero)
    (literal v.fixed (by decide : 6≤32)) v.data.top

theorem Stage.real (v:Stage H D N l):Ask H reals (l.basis+l.nonbasis):=
  loadE (literal v.fixed (by decide : 13≤32)) (fun _ _=>.zero)
    (literal v.fixed (by decide : 8≤32)) v.data.reals

theorem Stage.basis (v:Stage H D N l):Ask H baseP l.basis:=
  loadE (literal v.fixed (by decide : 13≤32)) (fun _ _=>.zero)
    (literal v.fixed (by decide : 7≤32)) v.data.basis

theorem Stage.live (v:Stage H D N l):Ask H Consult.Track.Flow.Fuse.Stage.count l.fresh:=
  loadE (literal v.fixed (by decide : 5≤32)) (fun _ _=>.zero)
    (literal v.fixed (by decide : 9≤32)) v.data.fresh

theorem Stage.skip (v:Stage H D N l) (sm:Small b (D+49*N)):Ask H (scaleN 3) (D+14*N):=by
  rw [show D+14*N=D+11*N+3*N by omega]
  exact v.scale (by decide) sm

theorem Stage.whenHot (v:Stage H D N l) (fits:FitsN l N) (sm:Small b (D+49*N))
    (ht:Ask H e z):Ask H (active e) (if l.hot then z else D+14*N):=by
  have cl:=fits.counts
  have fr:=fits.new
  intro G j
  have e:=Reads.diff (j.keep v.fixed) (v.stored (by decide : 0≤32) v.data.old _ j)
    (v.live _ j) (sm.down (by omega)) (sm.down (by omega))
  by_cases h:l.hot
  · rw [ite_eq_left h]
    rw [show (l.old:Int)-l.fresh=0 by unfold Labels.hot at h;omega] at e
    exact e.yes (ht _ j)
  rw [ite_eq_right h]
  exact e.no (by unfold Labels.hot at h;omega) (v.skip sm _ j)

theorem Stage.tips (v:Stage H D N l) (fits:FitsN l N) (sm:Small b (D+49*N)):
    Ask H rowLabel l.row ∧ Ask H colLabel l.col:=by
  have tip:=v.stored (by decide : 5≤32) v.data.tip
  have bud:=add tip (e₂:=.reg .labels) (j:=1) (fun _ j=>.reg (j.keep v.fixed).one)
    (sm.down (by have:=fits.tip;omega))
  have eval (G:File b) (j:Hold H G):
      Reads G.main G.env rowLabel l.row ∧ Reads G.main G.env colLabel l.col:=by
    have dir:Reads G.main G.env compass (if l.left then 0 else 1):=by
      rw [←v.data.side,←j.main]
      exact slotE (literal v.fixed (by decide : 8≤32) G j)
        (literal v.fixed (by decide : 14≤32) G j)
        (v.stored (by decide : 3≤32) v.data.parent G j)
    cases s:l.left
    · rw [s] at dir
      simp only [Labels.row,Labels.col,s,Bool.false_eq_true,ite_false]
      exact ⟨dir.no (by decide) (bud _ j),dir.no (by decide) (tip _ j)⟩
    rw [s] at dir
    simp only [Labels.row,Labels.col,s,ite_true]
    exact ⟨dir.yes (tip _ j),dir.yes (bud _ j)⟩
  exact ⟨fun G j=>(eval G j).1,fun G j=>(eval G j).2⟩

#print axioms Stage.whenHot
#print axioms Stage.tips
end WordAudit.Foreign.Weave.Roster
