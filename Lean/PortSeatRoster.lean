import PortSeatFill
/-! Recompute row/column classes from arbitrary post-alias raw streams. -/
namespace PortSeat
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open ForestLine.Executable (Book Frontline Shelf Desk)
open PortChart.Replay (Untouched hop hopRun jumped)
open PortGauge.Form (Raw Patch fixed)
open PortGauge.Trim (rawMove Region)
open PortArm.Stack (Keep)
open PortRoster (Roster Layout Slot Encoded Shows)
set_option maxHeartbeats 1400000
set_option maxRecDepth 4800
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E H J K L M N R S T U V W X Y Z : Nat}
  {xs ys rs cs : List Nat} {f : Frontline F P} {a : Desk F P} {g : Shelf F}
  {p₀ : Region}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P}

def paint := (wipe 0 ;;ₚ writeGroup 15 16 2) ;;ₚ writeGroup 14 15 1

theorem paintRun (sc : Scalars P) (u : Input F P)
    (raw : Raw x X (rs++cs)) (bounded : ∀i∈rs++cs,i<N)
    (lo : 49≤T) (hi : T+N≤X)
    (size : x.index 1=N) (base : x.index 12=T)
    (init : x.index 14=X) (mid : x.index 15=X+rs.length)
    (last : x.index 16=X+rs.length+cs.length) :
    ∃y,Runs sc u paint x y ((rs++cs).length*(4*N+8)+5*N+10) ∧
      Patch x y T (T+N) ∧ ∀i<N,y.index (T+i)=(PortRoster.initial rs cs i).code := by
  obtain ⟨rw₀,cl₀⟩:=splitRaw raw
  obtain ⟨v,m,f,data⟩:=wipeRun sc u 0 lo base size
  obtain ⟨w,q,g,c⟩:=groupRun sc u 2 (cl₀.keep f (by omega) (by omega))
    (fun _ k=>bounded _ (List.mem_append_right _ k)) lo (by omega)
    ((f.low lo (by decide) (by decide)).trans base)
    ((f.low lo (by decide) (by decide)).trans mid)
    ((f.low lo (by decide) (by decide)).trans last) (by decide)
  have fg := f.trans g
  obtain ⟨y,p,h,r⟩:=groupRun sc u 1 (rw₀.keep fg (by omega) (by omega))
    (fun _ k=>bounded _ (List.mem_append_left _ k)) lo hi
    ((fg.low lo (by decide) (by decide)).trans base)
    ((fg.low lo (by decide) (by decide)).trans init)
    ((fg.low lo (by decide) (by decide)).trans mid) (by decide)
  refine ⟨y,((m.seq q).seq p).mono ?_,fg.trans h,?_⟩
  · rw [List.length_append,Nat.add_mul];omega
  intro i l
  rw [r _ l,c _ l,data _ l]
  by_cases e : i∈rs <;> by_cases d : i∈cs <;> simp [e,d,PortRoster.initial,Slot.code]

open PortGauge.Reroll (locate locateRun controlFloor control)
def roster (t : Table) := (PortRoster.prep t ;;ₚ locate t) ;;ₚ paint

structure Rank (t : Table) (u : Input F P) (p : Region) (x : Ctrl F P) (g : Shelf F) : Prop where
  lay : Layout t u x
  size : x.index 1=physical u.n
  ctrl : PortGauge.Trim.Words x (control t u.n) p
  above : extent t u+physical u.n≤p.X
  split : p.Y=p.X+g.rows.length
  last : p.V=p.Y+g.cols.length
  names : Raw x p.X g.axes
  bounded : ∀i∈g.axes,i<physical u.n
  clear : g.axes.Nodup

theorem Rank.small (h : Rank t u p₀ x g) : g.axes.length≤physical u.n := by
  rw [←(PortBitmap.perm h.clear h.bounded).length_eq]
  exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_range];exact Nat.le_refl _)

def cost (N : Nat) := N*(4*N+8)+101*N+54

theorem rosterRun (sc : Scalars P) (h : Rank t u p₀ x g) :
    ∃y,Runs sc u (roster t) x y (cost (physical u.n)) ∧
      Keep x y 10 39 (extent t u) (extent t u+physical u.n) ∧
      Encoded t u (PortRoster.initial g.rows g.cols) y ∧
      Shows (physical u.n) (PortRoster.initial g.rows g.cols) false g.rows g.cols := by
  obtain ⟨v,r,f,a⟩ := PortRoster.prepRun sc h.lay
  have lo := controlFloor t u.n
  have c := h.ctrl
  have ptrs : PortGauge.Reroll.Pointers v (control t u.n) p₀.T p₀.X p₀.Y p₀.V :=
    ⟨(f.same _ (by omega)).trans c.rows,(f.same _ (by omega)).trans c.labels,
      (f.same _ (by omega)).trans c.colLabels,(f.same _ (by omega)).trans c.endLabels⟩
  obtain ⟨z,s,b,_,_,p,q,k,e,_⟩:=locateRun sc u ptrs ((f.same 1 (by decide)).trans h.size)
  have low : 49≤extent t u := by
    have lm := StencilPivotWindow.ceiling t
    have g := PortRoster.regions t u
    obtain ⟨_,_,_,_,_,_⟩:=g
    omega
  have base : z.index 12=extent t u := e.trans a.memory
  have faint : Untouched x z 10 39 :=
    ⟨fun i l=>(b.same i (by omega)).trans (f.same i (by omega)),b.field.trans f.field,
      b.val.trans f.val,b.res.trans f.res⟩
  have raw := rawMove (y:=z) h.names
    (fun i l _=>faint.same _ (by have := h.above;omega))
  obtain ⟨y,v₁,d,data⟩:=paintRun sc u (rs:=g.rows) (cs:=g.cols) raw h.bounded low h.above
    ((faint.same 1 (by decide)).trans h.size) base p (q.trans h.split)
    (by rw [k,h.last,h.split])
  refine ⟨y,((r.seq s).seq v₁).mono ?_,⟨?_,d.field.trans faint.field,d.val.trans faint.val,
    d.result.trans faint.res⟩,data,PortRoster.full _ ?_⟩
  · have small : (g.rows++g.cols).length≤physical u.n := h.small
    have b₁:=Nat.mul_le_mul_right (4*physical u.n+8) small
    unfold cost physical at *;omega
  · intro i l u
    exact (d.ix _ (by unfold fixed;omega) u).trans (faint.same i l)
  intro i l j
  exact (List.nodup_append.mp h.clear).2.2 i l i j rfl

#print axioms paintRun
#print axioms Rank.small
#print axioms rosterRun

end PortSeat
