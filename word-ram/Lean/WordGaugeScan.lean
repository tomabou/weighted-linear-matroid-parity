import WordGaugeDirect
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7600
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat→Nat} {g : Birth F P}

open Ordinary
open WordBootAuxCPU (atPC inst leAt jumpAt)
open WordBootGate (captureAt save ownEnv captured)
open WordBootCursor (bump addAt bump_other bump_read write_other write_read)
open Pane (Directory key address)
open Probe (index)
namespace Scan
variable {f₀ D pc : Nat} {C : Codec F f₀} {I : InputROM b f₀}
  {σ τ υ : State b f₀} {H L : File b} {prog : List Code}
  {X : RollCode.Tape F} {name : Nat→Nat} {v : Frontline F P} {ct : Ctrl F P}


structure Progress (start H : File b) (N i : Nat) (g : Birth F P) : Prop where
  active : alive H.main N g
  const : Const H.env
  same : Frame start.main H.main 8 0
  aux : H.aux=start.aux
  fresh : ∀r,r≠.outer→r≠.inner→H.env r=start.env r
  partials : tracks H.main 0 i (block g)

theorem initial (h : alive H.main N g) (c : Const H.env) : Progress H H N 0 g :=
  ⟨h,c,.id,rfl,fun _ _ _=>rfl,fun _ lt=>by omega⟩

theorem cycle (loc : Placed b pc prog) (h : Lookup D N g σ) (v : Valid σ N D i)
    (mi : i<N) (a : Progress L H N i g) :
    ∃Y q,Run C I prog (atPC σ H pc) (.step (atPC (bumpAll σ) Y pc)) q ∧
      q≤63 ∧ Progress L Y N (i+1) g := by
  have room (i : Nat) (l : i≤9):=loc.room.down (show pc+i≤pc+9 by omega)
  have f:=a.const
  let t:=load σ
  let S:=save H .inner (labelAt t (.ptr 12))
  let U:=save S .outer (labelAt t (.reg 11))
  have sc : Const U.env:=⟨f.one,f.neg,f.space⟩
  have oi : atReg U.env .outer i:=by
    have eq : labelAt t (.reg 11)=i:=(write_other σ (labelAt σ (.ptr 13)) (h.reg.down (by decide : 12≤26))
      (h.reg.down (by decide : 11≤26)) (by decide)).trans v.2.1
    exact (ownEnv S _ (captured _ _)).trans (congrArg Nat.cast eq)
  have live (m : i∈g.desk.shelf.axes) : atReg U.env .inner (g.desk.s.g.block i) ∧
      Small b (g.desk.s.g.block i+1):=by
    obtain ⟨e,b⟩:=loadBlock h v mi m
    have r : atReg S.env .inner (g.desk.s.g.block i):=
      (ownEnv _ _ (captured _ _)).trans (congrArg Nat.cast e)
    exact ⟨r,b⟩
  obtain ⟨q,drawn,lq,small⟩:=valueAt sc (show alive U.main N g from a.active) mi oi live
  let Y:={U with main:=put U.main .gram 8 0 i (block g i)}
  have test:=leAt (C:=C) (I:=I) (σ:=σ) (H:=H) (a:=10) (c:=11) (dest:=pc+8)
    (room 0 (by decide)) (loc.atCode 0 (by decide))
  rw [v.1,v.2.1,ite_eq_right (by omega)] at test
  have rd:=loadAt (C:=C) (I:=I) (σ:=σ) (H:=H) (room 1 (by decide)) (loc.atCode 1 (by decide))
  have inner:=captureAt (C:=C) (I:=I) (σ:=t) (H:=H) (dst:=.inner) (a:=.ptr 12)
    (room 2 (by decide)) (loc.atCode 2 (by decide))
  have outer:=captureAt (C:=C) (I:=I) (σ:=t) (H:=S) (dst:=.outer) (a:=.reg 11)
    (room 3 (by decide)) (loc.atCode 3 (by decide))
  have set:=executeAt (C:=C) (I:=I) (σ:=t) (H:=U) (room 4 (by decide)) (loc.atCode 4 (by decide)) drawn
  have i₁:=addAt (C:=C) (I:=I) (σ:=t) (H:=Y) (r:=11) (room 5 (by decide)) (loc.atCode 5 (by decide))
  have i₂:=addAt (C:=C) (I:=I) (σ:=bump t 11) (H:=Y) (r:=13) (room 6 (by decide)) (loc.atCode 6 (by decide))
  have j:=jumpAt (C:=C) (I:=I) (σ:=bumpAll σ) (H:=Y) (dest:=pc) (room 7 (by decide)) (loc.atCode 7 (by decide))
  have step : Frame H.main Y.main 8 0:=Frame.id.put _ _
  have room8 : Small b 8:=f.space.down (by decide)
  refine ⟨Y,_,.more test (.more rd (.more inner (.more outer (.more set (.more i₁ (.more i₂ (.one j))))))),
    by omega,?_,sc,a.same.trans step,a.aux,?_,?_⟩
  · intro t m
    rw [step.gr _ room8 3 (f.space.down (by decide)) (.inr (by decide)),a.active _ m]
  · intro r x y;simp [Y,U,S,save,bind,x,y,a.fresh r x y]
  intro t m
  have si : Small b t:=(h.small.down (by omega))
  change get (put H.main .gram 8 0 i (block g i)) .gram 8 0 t=_
  rw [read_put _ _ _ room8 small_zero si _ _ _ (nat_fits small)]
  by_cases e : t=i
  · subst t;simp
  rw [ite_eq_right (by simp [e])]
  exact a.partials _ (by omega)

#print axioms cycle
end Scan
end WordRAM.Native.Low32.Chrono
