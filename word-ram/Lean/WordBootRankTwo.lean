import WordBootWinner
import PortPivotRemaining

/-! The rank-two winner is the final answer. A positive-even rank larger
than two branches to the same program's numeric phase initializer. -/
namespace WordBootRankTwo
set_option maxRecDepth 6800
set_option maxHeartbeats 1500000
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary ParityCode
open WordBootAuxCPU (atPC inst leAt)
open WordBootCursor (write write_read write_other)
open WordBootStart (lower_reg)

def code (pc more : Nat) : List Code :=
  [.ordinary (.lit (.reg 36) 3),
   .ordinary (.le (.reg 36) (.reg 0) more),
   .ordinary (.le (.reg 1) (.reg 30) (pc+5)),
   .ordinary (.emit (.reg 30)),.ordinary .yes,.ordinary .no]

def prog (more : Nat) (tail : List Code) := WordBootWinner.prog (code 474 more++tail)

variable {b f : Nat} {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {C : Codec F f} {u : Input F P} {sc : Scalars P} {x : Ctrl F P} {H : File b}

theorem rank2 (more : Nat) (tail : List Code) (w : Nat→Int)
    (ready : WordBootWinner.WinnerAt sc u x) (rank : u.m=2)
    (room : Small b 479) (uRoom : Small b u.g) (nRoom : Small b u.n)
    (lRoom : Small b (x.index 30)) :
    ∃ ans q, Run C (rom b C u w) (prog more tail) (atPC (lower b C x) H 474)
      (.finish ans) q ∧ u.right (reveal ans) ∧ q≤5 ∧
      reveal ans=PortPivot.reply u (PortPivot.record x).line := by
  let I := rom b C u w
  let v := lower b C x
  let y := write v 36 3
  let name := x.index 30
  have sm (j : Nat) (hj : j≤479) := room.down hj
  have p0 := WordBootRows.litAt (C:=C) (I:=I) (σ:=v) (H:=H) (pr:=prog more tail)
    (pc:=474) (r:=36) (z:=3) (sm 474 (by decide)) rfl
  have v0 : labelAt v (.reg 0)=2 :=
    lower_reg (ready.height.trans rank) small_zero (sm 2 (by decide))
  have y0 : labelAt y (.reg 0)=2 :=
    (write_other _ 3 (sm 36 (by decide)) small_zero (by decide)).trans v0
  have y36 : labelAt y (.reg 36)=3 := write_read _ _ (sm 3 (by decide))
  have yG : labelAt y (.reg 1)=u.g := by
    rw [write_other _ _ (sm 36 (by decide)) (sm 1 (by decide)) (by decide)]
    exact lower_reg ready.width (sm 1 (by decide)) uRoom
  have yW : labelAt y (.reg 30)=name := by
    rw [write_other _ _ (sm 36 (by decide)) (sm 30 (by decide)) (by decide)]
    exact lower_reg rfl (sm 30 (by decide)) lRoom
  have p1 := leAt (C:=C) (I:=I) (σ:=y) (H:=H) (pr:=prog more tail)
    (pc:=475) (a:=36) (c:=0) (dest:=more) (sm 475 (by decide)) rfl
  rw [y36,y0,ite_eq_right (by decide : ¬3≤2)] at p1
  have p2 := leAt (C:=C) (I:=I) (σ:=y) (H:=H) (pr:=prog more tail)
    (pc:=476) (a:=1) (c:=30) (dest:=479) (sm 476 (by decide)) rfl
  rw [yG,yW] at p2
  have correct : u.right (PortPivot.reply u name) :=
    (PortPivot.reply_exact sc ready.win.offer.line) ▸ PortPivot.rank_two ready.win ready.written rank
  by_cases ge : u.g≤name
  · rw [ite_eq_left ge] at p2
    have q : Tick C I (prog more tail) (atPC y H 479) (.finish none) 1 :=
      inst room (op:=.no) (R:=.finish none) rfl rfl
    rw [PortPivot.reply,ite_eq_left ge] at correct
    exact ⟨none,4,.more p0 (.more p1 (.more p2 (.one q))),correct,by decide,by
      change none=PortPivot.reply u name
      rw [PortPivot.reply,ite_eq_left ge]⟩
  · rw [ite_eq_right ge] at p2
    let z : State b f := {y with out:=[row b (pair name)]}
    have yout : y.out=[] := by change x.result.map (row b)=[]; rw [ready.result]; rfl
    have iG : I.data.g.val=u.g := idx_eq uRoom
    have p3 : Tick C I (prog more tail) (atPC y H 477) (.step (atPC z H 478)) 1 := by
      apply inst (sm 477 (by decide)) (op:=.emit (.reg 30)) (R:=.step _) rfl
      change (if labelAt y (.reg 30)<I.data.g.val then
        Next.step {next (go y 477) with out:=row b (pair (labelAt y (.reg 30)))::y.out} else .abort) = _
      rw [yW,iG,ite_eq_left (by omega : name<u.g),yout]
      simp only [next,go,idx_eq (sm 477 (by decide)),z]
    have p4 : Tick C I (prog more tail) (atPC z H 478) (.finish (some [row b (pair name)])) 1 :=
      inst (sm 478 (by decide)) (op:=.yes) (R:=.finish (some [row b (pair name)])) rfl rfl
    have p1Room : Small b (2*name+1) := by
      -- The right endpoint is in the actual ordinary input, not a padded line.
      have c : 2*name+1<u.n := by unfold Input.n; omega
      exact nRoom.down (by omega)
    have out : reveal (some [row b (pair name)])=some [pair name] := by
      have p0 := p1Room.down (show 2*name≤2*name+1 by omega)
      simp only [reveal,Option.map_some,List.map_cons,List.map_nil,row,pair,idx_eq p0,idx_eq p1Room]
    rw [PortPivot.reply,ite_eq_right ge] at correct
    exact ⟨_,5,.more p0 (.more p1 (.more p2 (.more p3 (.one p4)))),out.symm ▸ correct,by decide,by
      rw [out]
      change some [pair name]=PortPivot.reply u name
      rw [PortPivot.reply,ite_eq_right ge]⟩

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem large (more : Nat) (tail : List Code) (w : Nat→Int)
    (ready : WordBootWinner.WinnerAt sc u x) (rank : 4≤u.m)
    (room : Small b 479) (mRoom : Small b u.m) :
    Run C (rom b C u w) (prog more tail) (atPC (lower b C x) H 474)
      (.step (atPC (lower b C (ParityRectRun.idx x x.pc 36 3)) H more)) 2 := by
  let I := rom b C u w
  let v := lower b C x
  let y := write v 36 3
  have sm (j : Nat) (hj : j≤479) := room.down hj
  have p0 := WordBootRows.litAt (C:=C) (I:=I) (σ:=v) (H:=H) (pr:=prog more tail)
    (pc:=474) (r:=36) (z:=3) (sm 474 (by decide)) rfl
  have v0 : labelAt v (.reg 0)=u.m :=
    lower_reg ready.height small_zero mRoom
  have y0 : labelAt y (.reg 0)=u.m :=
    (write_other _ 3 (sm 36 (by decide)) small_zero (by decide)).trans v0
  have y36 : labelAt y (.reg 36)=3 := write_read _ _ (sm 3 (by decide))
  have p1 := leAt (C:=C) (I:=I) (σ:=y) (H:=H) (pr:=prog more tail)
    (pc:=475) (a:=36) (c:=0) (dest:=more) (sm 475 (by decide)) rfl
  rw [y36,y0,ite_eq_left (by omega : 3≤u.m)] at p1
  have e : y=lower b C (ParityRectRun.idx x x.pc 36 3) := by
    unfold y v write lower ParityRectRun.idx
    congr 1
    have e := WordRAM.Ordinary.update x.index (idx b) (idx b 36) 3
    rwa [idx_eq (sm 36 (by decide))] at e
  have r := Run.more p0 (.one p1)
  change Run C I (prog more tail) (atPC v H 474) (.step (atPC y H more)) 2 at r
  rwa [e] at r

#print axioms large
#print axioms rank2
end WordBootRankTwo
