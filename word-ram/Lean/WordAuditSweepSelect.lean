import WordAuditSweepCue
namespace WordAudit.Sweep
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor PortChart.Exit.Sweeper
open WordRAM WordRAM.Native WordRAM.Native.Low32
open Chrono.Tint (Reads load iteE eq)
open WordWide (lit)
open Ingest (bit)
open WordAudit.Pairs.Build (at8)
open WordAudit.Schur (field)
set_option maxHeartbeats 1200000
set_option maxRecDepth 6900
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u:Input F P} {sc:Scalars P} {s z:Frontline F P} {w:Books P}
  {N b d i j r:Nat} {name:Nat→Nat} {ρ:Env b} {h:Mem b} {e:Expr}

theorem Installed.col (a:Installed h N s name) (c:Const ρ) (read:Reads h ρ e i)
    (mi:i∈s.desk.shelf.axes) (o:s.desk.Oriented):
    Reads h ρ (at8 14 e) (bit (!s.desk.s.g.pos i)):=by
  have t:=field c 14 (by decide) read (a.view i mi).row
  rw [side o mi] at t
  cases q:s.desk.s.g.pos i <;> rw [q] at t <;> exact t

theorem Installed.check (a:Installed h N s name) (c:Const ρ) (read:Reads h ρ e i)
    (mi:i∈s.desk.shelf.axes) (pl:s.desk.s.g.role i=.plus)
    (m:s.desk.s.entry i∈s.desk.shelf.axes) (o:s.desk.Oriented):
    Reads h ρ (compare e) (bit (decide (s.desk.s.g.pos i=s.desk.s.g.pos (s.desk.s.entry i)))):=by
  have t:=field c 14 (by decide) read (a.view i mi).row
  have g:=field c 14 (by decide) (a.seated c read mi pl) (a.view _ m).row
  have k:=Reads.equal c t g (small t) (small g)
  rw [side o mi,side o m] at k
  cases x:s.desk.s.g.pos i <;> cases y:s.desk.s.g.pos (s.desk.s.entry i) <;>
    rw [x,y] at k <;> exact k

theorem inactive (p:s.desk.s.g.role i≠.plus):Sweeper.stage s i=none:=by
  simp only [Sweeper.stage,p,false_and,ite_false]
  split <;> rfl

theorem Installed.test (a:Installed h N s name) (c:Const ρ) (dim:atReg ρ .terms N)
    (read:Reads h ρ e i) (mi:i∈s.desk.shelf.axes) (st:Station sc u s w):
    Reads h ρ (select e) (bit (Sweeper.stage s i).isSome):=by
  have pl:Reads h ρ (at8 15 e) (bit (decide (s.desk.s.g.role i=.plus))):=by
    obtain ⟨_,q,p⟩:=read
    rw [←a.plus _ mi]
    refine .raw (.load (c.literal _ (by decide)) (c.literal _ (by decide)) q) ?_
    change 17+31+_+1≤17+31+load e+1
    omega
  apply pl.ite
  · intro pos
    have hp:=_root_.of_decide_eq_true pos
    have v:=a.previous c read mi hp
    have cmp:=Reads.equal c v (.reg dim) (small v) dim.small
    cases p:s.desk.s.prev (s.desk.s.g.block i) with
    | none =>
      rw [p] at cmp
      simp only [Sweeper.stage,p]
      exact cmp.no (by simp [bit]) .zero
    | some r =>
      have mr:=st.armed.ready.live.live (st.armed.ready.live.book.parent _ _ hp p).1
      have ne: r≠N:=Nat.ne_of_lt (a.size _ mr)
      rw [p] at cmp
      have eq0:bit (decide ((some r).getD N=N))=0:=by simp [bit,ne]
      rw [eq0] at cmp
      apply cmp.yes
      have l:=field c 18 (by decide) (field c 0 (by decide) read (a.block _ mi)) (a.keys i mi)
      cases m:s.mark (s.desk.s.g.block i) with
      | none =>
        rw [m] at l
        simp only [Sweeper.stage,p,m,reduceCtorEq,false_and,and_false,ite_false]
        exact l.yes .zero
      | some d =>
        rw [m] at l
        change Reads h ρ (mark e) (d+1:Nat) at l
        apply l.no (by omega)
        have hit:=a.seated c read mi hp
        have w:=l.added (.reg c.neg) (by
          rw [show ((d+1:Nat):Int)+ -1=d by omega]
          exact nat_fits ((small l).down (by omega)))
        rw [show ((d+1:Nat):Int)+ -1=d by omega] at w
        apply (Reads.equal c w hit (small w) (small hit)).ite
        · intro yes
          have ed:=_root_.of_decide_eq_true yes
          subst d
          have md:= (st.escrow.marks _ _ m).1
          have ok:=a.check c read mi hp md st.armed.ready.side
          simp only [Sweeper.stage,p,m,hp,true_and]
          split
          next hs=>rw [decide_eq_true hs] at ok; exact ok
          next hs=>rw [decide_eq_false hs] at ok; exact ok
        intro no
        have neq:=_root_.of_decide_eq_false no
        simp only [Sweeper.stage,p,m,hp,Option.some.injEq,neq,true_and,false_and,ite_false]
        exact .zero
  intro hp
  rw [inactive (_root_.of_decide_eq_false hp)]
  exact .zero

#print axioms Installed.test
end WordAudit.Sweep
