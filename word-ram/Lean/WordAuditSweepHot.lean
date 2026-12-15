import WordAuditSweepSelect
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

structure Hot (h:Mem b) (ρ:Env b) (e:Expr) (N:Nat) (q:Cue):Prop where
  test:Reads h ρ (select e) (1:Int)
  col:Reads h ρ (at8 14 e) (bit q.column)
  donor:Reads h ρ (at8 13 (entry e)) q.donor
  stem:Reads h ρ (at8 13 (prev e)) q.stem
  target:Reads h ρ (at8 13 e) q.target
  valid:q.Legal N

theorem Installed.hot (a:Installed h N s name) (c:Const ρ) (dim:atReg ρ .terms N)
    (read:Reads h ρ e i) (mi:i∈s.desk.shelf.axes) (st:Station sc u s w)
    (ok:Sweeper.stage s i=some r) (reach:∀j∈s.desk.shelf.axes,name j<N):
    Hot h ρ e N (WordField.rename name (card s i r)):=by
  obtain ⟨⟨pl,v,m⟩,p⟩:=stageEq.mp ok
  have mg:=(st.escrow.marks _ _ m).1
  have mr:=st.armed.ready.live.live (st.armed.ready.live.book.parent _ _ pl v).1
  have col:=a.col c read mi st.armed.ready.side
  rw [p] at col
  have test:=a.test c dim read mi st
  rw [ok] at test
  have k:=a.previous c read mi pl
  rw [v] at k
  refine ⟨test,col,?_,?_,?_,reach _ mg,reach _ mr,reach _ mi⟩
  · exact field c 13 (by decide) (a.seated c read mi pl) (a.view _ mg).fwd
  · exact field c 13 (by decide) k (a.view _ mr).fwd
  · exact field c 13 (by decide) read (a.view _ mi).fwd

#print axioms Installed.hot
end WordAudit.Sweep
