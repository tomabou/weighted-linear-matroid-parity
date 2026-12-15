import WordAuditPairRead
import WordAuditPairPack
namespace WordAudit.Schur
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordRAM WordRAM.Native WordRAM.Native.Low32
open Chrono.Tint (Reads load)
open WordWide (lit)
open WordAudit.Pairs.Build (at8 Gets pickLive linkAt back countLit)
open Nest (Tabs)
open Chrono.Tint.Entry (Wired)
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u:Input F P} {sc:Scalars P} {X:Frontline F P} {w:Books P}
  {k N b d i j:Nat} {name:Nat→Nat} {ρ:Env b} {h:Mem b} {e:Expr}


open Chrono (tracks)
open Chrono.Tint (number)
open WordAudit.Foreign.Weave (response)
open Pairs (Realized)
open Pairs.Build (Aim Pack)
variable {x:Sheet F P} {t:Tick F P}

def install:=Cmd.both (.store .gram (lit 8) (lit 27) .zero (.reg .dig)) Pairs.Build.ready

theorem receipt (a:Aim h x.pre.line name N) (r:Realized sc u x k t)
    (st:Nest.State ρ N k) (alive:Chrono.Relay.Live h N x.pre.line.desk.s)
    (wired:Wired h x.pre.line.desk.s) (old:tracks h 0 N (number x.pre.line.desk))
    (tabs:Tabs h N x.book) (ids:∀j∈x.book.cs,j<N)
    (answers:∀j∈t.children,get h .gram 8 22 j=Nest.encode (response u x j k t name)):
    ∃h' q,Exec h ρ install h' q ∧ q≤104+214*N+Nest.budget N x.book.cs.length t.children.length ∧
      Aim h' x.pre.line name N ∧ Pack h' N u x k t name ∧
      Present h' N x.pre.line x.book k name ∧ tracks h' 0 N (number x.pre.line.desk):=by
  have sm:=a.lit
  let H:=put h .gram 8 27 0 k
  have key:get H .gram 8 27 0=k:=written (sm.down (by decide)) (sm.down (by decide)) small_zero st.parent.fit
  have entry:∃n,Exec h ρ (.store .gram (lit 8) (lit 27) .zero (.reg .dig)) H n ∧ n≤100:=
    ⟨_,.store (st.toConst.literal 8 (by decide)) (st.toConst.literal 27 (by decide)) zero_read
      (var_read st.parent),by decide⟩
  have tbl:Tabs H N x.book:=by
    have e:=Nest.outside (h:=h) 27 0 (k:Int)
    refine ⟨⟨?_,?_,?_⟩,tabs.sides,?_,?_⟩
    · intro j mj
      exact (e 2 (sm.down (by decide)) j (tabs.sm mj) (.inl (by decide)) 0).trans (tabs.all.first _ mj)
    · intro j mj
      exact (e 2 (sm.down (by decide)) j (tabs.sm mj) (.inl (by decide)) 1).trans (tabs.all.last _ mj)
    · intro j mj i mi
      exact (e 7 (sm.down (by decide)) j (tabs.sm mj) (.inl (by decide)) _).trans (tabs.all.bits _ mj _ mi)
    · exact (e 5 (sm.down (by decide)) 0 small_zero (.inl (by decide)) _).trans tabs.count
    intro i j hit
    exact (e 14 (sm.down (by decide)) 2 (sm.down (by decide)) (.inl (by decide)) _).trans
      (tabs.key i j hit)
  have id (j:Nat) (m:j∈t.children):j<N:=by
    rw [r.children] at m
    exact ids _ (List.mem_reverse.mp (List.mem_filter.mp m).1)
  have resp (j:Nat) (m:j∈t.children):get H .gram 8 22 j=Nest.encode (response u x j k t name):=
    (Nest.outside 27 0 (k:Int) 8 (sm.down (by decide)) 22 (sm.down (by decide)) (by decide) j).trans
      (answers _ m)
  obtain ⟨n,run,cost⟩:=entry
  obtain ⟨y,q,apply₀,⟨z,f,g⟩,pack,fee⟩:=Pairs.Build.refresh st tbl r id resp
  have copy (j:Nat) (hj:j≤27) (lo:j<22 ∨ 26<j) (i:Nat):
      get y .gram 8 j i=get H .gram 8 j i:=
    (g.block 8 (sm.down (by decide)) j (sm.down (by omega)) (by unfold Nest.safe;omega) i).trans
      (f.block 8 (sm.down (by decide)) j (sm.down (by omega)) (by omega) i)
  have step (j:Nat) (hj:j<22) (i:Nat):get y .gram 8 j i=get h .gram 8 j i:=
    (copy j (by omega) (.inl hj) i).trans
      (Nest.outside 27 0 (k:Int) 8 (sm.down (by decide)) j (sm.down (by omega)) (by omega) i)
  have line:tracks y 0 N (number x.pre.line.desk):=fun i hi=>(step 0 (by decide) i).trans (old i hi)
  refine ⟨y,_,.both run apply₀,by omega,⟨a.low,a.lit,a.live,a.dest,?_⟩,pack,
    ⟨(copy 27 (by decide) (by decide) _).trans key,pack.clock,⟨?_,?_,alive.room⟩,?_,?_,?_⟩,line⟩
  · intro i mi
    exact ⟨(step 12 (by decide) _).trans (a.decode _ mi).inv,
      (step 13 (by decide) _).trans (a.decode _ mi).fwd,(step 14 (by decide) _).trans (a.decode _ mi).row⟩
  · intro i si
    rw [step 4 (by decide)];exact alive.toTable _ si
  · intro i plus
    unfold Chrono.Relay.parent Chrono.Relay.key
    rw [step 4 (by decide)];exact alive.valid _ plus
  · intro i plus
    exact (step 19 (by decide) _).trans (wired _ plus)
  · have on:=r.pre.state.mounted.st
    have live:x.book.stalk k∈x.pre.line.desk.shelf.axes:=on.armed.ready.live.live (on.flag r.sites.mem r.sites.pay).2
    rw [line _ (a.live _ live),number,ite_eq_left live]
  intro i mi
  exact (step 13 (by decide) _).trans (a.decode _ mi).fwd

#print axioms receipt
end WordAudit.Schur
