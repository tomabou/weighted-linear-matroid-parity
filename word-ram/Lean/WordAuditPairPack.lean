import WordAuditPairCopy
import WordAuditPairs
namespace WordAudit.Pairs.Build
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open PortEpoch.Physical.Sparse (bitReal doorBits)
open WordAudit.Foreign.Weave (response)
open WordAudit.Foreign.Notify (entry)
open WordOrbit.Address (axes)
open WordRAM WordRAM.Native WordRAM.Native.Low32
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {bill : Bill} {D E : Record}
  {b k d i j l N:Nat} {name:Nat→Nat} {M h:Mem b} {t:WordAudit.Tick F P} {δ:ParityPrice.Lex P}
local notation "Q" => (qtile u x k)

open WordWide (lit)
open WordRAM.Native.Low32.Ingest (bit)
open WordAudit.Nest (Tabs Axis Output shield)
variable {ρ:Env b} {a' y' z':Mem b} {xs:List Nat} {g top p l₀ n q:Nat} {e e₁:Expr} {v:Int}


theorem Same.tabs (f:Same h a') (v:Tabs h N x.book) (sm:Small b 66):Tabs a' N x.book:=by
  refine ⟨⟨?_,?_,?_⟩,v.sides,?_,?_⟩
  · intro j mj
    exact (f.block 2 (sm.down (by decide)) j (v.sm mj) (.inl (by decide)) 0).trans (v.all.first _ mj)
  · intro j mj
    exact (f.block 2 (sm.down (by decide)) j (v.sm mj) (.inl (by decide)) 1).trans (v.all.last _ mj)
  · intro j mj i mi
    exact (f.block 7 (sm.down (by decide)) j (v.sm mj) (.inl (by decide)) _).trans (v.all.bits _ mj _ mi)
  · exact (f.block 5 (sm.down (by decide)) 0 small_zero (by decide) _).trans v.count
  intro i j hit
  exact (f.block 14 (sm.down (by decide)) 2 (sm.down (by decide)) (.inl (by decide)) _).trans
    (v.key i j hit)

def ready := Cmd.both copy Nest.list

structure Pack (h:Mem b) (N:Nat) (u:Input F P) (x:Sheet F P)
    (k:Nat) (t:WordAudit.Tick F P) (name:Nat→Nat):Prop where
  clock:Tabs h N x.book
  flags:Axis h N (shield x.book k x.book.cs)
  stack:Output h t.children.reverse
  data:∀j∈t.children,get h .gram 8 25 j=Nest.encode (response u x j k t name)
  empty:∀i<N,get h .gram 8 26 i=0

theorem refresh (c:Nest.State ρ N k) (v:Tabs h N x.book)
    (r:Realized sc u x k t) (id:∀j∈t.children,j<N)
    (answers:∀j∈t.children,get h .gram 8 22 j=Nest.encode (response u x j k t name)):
    ∃y q,Exec h ρ ready y q ∧
      (∃a,Copied h a N ∧ Nest.Kept a y) ∧ Pack y N u x k t name ∧
      q≤4+214*N+Nest.budget N x.book.cs.length t.children.length:=by
  have docket:=Slice.docket r.pre.state.mounted.st r.pre.state.mounted.stock.cab
  obtain ⟨a,q,run,pre,le⟩:=copied h c.toConst c.width
  have live:=pre.tabs v c.space
  obtain ⟨y,p,path,stay,empty,small⟩:=Nest.clear c x.book a
  have next:=live.transport c.space stay
  have sz:Eval y ρ Nest.tally x.book.cs.length 32:=by
    rw [←next.count]
    exact .load (c.toConst.literal 5 (by decide)) zero_read (c.toConst.literal 9 (by decide))
  obtain ⟨z,b,steps,frame,result,bill⟩:=Nest.sweep next c docket r.sites.mem empty (Nat.le_refl _)
  rw [List.take_length] at result bill
  have st:=stay.trans frame
  refine ⟨_,_,.both run (.both path (.loop sz steps)),⟨_,pre,st⟩,⟨live.transport c.space st,
    result.cover,?_,?_,?_⟩,?_⟩
  · rw [r.children,List.filter_reverse,List.reverse_reverse]
    exact result.output
  · intro j mj
    exact (st.block 8 (c.space.down (by decide)) 25 (c.space.down (by decide))
      (by unfold Nest.safe;decide) _).trans ((pre.stored _ (id j mj)).trans (answers j mj))
  · intro i hi
    exact (st.block 8 (c.space.down (by decide)) 26 (c.space.down (by decide))
      (by unfold Nest.safe;decide) _).trans (pre.empty i hi)
  rw [r.children,List.filter_reverse,List.length_reverse]
  unfold Nest.budget
  omega

#print axioms refresh
end WordAudit.Pairs.Build
