import WordGaugePlus
import WordGaugePatch
import WordSalary
import WordBiasRule
namespace WordRAM.Native
open Ordinary WordGram ParityCode ParityPrice Lean.Grind WordPairMachine
  WordForest25 ForestLine.Executable WordRelative WordRelative.Signed
open PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordOrbit WordRelative.Source WordRadixTrace WordTags 
open PortController (grand)
set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {T : TensorBlocks.Table} {a : Sheet F P}
  {b f m r w W : Nat} {H : File b} {σ : State b f}
  {C : Codec F f} {I : InputROM b f} {code : List Code}
  {V : Store} {M : Nat → Int} {dec : Coord→Option Nat}
  {h : Enabled T sc u a} {x : a.line.desk.s.Sender}
  {o y : Nat→Int} {i j k : Nat}



namespace Bias
open WordClockMin (role hgt)
open WordOrbit.Address (axes)
open Alarm (Label Ground)
variable {post : Sheet F P} {ok : Ready sc u a} {G E:PortLedger.Record} {bill:Bill}

theorem senderKeep (tr : Debit ok G post E bill) (pos:role a i=.plus) :
    hgt post i-WordClockMin.o post=hgt a i-WordClockMin.o a :=
  Raw.stableKey tr ((Raw.membership ok).mpr pos)

theorem senderRow (tr : Debit ok G post E bill) (pos:role a i=.plus)
    (row:Label sc (Ground u) V M dec m j (hgt a i-WordClockMin.o a)) :
    Label sc (Ground u) V M dec m j (hgt post i-WordClockMin.o post) :=
  (senderKeep tr pos).symm ▸ row

theorem rawDebit (tr : Debit ok G post E bill) (old:i∈axes a) (cur:i∈axes post) :
    post.book.p i=ParityGuard.move (WordOrbit.raw a.line i) (a.book.p i)
      (WordClockMin.o a-WordClockMin.o post) := by
  have h := Low32.Salary.ticket tr i (tr.after.state.mounted.st.rowOrder.mem_iff.mp cur)
  rw [Low32.Salary.Issue,ite_eq_left old,WordOrbit.rawTick] at h
  exact h

theorem rawKeep (tr : Debit ok G post E bill) (old:i∈axes a) (cur:i∈axes post)
    (still:WordOrbit.raw a.line i=.idle) : post.book.p i=a.book.p i := by
  rw [rawDebit tr old cur,still];rfl

theorem tipIdle (ok:Ready sc u a) (mk:k∈a.book.cs) :
    Reopen.tip a.book k∈axes a ∧ WordOrbit.raw a.line (Reopen.tip a.book k)=.idle := by
  have st:=ok.state.mounted.st
  obtain ⟨live,inside⟩:=st.escrow.tipData mk
  obtain ⟨d,flag⟩:=st.ports.cover k mk
  have block : a.line.desk.s.g.block (Reopen.tip a.book k)=
      a.line.desk.s.g.block (a.book.link k).1:=by
    unfold Reopen.tip
    split
    · rfl
    exact (st.escrow.inner _ mk).symm
  have diff : Reopen.tip a.book k≠d:=by
    intro e
    have outside: a.book.sets k d=false:=(st.escrow.marks _ _ flag).2.2 k mk
    rw [←e] at outside
    change a.book.sets k (Reopen.tip a.book k)=true at inside
    rw [inside] at outside;contradiction
  exact ⟨live,by simp [WordOrbit.raw,block,flag,diff]⟩

theorem tipSaved (ok:Ready sc u a) (mk:k∈a.book.cs) :
    Low32.Salary.saved a (Reopen.tip a.book k)=a.book.p (Reopen.tip a.book k) := by
  rw [Low32.Salary.saved,Low32.Salary.cent,(tipIdle ok mk).2];rfl

theorem tipKeep (tr : Debit ok G post E bill) (mk:k∈a.book.cs)
    (cur : Reopen.tip a.book k ∈axes post) :
    post.book.p (Reopen.tip a.book k)=a.book.p (Reopen.tip a.book k) :=
  rawKeep tr (tipIdle ok mk).1 cur (tipIdle ok mk).2

theorem stableRow (tr : Debit ok G post E bill) (cur:i∈axes post)
    (off:i∉Raw.changed a post)
    (row:Label sc (Ground u) V M dec m j (Low32.Salary.saved a i)) :
    Label sc (Ground u) V M dec m j (Low32.Salary.saved post i) := by
  rw [(Low32.Salary.preserved tr cur off).2]
  exact row


variable {loss:Option Nat} {gate:Option (Stamp.Birth F P)}

/-- Retained cut keys include dormant cuts that just started falling.
Excluding the erased key is necessary: the newly born key can reuse it. -/
theorem retainedTip (tr:Debit ok G post E bill)
    (p:Stamp.Patch a.book post.book loss gate) (mk:k∈Stamp.rest a.book.cs loss) :
    k∈a.book.cs ∧ k∈post.book.cs ∧
    Reopen.tip post.book k=Reopen.tip a.book k ∧
    post.book.p (Reopen.tip post.book k)=a.book.p (Reopen.tip a.book k) := by
  have old := Stamp.sub a.book.cs loss mk
  have cur:k∈post.book.cs := by
    rw [p.order,Stamp.next]
    split
    · exact List.mem_cons.mpr (.inr mk)
    exact mk
  have eq:Reopen.tip post.book k=Reopen.tip a.book k:=by
    unfold Reopen.tip
    rw [(p.keep k mk).1,(p.keep k mk).2]
  have live:Reopen.tip a.book k∈axes post:=eq ▸ (tipIdle tr.after cur).1
  exact ⟨old,cur,eq,by rw [eq];exact tipKeep tr old live⟩

theorem needsTip (tr:Debit ok G post E bill)
    (p:Stamp.Patch a.book post.book loss gate) (mk:k∈post.book.cs)
    (changed: k∈a.book.cs →
      Reopen.tip post.book k≠Reopen.tip a.book k ∨
      post.book.p (Reopen.tip post.book k)≠a.book.p (Reopen.tip a.book k)) :
    gate.isSome=true ∧ k=Desk.spare (Stamp.rest a.book.cs loss) := by
  have ne:k∉Stamp.rest a.book.cs loss:=by
    intro m
    obtain ⟨old,_,a,b⟩:=retainedTip tr p m
    exact (changed old).elim (fun e=>e a) (fun e=>e b)
  rw [p.order,Stamp.next] at mk
  split at mk
  next ok => exact ⟨ok,(List.mem_cons.mp mk).resolve_right ne⟩
  contradiction

#print axioms retainedTip
#print axioms needsTip
#print axioms senderKeep
#print axioms rawDebit
#print axioms tipSaved
end Bias
end WordRAM.Native
