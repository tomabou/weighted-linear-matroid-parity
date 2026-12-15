import WordBiasBorn
import WordGaugeSnapshot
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
open Alarm (bias halfTag Label Ground)
open Stitch (putAt before Resident)
open Linear (Rule RoomFor)
open WordClockMin (hgt role)
open WordSize (mainAxis maxPrice)
open WordBootAuxCPU (atPC)
open WordOrbit.Address (axes)
open Low32.Salary (parent)
open Reopen (tip)
variable {K n d : Nat} {D : File b}
  {post' : Sheet F P} {ok : Ready sc u a} {G E:PortLedger.Record} {bill:Bill}

open BoardCalendar BoardWalk
variable {s₀ s₁ s₂ : Frontline F P} {w₀:Books P} {t d₀:Nat} {c:Cutout}

/-- A new tip is not an old axis, and its live parent record is observable
at a plus sender's block. This remains necessary after same-tick retirement. -/
structure Attached (old cur:Frontline F P) (w:Books P) (k:Nat) : Prop where
  fresh : tip w k∉old.desk.shelf.axes
  before : ∃r,cur.desk.s.prev (cur.desk.s.g.block (tip w k))=some r
  witness : ∃i,cur.desk.s.g.role i=.plus ∧ cur.desk.s.g.block i=cur.desk.s.g.block (tip w k)

theorem attachedFold
    (unseen:t∉s₀.desk.shelf.axes ∧ d₀∉s₀.desk.shelf.axes)
    (cat:s₁.desk.s.Catalogue sc)
    (plan:s₁.desk.s.Plan c t d₀)
    (leader:∃z,s₁.desk.s.g.role z=.plus ∧ s₁.desk.s.g.block z=s₁.desk.s.tipKey c)
    (m:k∈(w₀.folder s₁.desk c t d₀).cs) (new:k∉w₀.cs) :
    Attached s₀ (latch s₁ c t d₀) (w₀.folder s₁.desk c t d₀) k := by
  unfold Books.folder at m ⊢
  cases e:s₁.desk.s.before c with
  | none => rw [e] at m;exact False.elim (new m)
  | some r =>
    rw [e] at m
    have eq:k=Desk.spare w₀.cs:=(List.mem_cons.mp m).resolve_right new
    subst k
    let w:=w₀.attach (Desk.spare w₀.cs) (area s₁.desk c t) (joint s₁.desk t d₀ r)
      (install w₀.p s₁.desk.s.g.h (s₁.desk.tag c t d₀))
    let y:=tip w (Desk.spare w₀.cs)
    have side:y=t ∨ y=d₀:=by
      simp only [y,tip,w,Books.attach,ite_true,joint]
      split <;> simp <;> grind only
    have b:(s₁.desk.s.fold c t d₀).g.block y=s₁.desk.s.tipKey c:=by
      simp [Book.fold,side]
    obtain ⟨z,p,l⟩:=leader
    refine ⟨?_,⟨r,?_⟩,⟨z,plan.retained cat p,?_⟩⟩
    · change y∉_
      rcases side with a|a <;>rw [a];exact unseen.1;exact unseen.2
    · change (s₁.desk.s.fold c t d₀).prev ((s₁.desk.s.fold c t d₀).g.block y)=_
      rw [b];simp [Book.fold,e]
    change (s₁.desk.s.fold c t d₀).g.block z=(s₁.desk.s.fold c t d₀).g.block y
    rw [b,plan.oldKey (cat.candidate p),Cutout.fuse,l]
    exact ite_eq_left plan.tip

theorem attachedJoin (st : Station sc u s₀ w₀) (meet:s₀.desk.meet=some (i,j))
    (same:s₀.desk.ancestorAt i=s₀.desk.ancestorAt j)
    (fr:s₀.desk.shelf.Fresh (s₀.desk.tag (s₀.desk.indexedFork i j) t d₀))
    (m:k∈(w₀.fuse s₀ i j t d₀).cs) (new:k∉w₀.cs) :
    Attached s₀ (s₀.fuseAt i j t d₀) (w₀.fuse s₀ i j t d₀) k := by
  have live := st.armed.ready.live
  have fork:=live.forkRead meet same
  have plan:=live.book.plan (b:=live.family) rfl rfl fork (live.free fr)
  unfold Frontline.fuseAt Books.fuse at *
  dsimp only at m ⊢
  cases e:s₀.desk.route s₀.mark (s₀.desk.indexedFork i j) <;> rw [e] at m
  · exact attachedFold ⟨fr.1,fr.2.1⟩ live.book plan (fork.points fork.leader) m new
  all_goals exact False.elim (new m)


theorem attachedStep (st:Station sc u s₀ w₀) (sel:s₀.next=some s₂)
    (m:k∈(w₀.next s₀).cs) (new:k∉w₀.cs) :
    Attached s₀ s₂ (w₀.next s₀) k := by
  unfold Frontline.next at sel
  unfold Books.next at m ⊢
  cases yes:s₀.desk.meet with
  | none=>rw [yes] at m;exact False.elim (new m)
  | some ij=>
    obtain ⟨i,j⟩:=ij
    simp only [yes] at sel m
    split at sel
    next same=>
      rw [←Option.some.inj sel]
      exact attachedJoin st yes same (s₀.desk.fresh _) m new
    contradiction

theorem attached (tr:Debit ok G post' E bill) (mk:k∈post'.book.cs)
    (new:k∉Stamp.rest a.book.cs (Stamp.Snapshot.loss a bill)) :
    Attached a.line post'.line post'.book k := by
  have st:=ok.state.mounted.st
  cases tr.event with
  | edit sel _ => exact attachedStep st sel mk new
  | join m e f _ => exact attachedJoin st m e f mk new
  | rise | pulse => exact False.elim (new mk)
  | @release δ l q t d k₀ E closed trail clean same names evt cap old paid =>
    have key : Stamp.Snapshot.loss a (.expire a q)=some k₀:=old.selected
    rw [key] at new
    obtain ⟨pre,r,p,xs,app,tree,_,_,_,_,cold,hot⟩:=old.split.detail
    change k∈q.result.book.cs at mk
    change Attached a.line q.result.front q.result.book k
    cases spent:q.result.spent with
    | false =>
      rw [(cold spent).2.1] at mk
      exact False.elim (new mk)
    | true =>
      obtain ⟨_,stem,fr,front,book,_⟩:=hot spent
      have plan:=app.corner.book.plan (b:=app.corner.family) rfl rfl tree (app.corner.free fr)
      obtain ⟨nt,nd,_⟩:=names spent
      rw [same,trail.structural.2.2.2.1] at nt nd
      rw [book] at mk
      rw [front,book]
      exact attachedFold ⟨nt,nd⟩ app.corner.book plan (tree.points tree.leader) mk new

#print axioms attached
end Bias
end WordRAM.Native
