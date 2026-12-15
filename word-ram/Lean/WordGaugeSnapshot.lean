import WordGaugeDecode
namespace WordOrbit.Stamp
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open PortLedger (Record)
open Reopen WordRelative.Source WordOrbit.Packed
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7400
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P} {T : TensorBlocks.Table}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}
  {s v : Frontline F P} {w W : Books P} {i j k d t n r : Nat} {c : Cutout}

namespace Snapshot
open Reopen.Gauge.Stack (birth extend retained)
variable {xs : List Nat} {rts : Nat→List Nat} {A : Desk F P}

def loss (x : Sheet F P) (b : Bill) :=
  if b.releases=0 then none else x.book.winner x.pre.line.desk x.pre.line.mark

structure Changed (rows : List Nat) (old : Nat→List Nat) (A : Desk F P) (W : Books P)
    (pages : Nat→List Nat) : Prop where
  keep : ∀k∈rows,pages k=old k
  new : ∀k∈W.cs,k∉rows→k=Desk.spare rows ∧ ∀i,
    i∈pages k ↔ W.sets k i=true ∧ A.s.g.role i=.plus

theorem idle (rows : List Nat) (rts : Nat→List Nat) (A : Desk F P) (W : Books P)
    (e : W.cs=rows) : Changed rows rts A W rts :=
  ⟨fun _ _=>rfl,fun _ m n=>False.elim (n (e ▸ m))⟩

theorem born (fr : A.shelf.Fresh (A.tag c t d)) :
    i∈birth A c ↔ area A c t i=true ∧ (A.clip c t d).s.g.role i=.plus := by
  change t∉A.shelf.axes ∧ d∉A.shelf.axes ∧ t≠d at fr
  change i∈birth A c ↔ area A c t i=true ∧ (A.s.fold c t d).g.role i=.plus
  simp only [birth,List.mem_filter,decide_eq_true_eq,area,Book.fold,Book.activeKey]
  have z : A.s.keep c i → A.s.g.block i∈c.keys A.s.g.block:=fun p=>p.2.1
  grind

theorem latch (fr : A.shelf.Fresh (A.tag c t d)) :
    Changed w.cs rts (A.clip c t d) (w.folder A c t d) (extend A w c rts) := by
  refine ⟨fun _ e=>retained e,?_⟩
  unfold Books.folder
  cases stem:A.s.before c with
  | none => exact fun _ m n=>False.elim (n m)
  | some r =>
    intro k m n
    change k∈Desk.spare w.cs::w.cs at m
    have e:=(List.mem_cons.mp m).resolve_right n
    subst k
    refine ⟨rfl,fun i=>?_⟩
    rw [extend,ite_eq_left rfl]
    have e : (w.attach (Desk.spare w.cs) (area A c t) (joint A t d r)
      (install w.p A.s.g.h (A.tag c t d))).sets (Desk.spare w.cs)=area A c t:=ite_eq_left rfl
    rw [e]
    exact born fr

theorem fuse (m : s.desk.meet=some (i,j))
    (fr : s.desk.shelf.Fresh (s.desk.tag (s.desk.indexedFork i j) t d)) :
    Changed w.cs rts (s.fuseAt i j t d).desk (w.fuse s i j t d) (Reopen.Gauge.Stack.update s w rts) := by
  rw [Reopen.Gauge.Stack.update,m]
  unfold Frontline.fuseAt Books.fuse
  dsimp only
  cases s.desk.route s.mark (s.desk.indexedFork i j) with
  | fuse=>exact latch fr
  | swing | scrub=>exact ⟨fun _ e=>retained e,fun _ m n=>False.elim (n m)⟩

theorem change (p : Debit a D y E b) :
    Changed (rest x.book.cs (loss x b)) x.routes y.line.desk y.book y.routes := by
  cases p.event with
  | edit sel _ =>
    change Changed x.book.cs x.routes _ (x.book.next x.line) (Reopen.Gauge.Stack.update x.line x.book x.routes)
    unfold Frontline.next at sel
    unfold Books.next
    cases e:x.line.desk.meet with
    | none =>rw [Reopen.Gauge.Stack.update,e];exact idle _ _ _ _ rfl
    | some p =>
      obtain ⟨i,j⟩:=p
      rw [e] at sel
      dsimp only at sel
      split at sel
      · cases Option.some.inj sel
        exact fuse e (x.line.desk.fresh _)
      contradiction
  | join hit _ fr _=>exact fuse hit fr
  | rise | pulse=>exact idle _ _ _ _ rfl
  | @release δ l q t d k E closed _ _ _ _ _ _ old pay=>
    have ky : loss x (.expire x q)=some k:=old.selected
    rw [ky]
    change Changed (x.book.cs.erase k) x.routes q.result.front.desk q.result.book q.pages
    obtain ⟨pre,r,y,xs,app,tree,_,_,_,_,cold,hot⟩:=old.split.detail
    cases spent : q.result.spent with
    | false=>
      obtain ⟨_,book,pages⟩:=cold spent
      rw [book,pages];exact idle _ _ _ _ rfl
    | true=>
      obtain ⟨_,_,fr,front,book,pages⟩:=hot spent
      rw [front,book,pages]
      exact latch (w:=Station.forgetKey (x.pre.book.tick x.pre.line.desk x.pre.line.mark δ) k) (rts:=x.routes) fr

#print axioms change
end Snapshot
end WordOrbit.Stamp
