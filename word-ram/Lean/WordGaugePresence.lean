import WordGaugePriced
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

open ParityBud (ends)
variable {g : Birth F P} {gate : Option (Birth F P)} {loss : Option Nat}

def domain (u : Input F P) (w : Books P) (cs : List Nat):=
  ends (graph u) ++ ends (cs.map w.link)

theorem full (a : Ready sc u x) : x.line.desk.shelf.axes.Perm (domain u x.book x.book.cs) :=
  a.state.mounted.st.rowOrder

theorem active (a : Ready sc u x) (m : i∈x.book.cs) :
    ∀j,j∈domain u x.book (x.book.cs.erase i) ↔
      j∈x.line.desk.shelf.axes ∧ j≠(x.book.link i).1 ∧ j≠(x.book.link i).2 := by
  have p:=ParityLayout.ends_perm ((List.perm_cons_erase m).map x.book.link)
  let l:=(x.book.link i).1
  let r:=(x.book.link i).2
  let tail:=domain u x.book (x.book.cs.erase i)
  have recut : x.line.desk.shelf.axes.Perm (l::r::tail):=by
    apply (full a).trans
    apply (p.append_left (ends (graph u))).trans
    change (_ ++ (l::r::ends _)).Perm _
    exact (List.perm_middle ..).trans (List.Perm.cons _ (List.perm_middle ..))
  have nd:=recut.nodup_iff.mp a.state.mounted.st.armed.ready.table.sparse.1
  rw [List.nodup_cons,List.nodup_cons] at nd
  intro j
  rw [recut.mem_iff,List.mem_cons,List.mem_cons]
  change j∈tail ↔ (_ ∨ _ ∨ _) ∧ j≠l ∧ j≠r
  grind

theorem persist (p : Patch w W loss gate) :
    (rest w.cs loss).map W.link=(rest w.cs loss).map w.link :=
  List.map_congr_left (fun _ m=>(p.keep _ m).2)

theorem afterDrop (p : Patch w W loss (none : Option (Birth F P))) (u : Input F P) :
    domain u W W.cs=domain u w (rest w.cs loss) := by
  unfold domain;rw [p.order];change _++ends ((rest w.cs loss).map W.link)=_
  rw [persist p]

theorem afterAdd (p : Patch w W loss (some g)) (u : Input F P) :
    ∀i,i∈domain u W W.cs ↔ i=g.link.1 ∨ i=g.link.2 ∨ i∈domain u w (rest w.cs loss) := by
  intro i
  unfold domain
  rw [p.order]
  change i∈_++ends ((Desk.spare (rest w.cs loss)::rest w.cs loss).map W.link) ↔ _
  rw [List.map_cons,persist p,(p.born _ rfl).2,ends,List.mem_append,List.mem_cons,List.mem_cons,
    List.mem_append]
  grind

def Valid (u : Input F P) (w : Books P) (loss : Option Nat) (gate : Option (Birth F P)) :=
  (∀k,loss=some k→k∈w.cs) ∧
  ∀g,gate=some g→g.desk.shelf.axes.Perm (domain u w (rest w.cs loss))

theorem pricedNow (p : Debit a D y E b) :
    ∃ loss gate, Patch (F:=F) x.book y.book loss gate ∧ Valid u x.book loss gate ∧ reward D+2*work gate≤reward E := by
  have cost:=Address.charge p
  have inc : reward D≤reward E:=by omega
  have joins (i j t d : Nat) (hit : x.line.desk.meet=some (i,j))
      (pay : Priced x.line x.book (x.book.fuse x.line i j t d) D E) :
      ∃ loss gate, Patch (F:=F) x.book (x.book.fuse x.line i j t d) loss gate ∧ Valid u x.book loss gate ∧
        reward D+2*work gate≤reward E := by
    have g:=join x.line x.book i j t d
    refine ⟨_,_,g,⟨fun _ e=>(nomatch e),?_⟩,?_⟩
    · intro r e
      unfold created at e;dsimp only at e;split at e
      · unfold fresh at e
        obtain ⟨_,_,rfl⟩:=Option.map_eq_some_iff.mp e
        exact full a
      contradiction
    cases e : created x.line i j t d with
    | none=>exact inc
    | some r=>
      have ne : (x.book.fuse x.line i j t d).cs≠x.book.cs := by
        rw [g.order,e]
        exact fun eq=>by
          have z:=congrArg List.length eq
          change (Desk.spare x.book.cs::x.book.cs).length=x.book.cs.length at z
          simp at z
      unfold Priced at pay
      rw [ite_eq_right ne] at pay
      have eq:=pay i j hit
      unfold created at e
      dsimp only at e
      split at e
      · unfold fresh at e
        obtain ⟨a,_,rfl⟩:=Option.map_eq_some_iff.mp e
        simp only [work]
        omega
      contradiction
  cases p.event with
  | edit _ pay =>
    change ∃ loss gate,Patch (F:=F) x.book (x.book.next x.line) loss gate ∧ Valid u x.book loss gate ∧ _
    unfold Books.next at pay ⊢
    cases m : x.line.desk.meet with
    | none=>exact ⟨_,_,idle _,⟨fun _ e=>(nomatch e),fun _ e=>nomatch e⟩,inc⟩
    | some z=>rw [m] at pay;exact joins z.1 z.2 _ _ m pay
  | join hit _ _ pay=>exact joins _ _ _ _ hit pay
  | rise | pulse=>exact ⟨none,none,⟨rfl,fun _ _=>⟨rfl,rfl⟩,fun _ e=>nomatch e⟩,⟨fun _ e=>(nomatch e),fun _ e=>nomatch e⟩,inc⟩
  | @release δ l q t d k E closed _ _ _ _ _ _ old pay=>
    change ∃ loss gate,Patch (F:=F) x.book q.result.book loss gate ∧ Valid u x.book loss gate ∧ _
    obtain ⟨pre,r,y,xs,app,tree,_,_,_,_,cold,_⟩:=old.split.detail
    have aged : ∀j,some k=some j→j∈x.book.cs:=by rintro j e;cases Option.some.inj e;exact old.mature.1
    cases spent : q.result.spent with
    | false=>
      rw [(cold spent).2.1]
      exact ⟨some k,none,⟨rfl,fun _ _=>⟨rfl,rfl⟩,fun _ e=>nomatch e⟩,⟨aged,fun _ e=>nomatch e⟩,inc⟩
    | true=>
      unfold Finished at pay;rw [ite_eq_left spent] at pay
      obtain ⟨s,l,y,xs,app,_,stem,_,book,fee⟩:=pay
      rw [book]
      refine ⟨some k,_,latch _ _ _ _ rfl rfl rfl,?_⟩
      unfold fresh;rw [stem,Option.map_some]
      constructor
      · refine ⟨aged,?_⟩
        intro g hg;cases Option.some.inj hg
        exact app.escrow.layout.order.trans (app.table.part.symm.append_right _)
      simp only [work];omega

#print axioms pricedNow
end WordOrbit.Stamp
