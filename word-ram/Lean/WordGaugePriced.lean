import WordGaugePatch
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

def work : Option (Birth F P)→Nat
  | none=>0
  | some g=>1+(g.fork.keys g.desk.s.g.block).length
theorem priced (p : Debit a D y E b) :
    ∃ loss gate, Patch (F:=F) x.book y.book loss gate ∧ reward D+2*work gate≤reward E := by
  have cost:=Address.charge p
  have inc : reward D≤reward E:=by omega
  have joins (i j t d : Nat) (hit : x.line.desk.meet=some (i,j))
      (pay : Priced x.line x.book (x.book.fuse x.line i j t d) D E) :
      ∃ loss gate, Patch (F:=F) x.book (x.book.fuse x.line i j t d) loss gate ∧
        reward D+2*work gate≤reward E := by
    have g:=join x.line x.book i j t d
    refine ⟨_,_,g,?_⟩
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
    change ∃ loss gate,Patch (F:=F) x.book (x.book.next x.line) loss gate ∧ _
    unfold Books.next at pay ⊢
    cases m : x.line.desk.meet with
    | none=>exact ⟨_,_,idle _,inc⟩
    | some z=>rw [m] at pay;exact joins z.1 z.2 _ _ m pay
  | join hit _ _ pay=>exact joins _ _ _ _ hit pay
  | rise | pulse=>exact ⟨none,none,⟨rfl,fun _ _=>⟨rfl,rfl⟩,fun _ e=>nomatch e⟩,inc⟩
  | @release δ l q t d k E closed _ _ _ _ _ _ old pay=>
    change ∃ loss gate,Patch (F:=F) x.book q.result.book loss gate ∧ _
    obtain ⟨pre,r,y,xs,app,tree,_,_,_,_,cold,_⟩:=old.split.detail
    cases spent : q.result.spent with
    | false=>
      rw [(cold spent).2.1]
      exact ⟨some k,none,⟨rfl,fun _ _=>⟨rfl,rfl⟩,fun _ e=>nomatch e⟩,inc⟩
    | true=>
      unfold Finished at pay;rw [ite_eq_left spent] at pay
      obtain ⟨s,l,y,xs,app,_,stem,_,book,fee⟩:=pay
      rw [book]
      refine ⟨some k,_,latch _ _ _ _ rfl rfl rfl,?_⟩
      unfold fresh;rw [stem,Option.map_some]
      simp only [work];omega

#print axioms priced
end WordOrbit.Stamp
