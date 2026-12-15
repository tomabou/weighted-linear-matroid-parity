import WordGaugePresence
import WordGaugeSnapshot
import WordAuditLift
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


def added (x : Sheet F P) (b : Bill) : Bool:=
  if b.releases=0 then
    if b.edits=0 then false else
      (x.line.desk.meet.bind fun ij=>created x.line ij.1 ij.2 0 0).isSome
  else decide (b.hot=1)

theorem meets (m : x.line.desk.meet=some (i,j)) :
    (created x.line i j t d).isSome=added x .edit := by
  simp only [added,Bill.edit,m,ite_true,ite_eq_right (by decide: (1:Nat)≠0),Option.bind_some]
  unfold created;dsimp only
  cases x.line.desk.route x.line.mark (x.line.desk.indexedFork i j) <;>simp [fresh]

theorem keyChoice {r : WordAudit.Tick F P} (i : WordAudit.Issued u x b D E r) :
    r.key.map Prod.fst=Snapshot.loss x b := by
  rcases i.origin with ⟨rfl,e⟩|⟨k,δ,rfl,e,won,_⟩
  · rw [Snapshot.loss,ite_eq_left e];rfl
  rw [Snapshot.loss,ite_eq_right (by omega),won];rfl

def Authorized (u : Input F P) (x y : Sheet F P) (D E : Record) (b : Bill)
    (loss : Option Nat) (gate : Option (Birth F P)) :=
  Patch x.book y.book loss gate ∧ Valid u x.book loss gate ∧ gate.isSome=added x b ∧
    reward D+2*work gate≤reward E

theorem canonical (p : Debit a D y E b) :
    ∃gate,Authorized u x y D E b (Snapshot.loss x b) gate := by
  have cost:=Address.charge p
  have inc : reward D≤reward E:=by omega
  have joins (i j t d : Nat) (hit : x.line.desk.meet=some (i,j))
      (pay : Priced x.line x.book (x.book.fuse x.line i j t d) D E) :
      ∃gate, Patch (F:=F) x.book (x.book.fuse x.line i j t d) none gate ∧ Valid u x.book none gate ∧ gate.isSome=added x .edit ∧
        reward D+2*work gate≤reward E := by
    have g:=join x.line x.book i j t d
    refine ⟨_,g,⟨fun _ e=>(nomatch e),?_⟩,meets hit,?_⟩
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
    change ∃gate,Patch (F:=F) x.book (x.book.next x.line) none gate ∧ Valid u x.book none gate ∧ gate.isSome=added x .edit ∧ _
    unfold Books.next at pay ⊢
    cases m : x.line.desk.meet with
    | none=>exact ⟨_,idle _,⟨fun _ e=>(nomatch e),fun _ e=>nomatch e⟩,by simp [added,Bill.edit,m],inc⟩
    | some z=>rw [m] at pay;exact joins z.1 z.2 _ _ m pay
  | join hit _ _ pay=>exact joins _ _ _ _ hit pay
  | rise no _=>exact ⟨none,⟨rfl,fun _ _=>⟨rfl,rfl⟩,fun _ e=>nomatch e⟩,⟨fun _ e=>(nomatch e),fun _ e=>nomatch e⟩,by simp [added,Bill.edit,no],inc⟩
  | pulse=>exact ⟨none,⟨rfl,fun _ _=>⟨rfl,rfl⟩,fun _ e=>nomatch e⟩,⟨fun _ e=>(nomatch e),fun _ e=>nomatch e⟩,rfl,inc⟩
  | @release δ l q t d k E closed _ _ _ _ _ _ old pay=>
    have ky : Snapshot.loss x (.expire x q)=some k:=old.selected
    rw [ky]
    change ∃gate,Patch (F:=F) x.book q.result.book (some k) gate ∧ Valid u x.book (some k) gate ∧ gate.isSome=added x (.expire x q) ∧ _
    obtain ⟨pre,r,y,xs,app,tree,_,_,_,_,cold,_⟩:=old.split.detail
    have aged : ∀j,some k=some j→j∈x.book.cs:=by rintro j e;cases Option.some.inj e;exact old.mature.1
    cases spent : q.result.spent with
    | false=>
      rw [(cold spent).2.1]
      exact ⟨none,⟨rfl,fun _ _=>⟨rfl,rfl⟩,fun _ e=>nomatch e⟩,⟨aged,fun _ e=>nomatch e⟩,by simp [added,Bill.expire,spent],inc⟩
    | true=>
      unfold Finished at pay;rw [ite_eq_left spent] at pay
      obtain ⟨s,l,y,xs,app,_,stem,_,book,fee⟩:=pay
      rw [book]
      refine ⟨_,latch _ _ _ _ rfl rfl rfl,?_⟩
      unfold fresh;rw [stem,Option.map_some]
      constructor
      · refine ⟨aged,?_⟩
        intro g hg;cases Option.some.inj hg
        exact app.escrow.layout.order.trans (app.table.part.symm.append_right _)
      exact ⟨by simp [added,Bill.expire,spent],by simp only [work];omega⟩


theorem assigned {r : WordAudit.Tick F P} (p : Debit a D y E b) (i : WordAudit.Issued u x b D E r) :
    ∃gate,Authorized u x y D E b (r.key.map Prod.fst) gate := by
  rw [keyChoice i]
  exact canonical p

#print axioms assigned
end WordOrbit.Stamp
