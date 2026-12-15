import BoardChronicleTiles
import WordAuditDoor
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}
open Reopen (tip)
open Reopen.Gauge (Docket)
open Reopen.Gauge.Heritage (Child)
open ParityConnectGate (Below)
open WordOrbit (Driven Contact)

def asks (w:Books P) (k j:Nat) :=
  decide (j≠k) && w.sets k (tip w j) &&
    w.cs.all (fun l=> !(w.sets l (tip w j) && w.sets k (tip w l)) || decide (l=j ∨ l=k))

theorem asked {w:Books P} {k j:Nat} (d:Docket w) (mk:k∈w.cs) (mj:j∈w.cs) :
    asks w k j=true ↔ Child w j k := by
  unfold asks
  rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  constructor
  · rintro ⟨⟨ne,h⟩,check⟩
    refine ⟨mj,ne,d.below mj mk h,?_⟩
    intro l ml sub top
    have r:=check _ ml
    simpa only [sub _ (d.both mj).1,top _ (d.both ml).1,Bool.and_self,Bool.not_true,
      Bool.false_or,decide_eq_true_eq] using r
  intro child
  refine ⟨⟨child.ne,child.below _ (d.both mj).1⟩,?_⟩
  intro l ml
  by_cases yes:w.sets l (tip w j) && w.sets k (tip w l)
  · rw [Bool.and_eq_true] at yes
    obtain ⟨a,b⟩:=yes
    simp [child.direct _ ml (d.below mj ml a) (d.below ml mk b)]
  simp [Bool.eq_false_iff.mpr yes]

structure Tick (F P:Type) where
  base:Sheet F P
  key:Option (Nat × Lex P)
  units:List Nat
  children:List Nat

variable {ts:List (Tick F P)} {r:Tick F P}

def bare (x:Sheet F P) : Tick F P := ⟨x,none,[],[]⟩
def due (u:Input F P) (x:Sheet F P) (k:Nat) (δ:Lex P) : Tick F P :=
  ⟨x,some (k,δ),(tileRequest u x.pre.line x.book x.routes x.pages k).units,
      x.book.cs.reverse.filter (asks x.book k)⟩

structure Issued (u:Input F P) (x:Sheet F P) (b:Bill)
    (D E:Record) (r:Tick F P) : Prop where
  whereAt:r.base=x
  units:dust E+r.units.length≤dust D
  children:dust E+r.children.length≤dust D
  origin:(r=bare x ∧ b.releases=0) ∨
    ∃k δ,r=due u x k δ ∧ b.releases=1 ∧ x.book.winner x.pre.line.desk x.pre.line.mark=some k ∧
      x.pre.cap=some (δ+δ) ∧ ∀j∈x.book.cs,asks x.book k j=true ↔ Child x.book j k

theorem silent (p:Debit a D y E b) (off:b.releases=0) :
    Issued u x b D E (bare x) := by
  have h:dust E≤dust D:=Nat.le_trans (Nat.le_add_right _ _) p.children
  exact ⟨rfl,h,h,.inl ⟨rfl,off⟩⟩

theorem nextOrStop (a:Ready sc u x) (track:Tracked u x D) (busy:0<x.debt u) :
    (a.step=none ∧ Contact x) ∨
    ∃y E b r,a.step=some y ∧ Debit a D y E b ∧ Issued u x b D E r := by
  obtain ⟨label,p⟩:=track
  cases idle:x.line.next with
  | some z =>
    obtain ⟨E,paid⟩:=a.edited p idle
    exact .inr ⟨_,E,_,_,a.stepEdit idle,paid,silent paid rfl⟩
  | none =>
    cases meet:x.line.desk.meet with
    | some hit =>
      obtain ⟨i,j⟩:=hit
      exact .inl ⟨a.stepDone idle meet,idle,i,j,meet⟩
    | none =>
      right
      have closed:=a.silence idle meet
      obtain ⟨_,_,_,_,_,_,cleared,basis,_⟩:=a.state.preparation p a.shield closed
      have before:=a.before closed
      have busy':0<x.pre.debt u:=by
        unfold Sheet.debt
        change 0<ParityDefect.defect (Sweeper.sweep x.line).desk.shelf.B (graph u)
        rw [basis];exact busy
      obtain ⟨δ,evt⟩:=before.state.choose busy' cleared
      rw [a.stepClosed idle closed evt.timed]
      unfold Ready.apply
      by_cases cap:x.pre.cap=some (δ+δ)
      · rw [ite_eq_left cap]
        have names:=RoundState.freshQueue x.pre.line
        obtain ⟨k,q,old⟩:=before.state.releaseFresh rfl cleared evt.timed evt.pos cap names
        obtain ⟨E,units,all,_,paid⟩:=a.entire p closed rfl (fun _=>names) evt cap old
        have eq:(a.before closed).take δ=some q:=old.cash
        rw [eq]
        have dock:=Slice.docket a.state.mounted.st a.state.mounted.stock.cab
        have mask:=fun j (mj:j∈x.book.cs)=>asked dock (k:=k) old.mature.1 mj
        exact ⟨_,E,_,due u x k δ,rfl,paid,rfl,units,all _ mask,
          .inr ⟨k,δ,rfl,rfl,old.selected,cap,mask⟩⟩
      rw [ite_eq_right cap]
      have paid:=a.moved p closed (before.state.advance evt cap)
      exact ⟨_,D,_,_,rfl,paid,silent paid rfl⟩

inductive Trace : {x:Sheet F P} → Ready sc u x → Record →
    Sheet F P → Record → List Bill → List (Tick F P) → Prop where
  | done {x:Sheet F P} {a:Ready sc u x} {D:Record} (stop:a.step=none) (hit:Contact x) :
    Trace a D x D [] []
  | next {x:Sheet F P} {a:Ready sc u x} {D:Record} {y z:Sheet F P} {E G:Record}
      {b:Bill} {bs:List Bill} {r:Tick F P} {ts:List (Tick F P)}
      (step:a.step=some y) (paid:Debit a D y E b) (issued:Issued u x b D E r)
      (tail:Trace paid.after E z G bs ts) : Trace a D z G (b::bs) (r::ts)

theorem Trace.driven (p:Trace a D y E bs ts) : Driven a D y E bs := by
  induction p with
  | done stop _ => exact .done stop
  | next step paid _ _ ih => exact .next step paid ih

theorem Trace.contact (p:Trace a D y E bs ts) : Contact y := by
  induction p with
  | done _ hit => exact hit
  | next _ _ _ _ ih => exact ih

theorem Trace.counts (p:Trace a D y E bs ts) :
    ts.length=bs.length ∧ (ts.flatMap Tick.units).length+dust E≤dust D ∧
    (ts.flatMap Tick.children).length+dust E≤dust D := by
  induction p with
  | done => simp
  | next _ _ issue _ ih =>
    have first:=issue.units
    have second:=issue.children
    simp only [List.length_cons,List.flatMap_cons,List.length_append]
    omega

theorem start (a:Ready sc u x) (track:Tracked u x D) (busy:0<x.debt u) :
    ∃ y E bs ts,Trace a D y E bs ts := by
  suffices aux:∀n,x.valRank u D≤n→∃ y E bs ts,Trace a D y E bs ts from aux _ (Nat.le_refl _)
  intro n
  induction n generalizing x D with
  | zero =>
    intro h
    rcases nextOrStop a track busy with ⟨stop,c⟩|⟨w,G,t,r,_,paid,_⟩
    · exact ⟨_,_,_,_,.done stop c⟩
    have:=paid.strict
    omega
  | succ n ih =>
    intro h
    rcases nextOrStop a track busy with ⟨stop,c⟩|⟨w,G,t,r,step,paid,issue⟩
    · exact ⟨_,_,_,_,.done stop c⟩
    have b : 0<w.debt u := by unfold Sheet.debt;rw [paid.basis];exact busy
    obtain ⟨y,E,bs,ts,tail⟩:=ih paid.after paid.next b (by have:=paid.strict;omega)
    exact ⟨y,E,_,_,.next step paid issue tail⟩

#print axioms start
#print axioms Trace.counts
end WordAudit
