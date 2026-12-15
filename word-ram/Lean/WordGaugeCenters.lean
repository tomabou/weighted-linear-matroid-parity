import WordGaugeDFS
import WordPriceFlux
/-! The complete phase uses linearly many frozen raw-price values, tagged
by their bud addresses, even when one giant cut is repeatedly hidden.
The proof is over executed debit edges, not a relaxed slope discipline. -/
namespace WordOrbit.Raw
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7400
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}
open ParityGuard (Role move)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
variable {s v : Frontline F P} {w : Books P} {i j k d t : Nat} {δ : Lex P} {c : Cutout}

open WordRelative.Source WordRelative
open WordOrbit.Address (axes)
open WordSize (now)
variable {ls : List (Invoice F P)} {ts : List (WordAudit.Tick F P)}
  {c₀ : Cursor sc u}

def centers (x : Sheet F P) :=
  ((axes x).filter fun i=>raw x.line i=.idle).map fun i=>(i,x.book.p i)

def additional (x y : Sheet F P) :=
  (axes y).filter fun i=>raw y.line i=.idle ∧
    (i∉axes x ∨ raw x.line i≠.idle ∨ y.book.p i≠x.book.p i)

def newCenters (x y : Sheet F P) := (additional x y).map fun i=>(i,y.book.p i)

theorem generationC (x y : Sheet F P) :
    centers y ⊆ centers x ++ newCenters x y := by
  intro v m
  obtain ⟨i,mi,rfl⟩:=List.mem_map.mp m
  obtain ⟨my,h⟩:=List.mem_filter.mp mi
  have idle : raw y.line i=.idle := _root_.of_decide_eq_true h
  by_cases old : i∈axes x ∧ raw x.line i=.idle ∧ y.book.p i=x.book.p i
  · rw [old.2.2]
    exact List.mem_append_left _ (List.mem_map_of_mem
      (List.mem_filter.mpr ⟨old.1,decide_eq_true old.2.1⟩))
  apply List.mem_append_right
  apply List.mem_map_of_mem
  exact List.mem_filter.mpr ⟨my,decide_eq_true ⟨idle,by grind⟩⟩

theorem edits (p : Debit a D y E b) :
    ∃t d,∀i,i≠t → i≠d → raw x.line i=.idle → y.book.p i=x.book.p i := by
  let δ := now x-now y
  have shift (i : Nat) (idle : raw x.line i=.idle) :
      (shifted x.line x.book δ).p i=x.book.p i := by rw [rawTick,idle];rfl
  rcases (WordSize.actualFlux p).2.2 with eq|⟨t,d,h,eq⟩
  · exact ⟨0,0,fun i _ _ idle=>(congrFun eq i).trans (shift i idle)⟩
  refine ⟨t,d,fun i ne nd idle=>?_⟩
  rw [eq,ite_eq_right ne,ite_eq_right nd];exact shift i idle

theorem centerCost (p : Debit a D y E b) :
    (newCenters x y).length ≤ (changed x y).length+2 := by
  obtain ⟨t,d,eq⟩:=edits p
  have sub : additional x y ⊆ changed x y ++ [t,d] := by
    intro i m
    obtain ⟨my,h⟩:=List.mem_filter.mp m
    obtain ⟨idle,diff⟩ : raw y.line i=.idle ∧
        (i∉axes x ∨ raw x.line i≠.idle ∨ y.book.p i≠x.book.p i) :=
      _root_.of_decide_eq_true h
    by_cases fresh : i=t ∨ i=d
    · exact List.mem_append_right _ (by simp [fresh])
    apply List.mem_append_left
    apply List.mem_filter.mpr
    exact ⟨my,decide_eq_true (by
      rcases diff with mx|act|ne
      · exact .inl mx
      · exact .inr fun e=>act (e.symm.trans idle)
      exact .inr fun e=>ne (eq i (fun z=>fresh (.inl z)) (fun z=>fresh (.inr z))
        (e.symm.trans idle)))⟩
  have nd : (additional x y).Nodup :=
    p.after.state.mounted.st.armed.ready.live.sparse.1.filter _
  simpa only [newCenters,List.length_map,List.length_append,List.length_cons,List.length_nil]
    using ParityForecast.distinct_cost nd sub

def catalog (last : Sheet F P) (ls : List (Invoice F P)) :=
  centers (head last ls) ++ (edges last ls).flatMap (fun p=>newCenters p.1 p.2)

theorem catalogCost (p : Chain a D y E bs ts ls) :
    (catalog y ls).length ≤ (centers x).length + (refreshes y ls).length+2*ls.length := by
  unfold catalog refreshes
  induction p with
  | stop => simp [edges,head]
  | cons _ paid issued _ _ _ rest ih =>
    have cost := centerCost paid
    simp only [List.length_append,List.length_cons,edges,head_cons,
      List.flatMap_cons,issued.whereAt,root rest] at ih ⊢
    omega

theorem containsC (p : Chain a D y E bs ts ls) :
    centers y ⊆ catalog y ls ∧ ∀r∈ls,centers r.tick.base ⊆ catalog y ls := by
  induction p with
  | stop => simp [catalog,head,edges]
  | @cons x a D y z E G b bs r ts m ls δ step paid issued act fee price rest ih =>
    have sub : catalog z ls ⊆ catalog z (⟨m,r,δ⟩::ls) := by
      simp only [catalog,edges,head_cons,List.flatMap_cons,issued.whereAt,root rest]
      intro i mi
      rcases List.mem_append.mp mi with t|t
      · rcases List.mem_append.mp (generationC _ _ t) with f|f
        · exact List.mem_append_left _ f
        exact List.mem_append_right _ (List.mem_append_left _ f)
      exact List.mem_append_right _ (List.mem_append_right _ t)
    refine ⟨fun _ mi=>sub (ih.1 mi),?_⟩
    intro q mq i mi
    rcases List.mem_cons.mp mq with rfl|later
    · exact List.mem_append_left _ mi
    exact sub (ih.2 q later mi)


theorem phaseCenters (p : Phase c₀ ls) :
    (catalog (contactAt c₀).x ls).length ≤ 444*grand u ∧
    centers (contactAt c₀).x ⊆ catalog (contactAt c₀).x ls ∧
    ∀r∈ls,centers r.tick.base ⊆ catalog (contactAt c₀).x ls := by
  obtain ⟨D,E,bs,ts,t,c⟩:=p.trace
  obtain ⟨_,live⟩:=t
  have size : (centers c₀.x).length≤6*grand u := by
    rw [centers,List.length_map]
    exact Nat.le_trans (List.length_filter_le _ _) (c₀.ok.state.bounded live).2
  have steps:=p.bound.1
  have updates:=(phase p).2.1
  have cost:=catalogCost c
  exact ⟨by omega,containsC c⟩


theorem frozen (m : i∈axes x) (q : raw x.line i=.idle) : (i,x.book.p i)∈centers x :=
  List.mem_map_of_mem (List.mem_filter.mpr ⟨m,decide_eq_true q⟩)

theorem share (a : Ready sc u x) (m : i∈axes x) (idle : x.line.desk.s.g.role i=.idle)
    (own : x.line.mark (x.line.desk.s.g.block i)=some d) :
    d∈axes x ∧ x.line.desk.s.g.role d=.idle ∧
    (d,x.book.p d)∈centers x ∧ x.line.desk.s.g.h d=x.book.p d := by
  obtain ⟨ad,e⟩:=Signed.leaf a.state.toRoundInvariant m idle own
  have marks:=a.state.mounted.st.escrow.marks _ _ own
  exact ⟨marks.1,ad,frozen marks.1 (by simp [raw,marks.2.1,own,ad]),e⟩

theorem router (a : Ready sc u x) (m : i∈axes x) (idle : x.line.desk.s.g.role i=.idle) :
    (i,x.line.desk.s.g.h i)∈centers x ∨
    ∃d,x.line.mark (x.line.desk.s.g.block i)=some d ∧ (d,x.book.p d)∈centers x ∧
      ∃f,Tagged sc (List.range (grand u)) (x.line.desk.s.g.h i + x.book.p d) f ∧
        ∀l,f l≠0 → l<grand u ∧ x.line.desk.s.owner l=x.line.desk.s.g.block i ∧
          f l=2*ForestLine.coeff x.line.desk.shelf.B l := by
  have st:=a.state.mounted.st
  cases own : x.line.mark (x.line.desk.s.g.block i) with
  | none =>
    left
    have bare := fun k mk => st.ports.unmarked st.escrow.toNetwork own (l:=k) mk
    rw [st.escrow.passive _ m idle,WordSize.uncovered bare]
    exact frozen m (by simp [raw,own,idle])
  | some d =>
    obtain ⟨_,_,tag,e⟩:=share a m idle own
    by_cases eq : i=d
    · left;rw [eq,e];exact tag
    exact .inr ⟨d,rfl,tag,Signed.route a.state.toRoundInvariant m idle own eq⟩

#print axioms router
#print axioms phaseCenters
end WordOrbit.Raw
