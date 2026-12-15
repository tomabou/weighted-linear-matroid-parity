import WordGaugeOpenRoster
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

namespace Color
open BoardCalendar BoardWalk
variable {G : Book P} {xs : Legs} {q : Tiles} {pool : Nat→Roster} {l : Log F P}

/-- The only per-axis flags required for a wake/turn/fold. -/
structure Tags where
  plus : Bool
  idle : Bool
  candidate : Bool

def read (G : Book P) (i : Nat) : Tags :=
  ⟨decide (G.g.role i=.plus),decide (G.g.role i=.idle),G.candidate i⟩

def localAt (site : Bool) (gate : Option Nat) (stem i : Nat) : Tags :=
  match gate with
  | none=>⟨false,site,false⟩
  | some g=>⟨site && decide (if g=stem then i≠stem else i=stem),false,site⟩

theorem wake (re : Reach T sc u x) (mj : j∈x.line.desk.shelf.axes)
    (idle : x.line.desk.s.g.role j=.idle) (mi : i∈x.line.desk.shelf.axes) (r : Nat) :
    read (x.line.rising r j).desk.s i=
      if x.line.desk.s.g.block i=x.line.desk.s.g.block j then
        localAt (read x.line.desk.s i).idle (some j) (head x.line j) i
      else read x.line.desk.s i := by
  change read (x.line.desk.s.wake (x.line.pool j) r j) i=_
  by_cases e:x.line.desk.s.g.block i=x.line.desk.s.g.block j
  · obtain ⟨site,send⟩:=openRoster re.authorized.1.state.toRoundInvariant (rear re) mj idle mi e
    rw [ite_eq_left e,localAt]
    simp only [read,Book.wake,ite_eq_left e]
    by_cases h:j=head x.line j
    · simp [send,←h,site] <;> grind
    simp [send,h,site] <;> grind
  simp only [read,Book.wake,ite_eq_right e]

theorem direct (G : Book P) (i d : Nat) :
    read (G.reorient d) i=
      if G.g.block i=G.g.block d then localAt (read G i).candidate (some d) d i
      else read G i := by
  by_cases e:G.g.block i=G.g.block d
  · simp [read,Book.reorient,e,localAt] <;> grind
  simp only [read,Book.reorient,ite_eq_right e]

def visible (pre : Option Nat) (mouth i : Nat) (available : Bool) :=
  available && decide (pre=none ∨ i≠mouth)

theorem foldOld {A : Desk F P} (fr : A.shelf.Fresh (A.tag c t d)) (mi : i∈A.shelf.axes) :
    read (A.clip c t d).s i=
      if A.s.activeKey c (A.s.g.block i) then
        localAt (visible (A.s.before c) (A.s.mouth c) i (read A.s i).candidate) (some d) d i
      else read A.s i := by
  have ht:i≠t:=fun e=>fr.1 (e ▸ mi)
  have hd:i≠d:=fun e=>fr.2.1 (e ▸ mi)
  by_cases e:A.s.activeKey c (A.s.g.block i)
  · simp [read,Desk.clip,Book.fold,Book.kept,e,ht,hd,Book.keep,localAt,visible] <;> grind
  simp [read,Desk.clip,Book.fold,Book.kept,e,ht,hd]

theorem bornTip {A : Desk F P} (fr : A.shelf.Fresh (A.tag c t d))
    (ok : A.s.candidate t=false) :
    read (A.clip c t d).s t=localAt false (some d) d t := by
  have ne:t≠d:=fr.2.2
  simp [read,localAt,Desk.clip,Book.fold,Book.kept,Book.keep,ne,ok]

theorem bornBud (G : Book P) (c : Cutout) (t d : Nat) :
    read (G.fold c t d) d=localAt (G.before c).isSome (some d) d d := by
  simp [read,Book.fold,localAt]

theorem activate (p : Roster) (e : p.stem∉p.ports) :
    localAt (decide (p.site i)) (some j) p.stem i=
      ⟨decide (p.send j i),false,decide (p.site i)⟩ := by
  rw [localAt]
  have h : (p.site i ∧ (if j=p.stem then i≠p.stem else i=p.stem)) ↔ p.send j i:=by
    unfold Roster.send Roster.site;grind only
  simp [←h]

def chosen (q : Tiles) (xs : Legs) (k : Nat) :=
  (xs.reverse.find? (fun t=> q.key t.1==k)).map Prod.fst

theorem chosen_cons {a z k : Nat} :
    chosen q ((a,z)::xs) k=
    (chosen q xs k).or (if q.key a=k then some a else none) := by
  unfold chosen
  simp only [List.reverse_cons,List.find?_append]
  cases xs.reverse.find? (fun t=> q.key t.1==k) <;> by_cases e:q.key a=k <;> simp [List.find?,e] <;> simp [beq_eq_false_iff_ne.mpr e]

#print axioms wake
#print axioms foldOld
#print axioms activate
end Color
end WordOrbit.Stamp
