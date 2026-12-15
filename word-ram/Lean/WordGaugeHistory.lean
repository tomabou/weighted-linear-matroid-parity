import WordGaugePlus
import WordSourceDriver
/-! The same invoices, including the final live sheet, carry the
sender-intercept catalogue and a linear raw-price maintenance bill. -/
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
variable {ls : List (Invoice F P)} {ts : List (WordAudit.Tick F P)}
  {c₀ : Cursor sc u}

def head (last : Sheet F P) : List (Invoice F P) → Sheet F P
  | [] => last
  | r::_ => r.tick.base

def edges (last : Sheet F P) : List (Invoice F P) → List (Sheet F P × Sheet F P)
  | [] => []
  | r::rs => (r.tick.base,head last rs) :: edges last rs

def history (last : Sheet F P) (ls : List (Invoice F P)) :=
  keys (head last ls) ++ (edges last ls).flatMap (fun p=>newKeys p.1 p.2)

def refreshes (last : Sheet F P) (ls : List (Invoice F P)) :=
  (edges last ls).flatMap (fun p=>changed p.1 p.2)

theorem root (p : Chain a D y E bs ts ls) : head y ls=x := by
  cases p with
  | stop => rfl
  | cons _ _ issued _ _ _ _ => exact issued.whereAt

theorem head_cons (r : Invoice F P) : head y (r::ls) = r.tick.base := rfl

theorem counts (p : Chain a D y E bs ts ls) :
    (history y ls).length ≤ (keys y).length+ls.length ∧
    (refreshes y ls).length + (active x).length + 4*reward D ≤
      (active y).length+4*reward E+10*ls.length := by
  unfold history refreshes
  induction p with
  | stop => simp [edges,head]
  | cons _ paid issued _ _ _ rest ih =>
    have old := charges paid
    have c := debitKey paid
    simp only [List.length_append,List.length_cons,edges,head_cons,
      List.flatMap_cons,issued.whereAt,root rest] at ih ⊢
    omega

theorem covers (p : Chain a D y E bs ts ls) :
    keys y ⊆ history y ls ∧ ∀r∈ls,keys r.tick.base ⊆ history y ls := by
  induction p with
  | stop => simp [history,head,edges]
  | @cons x a D y z E G b bs r ts m ls δ step paid issued act fee price rest ih =>
    have sub : history z ls ⊆ history z (⟨m,r,δ⟩::ls) := by
      simp only [history,edges,head_cons,List.flatMap_cons,issued.whereAt,root rest]
      intro i mi
      rcases List.mem_append.mp mi with t|t
      · rcases List.mem_append.mp (generation paid t) with f|f
        · exact List.mem_append_left _ f
        exact List.mem_append_right _ (List.mem_append_left _ f)
      exact List.mem_append_right _ (List.mem_append_right _ t)
    refine ⟨fun _ mi=>sub (ih.1 mi),?_⟩
    intro q mq i mi
    rcases List.mem_cons.mp mq with rfl|later
    · exact List.mem_append_left _ mi
    exact sub (ih.2 q later mi)

def Bounded (u : Input F P) (last : Sheet F P) (ls : List (Invoice F P)) :=
  (history last ls).length≤38*grand u ∧
  (refreshes last ls).length≤374*grand u ∧
  keys last ⊆ history last ls ∧ ∀r∈ls,keys r.tick.base ⊆ history last ls

theorem phase (p : Phase c₀ ls) : Bounded u (contactAt c₀).x ls := by
  obtain ⟨D,E,bs,ts,t,c⟩:=p.trace
  obtain ⟨r,⟨_,live⟩,_⟩:=c.accounts.2.1.path.last t
  have charge:=live.rewardBound
  have size:= (r.state.bounded live).2
  have f : (keys (contactAt c₀).x).length≤6*grand u := by
    rw [keys,List.length_map];exact Nat.le_trans (List.length_filter_le _ _) size
  have g : (active (contactAt c₀).x).length≤6*grand u :=
    Nat.le_trans (List.length_filter_le _ _) size
  have n := p.bound.1
  obtain ⟨k,m⟩:=counts c
  exact ⟨by omega,by omega,covers c⟩

theorem journal {tx : List (List (Invoice F P))} {ans : Option (ParityLayout.Pairs Nat)}
    (p : Journal c₀ tx ans) :
    ∀ l∈tx,∃ last, Bounded u last l := by
  induction p with
  | endAt p _ =>
    intro l m
    rw [List.mem_singleton.mp m]
    exact ⟨_,phase p⟩
  | moreAt p _ _ ih =>
    intro l m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨_,phase p⟩
    exact ih _ m

#print axioms phase
#print axioms journal
end WordOrbit.Raw

