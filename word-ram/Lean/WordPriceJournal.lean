import WordPriceFlux
namespace WordSize
open Lean.Grind ParityCode ParityPrice ParityGuard ParityProgressWitness ParityShieldPort
  PortChart.Exit ForestLine.Executable
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
set_option linter.unusedSectionVars false
variable {F P : Type} [IntModule P] [LE P] [DecidableLE P] [DecidableEq F] [Field F]
  {sc : Scalars P} {u : Input F P} {a : Desk F P} {s : Frontline F P}
  {w : Books P} {mark : Nat → Option Nat}
  {i j k d t B S M A H n : Nat} {δ : Lex P} {π : Axis (Lex P)}

variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {z : Frontline F P} {v : Books P} {c : Cutout}

open ParityBud BoardWalk RoundState RoundState.Rotor Reopen
open PortController (span grand)
variable {x y e : Sheet F P} {D E : PortLedger.Record} {bill : Bill}
  {go : Rotor.Ready sc u x} {bs : List Bill} {T : Nat}

open ParityDefect (single)
variable {L : List Nat} {h : Harvest F P} {g : Nat × Nat}
open ParityPriceDigits (count)


open Chronicle WordOrbit WordRelative.Source
variable {W : Nat} {table : TensorBlocks.Table}
  {ls : List (WordOrbit.Invoice F P)} {ts : List (WordAudit.Tick F P)} {c₀ : Rotor.Cursor sc u}

/-- Retime an existing phase against the exact terminal state. Every base
sheet is already on its audit tick; no alternate run is generated. -/
def firstSheet (y : Sheet F P) : List (WordOrbit.Invoice F P) → Sheet F P
  | [] => y
  | r::_ => r.tick.base

def retime (y : Sheet F P) : List (WordOrbit.Invoice F P) → List (WordOrbit.Invoice F P)
  | [] => []
  | r::rs => {r with amount:=now r.tick.base-now (firstSheet y rs)} :: retime y rs

def dropAmount (r : WordOrbit.Invoice F P) := (r.patch,r.tick)
def tape (ls : List (WordOrbit.Invoice F P)) := ls.map dropAmount

theorem sameTape (y : Sheet F P) (ls : List (WordOrbit.Invoice F P)) :
    tape (retime y ls)=tape ls := by
  induction ls with
  | nil => rfl
  | cons r l ih =>
    unfold tape at *
    simp only [retime,List.map_cons,ih];rfl

theorem firstEq (p : WordOrbit.Chain go D y E bs ts ls) :
    firstSheet y ls=x := by
  cases p with
  | stop => rfl
  | cons _ _ issued _ _ _ _ => exact issued.whereAt

def ExactAmount (sc : Scalars P) (u : Input F P) (r : WordOrbit.Invoice F P) :=
  ∃ (a : Rotor.Ready sc u r.tick.base) (y : Sheet F P),
    a.step=some y ∧ r.amount=now r.tick.base-now y

theorem canonical (p : WordOrbit.Chain go D y E bs ts ls) :
    WordOrbit.Chain go D y E bs ts (retime y ls) ∧
      ∀ r∈retime y ls,ExactAmount sc u r := by
  induction p with
  | stop off hit => exact ⟨.stop off hit,by simp [retime]⟩
  | @cons x a D y z E G b bs r ts m ls δ step paid issued act fee _ rest ih =>
    rw [retime]
    refine ⟨.cons step paid issued act fee ?_ ih.1,?_⟩
    · simp only [firstEq rest,issued.whereAt]
      exact actualFlux paid
    intro r m
    rcases List.mem_cons.mp m with rfl|mem
    · unfold ExactAmount
      dsimp only
      rw [firstEq rest,issued.whereAt]
      exact ⟨a,y,step,rfl⟩
    · exact ih.2 r mem

theorem canonPhase (p : Phase c₀ ls) :
    Phase c₀ (retime (contactAt c₀).x ls) ∧
      ∀ r∈retime (contactAt c₀).x ls, ExactAmount sc u r := by
  obtain ⟨d,e,b,t,track,tr⟩ := p.trace
  exact ⟨⟨⟨d,e,b,t,track,(canonical tr).1⟩,p.ready,p.endSafe,p.post⟩,(canonical tr).2⟩

variable {tx : List (List (WordOrbit.Invoice F P))}
    {ans : Option (ParityLayout.Pairs Nat)}

theorem canonJournal (j : Journal c₀ tx ans) :
    ∃ tx', Journal c₀ tx' ans ∧ tx'.map tape=tx.map tape ∧
      ∀ l∈tx', ∀ r∈l, ExactAmount sc u r := by
  induction j with
  | endAt p stop =>
    obtain ⟨q,e⟩ := canonPhase p
    exact ⟨_,.endAt q stop,by simp only [List.map_cons,List.map_nil,sameTape],
      by simpa only [List.mem_singleton,forall_eq] using e⟩
  | moreAt p busy _ ih =>
    obtain ⟨_,tr,eq,all⟩ := ih
    obtain ⟨q,e⟩ := canonPhase p
    refine ⟨_,.moreAt q busy tr,by simp only [List.map_cons,sameTape,eq],?_⟩
    intro l m
    rcases List.mem_cons.mp m with rfl|mem
    · exact e
    · exact all _ mem

#print axioms canonJournal
end WordSize

