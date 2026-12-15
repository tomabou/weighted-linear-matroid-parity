import PortTwinBody
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! A fixed-size program for the whole installation list. The exact
tape-derived transcript has two rank edits per card, no explicit
resets, and the matrix after the last card is ParityInstall.build. -/
namespace PortTwin
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live Returned)
open PortGauge.Deck (Gap Guard Anchor Saved Changes Still Focus Source Copy key steer steerFee)
open StencilGaugeLane (flags)
open ParityPeelPass (Gate)
open ParityInstall (Tags write build)
open PortChart.Replay (Untouched)
set_option maxHeartbeats 1900000
set_option maxRecDepth 6300
set_option linter.unusedSectionVars false

variable {F P : Type} {u : Input F P} {t : Table} {x y z : Ctrl F P}
    {N M A J E k i j n : Nat} {ps : List (Gate Nat)} {p : Gate Nat}
    {a : Tags Nat} {m : Nat→Nat} {s s₁ s₂ : Store F} {l : Nat}
    {col rev : Bool}

open StencilClipSpec (fresh)
open FiveStore (Mat Op dense)
open FiveStoreBudget (credit tick adds forced)
open ParityPeelPass (Before)
variable {B : Recipe .rect (2*l) (4*l+1)}

def cards (N M A : Nat) (x : Ctrl F P) (a : Tags Nat) (m : Nat→Nat) :
    Nat→List (Gate Nat)→Prop
  | _,[] => True
  | J,p::ps => Card N M A x a m p J ∧ cards N M A x a m (J+7) ps

theorem cards.move (c : cards N M A x a m J ps) (g : Still (M+N) A x y) :
    cards N M A y a m J ps := by
  induction ps generalizing J with
  | nil => trivial
  | cons p ps ih => exact ⟨c.1.keep g,ih c.2⟩

def repeatCmd (B : Recipe .rect (2*l) (4*l+1)) := loop (.le 42 41) (body B)
def cmd (B : Recipe .rect (2*l) (4*l+1)) := steer B.tab ;;ₚ repeatCmd B
def fee (B : Recipe .rect (2*l) (4*l+1)) (n count j : Nat) :=
  steerFee (physical n)+(amount B n count j+1)

theorem amount_add (B : Recipe .rect (2*l) (4*l+1)) (n count i j : Nat) :
    amount B n (count+1) (i+j) = amount B n 1 i+amount B n count j := by
  unfold amount expense;rw [Nat.add_mul,Nat.add_mul];omega

variable [Field F] {U : Mat F}

def ops (a : Tags Nat) (m : Nat→Nat) : Mat F → List (Gate Nat) → List (Op F)
  | _, [] => []
  | T, p::ps => StencilTwin.row a T p ::
      StencilTwin.column a m (dense T (StencilTwin.row a T p)) p ::
      ops a m (write a m T p) ps

theorem lengths (a : Tags Nat) (m : Nat→Nat) (U : Mat F) (ps : List (Gate Nat)) :
    (ops a m U ps).length=2*ps.length ∧ adds (ops a m U ps)=2*ps.length ∧
    forced (ops a m U ps)=0 ∧ ∀o∈ops a m U ps,credit o=1 := by
  induction ps generalizing U with
  | nil => simp [ops,adds,forced]
  | cons p ps ih =>
    obtain ⟨len,ad,fo,all⟩ := ih (write a m U p)
    refine ⟨by rw [ops,List.length_cons,List.length_cons,len,List.length_cons];omega,?_,?_,?_⟩
    · change 1+(1+adds (ops a m (write a m U p) ps))=_
      rw [ad,List.length_cons];omega
    · change 0+(0+forced (ops a m (write a m U p) ps))=0
      rw [fo]
    intro o h
    rw [ops] at h
    rcases List.mem_cons.mp h with rfl|h
    · rfl
    rcases List.mem_cons.mp h with rfl|h
    · rfl
    exact all o h

def Vacant (U : Mat F) (ps : List (Gate Nat)) := ∀p∈ps,fresh U p.col p.row

theorem Vacant.tail (h : Vacant U (p::ps)) (o : (p::ps).Pairwise Before) :
    Vacant (write a m U p) ps := by
  intro q hq
  have e := (List.pairwise_cons.mp o).1 q hq
  exact StencilTwin.keep (h q (List.mem_cons_of_mem p hq)) e.col e.row

variable [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem play (B : Recipe .rect (2*l) (4*l+1)) (sc : Scalars P)
    (h : Cursor B.tab u s M A J (J+7*ps.length) x)
    (c : cards (physical u.n) M A x a m J ps) (v : Vacant (eval s) ps)
    (o : ps.Pairwise Before) :
    ∃ y s₂ j, Runs sc u (repeatCmd B) x y (amount B u.n ps.length j+1) ∧
      FiveStoreBudget.run (width u.n) s (ops a m (eval s) ps)=some (s₂,j) ∧
      eval s₂=build a m (eval s) ps ∧ Guard B.tab u M A x y ∧
      Cursor B.tab u s₂ M A (J+7*ps.length) (J+7*ps.length) y := by
  induction ps generalizing s J x with
  | nil =>
    have stop : PortChart.test x (.le 42 41) := by
      rw [test,h.anchor.stop,h.anchor.cursor];simp
    exact ⟨x,s,0,(Runs.stop sc u stop (body B)).mono (by omega),rfl,rfl,
      Guard.refl _,by simpa using h⟩
  | cons p ps ih =>
    have start : ¬PortChart.test x (.le 42 41) := by
      rw [test,h.anchor.stop,h.anchor.cursor,List.length_cons];omega
    obtain ⟨q,b,d,i,j,go,r,g,spec,pass,next⟩ := bodyRun B sc h c.1 (v p List.mem_cons_self)
    have endAt : J+7*(p::ps).length=J+7+7*ps.length := by rw [List.length_cons];omega
    rw [endAt] at next
    have fresh' : Vacant (eval d) ps := by rw [spec];exact v.tail o
    obtain ⟨y,e,k,rest,trace,matrix,last,post⟩ :=
      ih next (cards.move c.2 (pass.still h.gap)) fresh' (List.pairwise_cons.mp o).2
    refine ⟨y,e,i+j+k,(Runs.again start go rest).mono ?_,?_,?_,pass.trans last,?_⟩
    · rw [List.length_cons,amount_add,amount_one];omega
    · rw [ops,FiveStoreBudget.run,r,Option.bind_some]
      dsimp only
      rw [←(FiveStoreBudget.tick_spec r).1,FiveStoreBudget.run,g,Option.bind_some]
      dsimp only
      rw [←spec,trace,Option.map_some,Option.map_some,Nat.add_assoc]
    · rw [matrix,spec];rfl
    rw [endAt];exact post

#print axioms lengths
#print axioms play
end PortTwin

