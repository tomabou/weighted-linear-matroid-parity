import WordFieldOpenRun
import WordFieldMask
import WordFieldPeriod
namespace WordField
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Sweeper
open WordOrbit.Address
open FiveStore (Op Store eval dense width)
open FiveStoreBudget (tick tick_spec adds forced run)
open PortOwnership (Owned Lift)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s z y : Frontline F P} {w : Books P}
  {name : Nat→Nat} {S T U : Store F} {i j r d top b n m c k : Nat}
  {es fs : List (Op F)}
namespace Gate
def cold (s : Frontline F P) (name : Nat→Nat) (d r p : Nat) :=
  occupied s name p && decide (p≠name d ∧ p≠name r)

theorem has (s : Frontline F P) (name : Nat→Nat) (p : Nat) :
    occupied s name p=true ↔ ∃ i,live s i ∧ name i=p := by
  unfold occupied
  cases e : s.desk.shelf.axes.find? (fun i=>name i=p) with
  | none =>
    constructor
    · intro t;contradiction
    rintro ⟨i,m,h⟩
    have l := List.find?_eq_none.mp e i m
    simp [h] at l
  | some i => exact ⟨fun _=>⟨i,List.mem_of_find?_eq_some e,by simpa using List.find?_some e⟩,fun _=>rfl⟩

theorem support (h : Model s name top S) (v : s.desk.shelf.Sparse)
    (nz : s.desk.shelf.M d r≠0)
    (sub : ∀ i,live z i↔live s i ∧ ¬(i=d ∨ i=r)) :
    occupied z name=cold s name d r := by
  have md : live s d := List.mem_append_left _ (v.2 _ _ nz).1
  have mr : live s r := List.mem_append_right _ (v.2 _ _ nz).2
  funext p
  apply Bool.eq_iff_iff.mpr
  rw [cold,Bool.and_eq_true,decide_eq_true_eq,has,has]
  constructor
  · rintro ⟨i,mi,rfl⟩
    obtain ⟨m,not⟩:=(sub i).mp mi
    exact ⟨⟨i,m,rfl⟩,fun e=>not (.inl (h.inj _ _ m md e)),fun e=>not (.inr (h.inj _ _ m mr e))⟩
  rintro ⟨⟨i,m,rfl⟩,a,b⟩
  exact ⟨i,(sub i).mpr ⟨m,fun e=>e.elim (fun g=>a (congrArg name g)) (fun g=>b (congrArg name g))⟩,rfl⟩
end Gate
open Gate (rankOp occupied cold)

theorem MaskOpening.stream {next : Nat→Nat} {high : Nat}
    (opn : MaskOpening s z i j d k) (h : Model s name top S) (v : s.desk.shelf.Sparse)
    (nz : s.desk.shelf.M i j≠0)
    (a : Agree s z name next top high) (b : Nat) :
    ∃ y es T,
      (∀ l,live y l→live s l) ∧ occupied y name=cold s name i j ∧
      Counted b S T (rankOp s y name (.openAt i j)::es) (4+2*k) 0 ∧
      Model z next high T := by
  obtain ⟨y,p,lost,sp,here,both,del,post,_,_,bound⟩:=opn
  have subset (l : Nat) (m : live y l) : live s l:=((here l).mp m).1
  have hold : Agree s y name name top top :=
    ⟨⟨fun i m=>h.lt _ (subset i m),fun i j m n=>h.inj _ _ (subset i m) (subset j n)⟩,
      Nat.le_refl _,fun _ _ _=>rfl,fun i no m=>False.elim (no (subset i m))⟩
  have switch : Agree y z name next top high :=
    ⟨a.toIndexed,a.ge,fun i m n=>a.keep _ (subset i m) n,
      fun i no n=>a.new _ (fun e=>no (both i n e)) n⟩
  obtain ⟨U,bare,mid⟩:=del.execute h v hold b
  obtain ⟨T,hot,final⟩:=post.execute mid sp switch b
  refine ⟨y,detach F ([d].map name)++program y z name next p lost,T,subset,Gate.support h v nz here,?_,final⟩
  exact (bare.plus hot).le (by rw [List.length_cons,List.length_nil];omega) (Nat.le_refl _)

#print axioms MaskOpening.stream
end WordField
namespace WordRAM.FieldCPU
open Lean.Grind Ordinary Native ParityCode ParityPrice ForestLine.Executable
open PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordOrbit WordRelative WordRelative.Source
open PortController (grand)
open PortBill (physical)
open FiveBound (width)
open FiveStore (Op)
open WordOrbit.Address (advance fresh)
open RollKernel (Recipe)
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f k top allowance renew j reads host : Nat} {sc : Scalars P} {u : Input F P}
  {C : Codec F f} {weights : Ix b→ Word b} {prog : List Code}
  {S T : FiveStore.Store F} {es : List (Op F)} {name : Nat→Nat}
  {a : Recipe .rect (2*k) (4*k+1)} {tab : TensorBlocks.Table}
  {x y : Sheet F P} {D E : PortLedger.Record} {v : Ready sc u x}
  {g : Bill} {r : WordAudit.Tick F P} {m : Slip} {δ : Lex P}
  {s : Machine b f} {inv : Invoice F P} {ls : List (Invoice F P)} {c : Cursor sc u}

theorem loadedPower (legal : u.Legal) (ph : Phase c ls) (a : Recipe .rect (2*k) (4*k+1)) :
    ((4*prep a u.n+rate a u.n)*slots ls)^(2*k)≤(102*coeff a)^(2*k)*u.n^(5*k+1) := by
  have p : prep a u.n ≤ 4*rate a u.n := by
    have h:=prep_le a (Nat.lt_of_lt_of_le legal.1 legal.2.1)
    rw [Nat.mul_assoc 4] at h
    unfold rate;omega
  have q : 4*prep a u.n+rate a u.n≤17*rate a u.n := by omega
  apply Nat.le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right (slots ls) q) _)
  rw [Nat.mul_assoc 17,Nat.mul_pow 17]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (phasePower legal ph a))
  rw [←Nat.mul_assoc,←Nat.mul_pow,←Nat.mul_assoc 17,show (17:Nat)*6=102 by decide]
  exact Nat.le_refl _

#print axioms loadedPower
end WordRAM.FieldCPU
