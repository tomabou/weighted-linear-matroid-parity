import WordGaugeMachine
namespace PortChart.Exit.Reopen.Gauge.Word
open Lean.Grind ParityCode ParityPrice ParityBud ParityBR ParityRoute ForestChain
  ParityShieldPort ParityConnectGate ParityPeelPass ParityLayout
  ForestLine.Executable PortChart.Street Heritage
open Spine (depths)
open PortController (grand)
open ForestLine (coeff)
open ParityPriceRead (Enc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {s : Frontline F P} {w : Books P} {h : Harvest F P}
  {k i j l x y m n r : Nat} {b d : Bool} {g : Tray F}
  {routes : Nat→List Nat} {B : List Nat} {c : Wheel} {sc : Scalars P} {z : Disc}


attribute [local instance] instBEqLabel_wordGaugeLookup instLawfulBEqLabel_wordGaugeLookup

def Live (w : Books P) : Label→Prop
  | .inl x=>∃ k∈w.cs,w.sets k x=true
  | .inr k=>k∈w.cs

noncomputable def selectedPrice (w : Books P) (x : Label) : Lex P := by
  classical
  exact if Live w x then price w x else 0

def address (h : Harvest F P) (i : Nat) := ((pool h)[i]?).getD (.inl 0)

noncomputable def wanted (h : Harvest F P) (i : Nat) :=
  selectedPrice (reserve h.board) (address h i)

theorem slot {x : Label} (ml : x∈pool h) (l : Live (reserve h.board) x) :
    wanted h ((pool h).idxOf x)=price (reserve h.board) x := by
  have lt := List.idxOf_lt_length_iff.mpr ml
  have eq : address h ((pool h).idxOf x)=x := by
    rw [address,List.getElem?_eq_getElem lt,List.getElem_idxOf lt];rfl
  rw [wanted,eq,selectedPrice,ite_eq_left l]

theorem Bank.fine (bank : Bank sc n (reserve h.board)) (i : Nat) :
    Fine sc n (wanted h i) 8 := by
  rw [wanted,selectedPrice]
  split
  next live =>
    generalize address h i = l at *
    cases l with
    | inl x =>
      obtain ⟨k,m,o⟩ := live
      obtain ⟨f,b,p⟩ := bank.axis k m x o
      exact ⟨f,fun i=>Nat.le_trans (b i) (by decide),p⟩
    | inr k => exact bank.cut k live
  refine ⟨fun _=>0,fun _=>Nat.zero_le _,?_⟩
  rw [ParityChain.code_zero _ _ (fun _ _=>rfl),Enc,IntModule.zero_zsmul]
  change (0:P)+0=0;grind only

noncomputable def outDigit (sc : Scalars P) (n : Nat) (h : Harvest F P) (i : Nat) :=
  digits sc n (wanted h i)

theorem hit_low (a : h.Contact sc u)
    (bank : Bank sc n (reserve h.board)) {rank : Nat→Nat}
    (cs : WordRAM.GaugeClass.Classes (fun i d=>pack (outDigit sc n h i d)) rank (pool h).length n) :
    Represents sc n (reserve h.board) (hit h rank) := by
  intro k mk x on
  obtain ⟨ml,mr⟩ := slots a mk on
  rw [hit,decide_eq_true_eq,cs _ (List.idxOf_lt_length_iff.mpr ml) _
    (List.idxOf_lt_length_iff.mpr mr)]
  simp only [List.mem_range,outDigit,slot ml (show Live _ _ from ⟨k,mk,on⟩),
    slot mr (show Live _ _ from mk)]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro _
  exact pack_inj (Nat.le_trans ((Fine.recover (bank.axis k mk x on) (by decide)).1 j)
    (by decide : 4≤8)) ((Fine.recover (bank.cut k mk) (by decide)).1 j)

open WordRAM (atReg Small Mem Env Exec Eval)
variable {bits : Nat} {mem : Mem bits} {env : Env bits} {v : Nat→Nat→Int}

structure Prepared (sc : Scalars P) (n : Nat) (h : Harvest F P)
    (v : Nat→Nat→Int) : Prop where
  raw : ∀i<(pool h).length, ∀d≤n,(v i d).natAbs≤127
  low : ∀i<(pool h).length,Shadow sc n (wanted h i) (v i)

def codeClassify := WordRAM.Cmd.both WordRAM.GaugeNormalize.program WordRAM.GaugeClass.build

theorem emit (a : h.Contact sc u) (busy : h.Busy u)
    (pos : PositionedAll sc u h.front.desk.shelf h.ledger)
    (car : Chronicle.carried u h.ledger)
    (call : WordRAM.GaugeNormalize.Call env (pool h).length (grand u))
    (data : WordRAM.GaugeNormalize.In mem (pool h).length (grand u) v)
    (pre : Prepared sc (grand u) h v) :
    ∃ y ok c, Exec mem env codeClassify y c ∧ Answers h y ok ∧
      ∀ routes, (replay h routes ok).tray = post h routes ∧
        (replay h routes ok).table = nextRoutes h routes ∧
        (∀p∈readTape h routes ok,p.1∈(reserve h.board).cs ∧
          (reserve h.board).sets p.1 p.2=true) ∧
        c+11*(readTape h routes ok).length ≤ 12+171*grand u+708*(grand u*grand u) := by
  have bank := contact a busy pos
  have spec (i : Nat) : ∃ c,i<(pool h).length→Run (grand u) (v i) (outDigit sc (grand u) h i) c := by
    by_cases lt : i<(pool h).length
    · obtain ⟨c,r⟩ := run (pre.low _ lt) (bank.fine _) (by decide) (pre.raw _ lt)
      exact ⟨c,fun _=>r⟩
    exact ⟨fun _=>0,fun e=>False.elim (lt e)⟩
  have all (i : Nat) (lt : i<(pool h).length) := Classical.choose_spec (spec i) lt
  obtain ⟨mid,r₀,input⟩ := WordRAM.GaugeNormalize.execute data call all
  obtain ⟨y,r₁,_,rank,rnk,cs,_⟩ := WordRAM.GaugeClass.classify input call.count call.width
  have eq := same_contact a busy pos (hit_low a bank cs)
  rw [WordRAM.GaugeClass.total] at r₁
  refine ⟨y,_,_,.both r₀ r₁,answer a rnk,?_⟩
  intro routes
  obtain ⟨tr,l,valid⟩ := whole (a:=initialLog (rack h.board) routes)
    (ls:=(reserve h.board).cs.reverse) (ks:=h.board.new) (ok:=hit h rank)
    a.vault (fun _ m=>List.mem_reverse.mp m) eq
  refine ⟨congrArg Log.tray tr,congrArg Log.table tr,valid,?_⟩
  rw [List.length_reverse] at l
  obtain ⟨keys,axes,labels⟩ := dimensions a car
  have q : (readTape h routes (hit h rank)).length ≤ 2*grand u*(6*grand u) :=
    Nat.le_trans l (Nat.mul_le_mul keys axes)
  have price := Nat.mul_le_mul_left (grand u) (Nat.add_le_add_left (Nat.mul_le_mul_left 31 labels) 11)
  rw [Nat.mul_add (grand u) 11 (31*(8*grand u)),Nat.mul_left_comm (grand u) 31 (8*grand u),
    Nat.mul_left_comm (grand u) 8] at price
  rw [Nat.mul_assoc,Nat.mul_left_comm (grand u) 6] at q
  have pass := Nat.mul_le_mul_right (12+grand u*41) labels
  rw [Nat.mul_assoc, Nat.mul_add (grand u),←Nat.mul_assoc (grand u) (grand u) 41,
    Nat.mul_add 8] at pass
  omega

#print axioms emit
end PortChart.Exit.Reopen.Gauge.Word
