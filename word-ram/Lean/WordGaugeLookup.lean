import WordGaugePick
import WordGaugeClass
namespace WordRAM.GaugeClass
variable {b m i j : Nat} {h : Mem b} {ρ : Env b} {r : Nat→Nat}

def diff : Expr := .add rank
  (.mul (.reg .scale) (.load .label (.reg .inner) .zero .zero))

theorem query (classes : Ranks h m r) (x : atReg ρ .outer i)
    (y : atReg ρ .inner j) (neg : atReg ρ .scale (-1)) (lt : i<m) (rt : j<m) :
    Eval h ρ diff ((r i:Int) - r j) 11 := by
  have si := classes.small _ lt
  have sj := classes.small _ rt
  have a : Eval h ρ rank (r i) 4 := by
    rw [←classes.read _ lt];exact .load (var_read x) zero_read zero_read
  have c : Eval h ρ (.load .label (.reg .inner) .zero .zero) (r j) 4 := by
    rw [←classes.read _ rt];exact .load (var_read y) zero_read zero_read
  have mul : Fits b ((-1:Int)*(r j:Int)) := by simp [Fits];exact sj
  have add : Fits b ((r i:Int)+(-1)*(r j:Int)) := by
    unfold Fits
    unfold Small at si sj
    omega
  rw [show (r i:Int)-r j=(r i:Int)+(-1)*(r j:Int) by omega]
  exact .add a (.mul (var_read neg) c mul) add

theorem total (m n : Nat) :
    cost m n = 8+8*m+n*(11+31*m) := by
  unfold cost
  rw [show 4+m*14+(4+m*17)+3=11+31*m by omega]
  omega

#print axioms query
end WordRAM.GaugeClass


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


local instance : BEq Label := ⟨fun x y=>decide (x=y)⟩
local instance : LawfulBEq Label where
  eq_of_beq h := of_decide_eq_true h
  rfl := by intro a;exact decide_eq_true rfl

def pool (h : Harvest F P) : List Label :=
  ((rack h.board).axes.map Sum.inl) ++ ((reserve h.board).cs.map Sum.inr)

theorem pool_size : (pool h).length = (rack h.board).axes.length+(reserve h.board).cs.length := by
  simp only [pool,List.length_append,List.length_map]

def pack (x : Int) := min 16 (x+8).toNat

theorem pack_inj {i j : Int} (l : i.natAbs≤8) (r : j.natAbs≤8) :
    pack i=pack j ↔ i=j := by unfold pack;omega

noncomputable def chars (sc : Scalars P) (n : Nat) (h : Harvest F P) (i d : Nat) :=
  pack (table sc n (reserve h.board) ((pool h)[i]?.getD (.inl 0)) d)

theorem at_slot {a : Label} (e : a∈pool h) :
    chars sc n h ((pool h).idxOf a) i=pack (table sc n (reserve h.board) a i) := by
  have m := List.idxOf_lt_length_iff.mpr e
  rw [chars,List.getElem?_eq_getElem m,List.getElem_idxOf m]
  rfl

theorem slots (a : h.Contact sc u) (mk : k∈(reserve h.board).cs)
    (on : (reserve h.board).sets k x=true) :
    Sum.inl x∈pool h ∧ Sum.inr k∈pool h :=
  ⟨List.mem_append_left _ (List.mem_map.mpr ⟨_,a.vault.scope _ mk _ on,rfl⟩),
    List.mem_append_right _ (List.mem_map.mpr ⟨_,mk,rfl⟩)⟩

def hit (h : Harvest F P) (r : Nat→Nat) (k x : Nat) :=
  decide (r ((pool h).idxOf (.inl x)) = r ((pool h).idxOf (.inr k)))

theorem hit_exact (a : h.Contact sc u)
    (bank : Bank sc n (reserve h.board)) {rank : Nat→Nat}
    (cs : WordRAM.GaugeClass.Classes (chars sc n h) rank (pool h).length n) :
    Represents sc n (reserve h.board) (hit h rank) := by
  intro k mk x on
  obtain ⟨ml,mr⟩ := slots a mk on
  rw [hit,decide_eq_true_eq,cs _ (List.idxOf_lt_length_iff.mpr ml) _
    (List.idxOf_lt_length_iff.mpr mr)]
  simp only [List.mem_range]
  apply forall_congr'
  intro j
  rw [at_slot ml,at_slot mr]
  apply forall_congr'
  intro _
  exact pack_inj (Nat.le_trans ((Fine.recover (bank.axis k mk x on) (by decide)).1 j)
    (by decide : 4≤8)) ((Fine.recover (bank.cut k mk) (by decide)).1 j)

open WordRAM (atReg Small Mem Env Exec Eval)
open WordRAM.GaugeClass (Ranks diff build classify)

variable {bits : Nat} {mem : Mem bits} {env : Env bits}

def Answers (h : Harvest F P) (y : Mem bits) (ok : Nat→Nat→Bool) :=
  ∀ k∈(reserve h.board).cs,∀ x,(reserve h.board).sets k x=true →
  ∀ e : Env bits, atReg e .outer ((pool h).idxOf (.inl x)) →
    atReg e .inner ((pool h).idxOf (.inr k)) → atReg e .scale (-1) →
    ∃ z, Eval y e diff z 11 ∧ (ok k x=true ↔ z=0)

theorem answer (a : h.Contact sc u) {rank : Nat→Nat}
    (rnk : Ranks mem (pool h).length rank) :
    Answers h mem (hit h rank) := by
  intro k mk x on e i j neg
  obtain ⟨ml,mr⟩ := slots a mk on
  refine ⟨_,WordRAM.GaugeClass.query rnk i j neg
    (List.idxOf_lt_length_iff.mpr ml) (List.idxOf_lt_length_iff.mpr mr),?_⟩
  rw [hit,decide_eq_true_eq]
  omega

/-- One finite program for all the price equalities in an actual contact
sweep. The letter matrix and allocation registers are inputs; neither the
scratch nor the rank bank requires initialization by the caller. -/
theorem compiled (a : h.Contact sc u) (busy : h.Busy u)
    (pos : PositionedAll sc u h.front.desk.shelf h.ledger)
    (mreg : atReg env .labels (pool h).length)
    (nreg : atReg env .width (grand u))
    (room : Small bits 16)
    (data : ∀ i<(pool h).length,∀ d<grand u,
      WordRAM.get mem .digit i d 0=chars sc (grand u) h i d) :
    ∃ y ok,
      Exec mem env build y (8+8*(pool h).length+grand u*(11+31*(pool h).length)) ∧
      Answers h y ok ∧ choose (reserve h.board) h.board.new ok = selector h := by
  have valid : WordRAM.GaugeClass.Input mem (pool h).length (grand u) (chars sc (grand u) h) :=
    ⟨mreg.small,nreg.small,fun _ _ _ _=>room.down (Nat.min_le_left _ _),data⟩
  obtain ⟨y,e,_,rank,rnk,cs,_⟩ := classify valid mreg nreg
  rw [WordRAM.GaugeClass.total] at e
  exact ⟨_,_,e,answer a rnk,same_contact a busy pos (hit_exact a (contact a busy pos) cs)⟩

#print axioms compiled
end PortChart.Exit.Reopen.Gauge.Word
