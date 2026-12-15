import WordGaugeHistory
import WordPriceOrigin
import WordSalaryTariff
import WordBiasBounds
import WordBiasAtom
namespace WordRAM.Native
open Ordinary WordGram ParityCode ParityPrice Lean.Grind WordPairMachine
  WordForest25 ForestLine.Executable WordRelative WordRelative.Signed
open PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordOrbit WordRelative.Source WordRadixTrace WordTags 
open PortController (grand)
set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {T : TensorBlocks.Table} {a : Sheet F P}
  {b f m r w W : Nat} {H : File b} {σ : State b f}
  {C : Codec F f} {I : InputROM b f} {code : List Code}
  {V : Store} {M : Nat → Int} {dec : Coord→Option Nat}
  {h : Enabled T sc u a} {x : a.line.desk.s.Sender}
  {o y : Nat→Int} {i j k : Nat}




namespace Bias.Account
open WordAudit (blockCount blockWidth blockDims)
variable {ls : List (Invoice F P)} {c : Cursor sc u}

/-- Exactly the axis labels needing initial sender prices or subsequent
activation; multiplicity is physical, not distinct price values. -/
def roster (z:Sheet F P) (ls:List (Invoice F P)) :=
  Raw.plus (Raw.head z ls) ++
    (Raw.edges z ls).flatMap (fun p=>Raw.birth p.1 p.2)

theorem size (z:Sheet F P) (ls:List (Invoice F P)) :
    (roster z ls).length=(Raw.history z ls).length := by
  unfold roster Raw.history Raw.keys Raw.newKeys
  simp only [List.length_append,List.length_map]
  apply congrArg (_+·)
  induction ls with
  | nil=>rfl
  | cons t ts ih=>simp only [Raw.edges,List.flatMap_cons,List.length_append,List.length_map,ih]

/-- One row each for an initial cut or newly-created tip, two per sender
activation, one for each positive clock.  Reserving a tick and a creation for
every invoice covers even release plus latch in a single debit. -/
def capacity (c:Cursor sc u) (ls:List (Invoice F P)) :=
  c.x.book.cs.length+2*(roster (contactAt c).x ls).length+2*ls.length

theorem reserved (p:Phase c ls) :
    (roster (contactAt c).x ls).length ≤ 38*grand u ∧
    capacity c ls≤142*grand u ∧
    Low32.Salary.Tariff.slots c ls+capacity c ls ≤ 1332*grand u+2 := by
  have h:=WordSize.tickets c.ok c.metric.choose_spec
  have l:=p.bound.1
  have s:=(Raw.phase p).1
  have a:=(Low32.Salary.Tariff.phase p).1
  unfold capacity;rw [size];omega

theorem tipCost (n m:Nat) (pos:1≤n) (bound:m≤2000*n+10) :
    birthFee (blockCount n) (blockWidth n) m ≤ 2000000*(n*blockWidth n) := by
  let r:=blockCount n
  let w:=blockWidth n
  have ⟨lo,le,_,sq⟩:=blockDims pos
  have sw : w ≤ 4*n := le_trans (Nat.le_mul_of_pos_left _ lo) sq
  have nw : n≤n*w:=Nat.le_mul_of_pos_right _ lo
  have d : layerCost w m 2+3≤1800000*n := by
    unfold layerCost digitFee offFee entryFee diagFee quadCost;omega
  have pp : r*(layerCost w m 2+3) ≤ 1800000*(n*w) :=
    Nat.le_trans (Nat.mul_le_mul le d) (by apply Nat.le_of_eq;ring)
  change birthFee r w m ≤ 2000000*(n*w)
  unfold birthFee Dynamic.fee insertCost Linear.primFee;omega

/-- Envelopes for one real issue, origin update, or newborn tip update. -/
theorem one (n m:Nat) (pos:1≤n) (bound:m≤2000*n+10) :
    Bias.fee (blockCount n) (blockWidth n) m ≤ 2*(2000000*(n*blockWidth n)) ∧
    Origin.fee (blockCount n) (blockWidth n) m ≤ 2000000*(n*blockWidth n) ∧
    birthFee (blockCount n) (blockWidth n) m ≤ 2000000*(n*blockWidth n) := by
  have h:=Origin.tariff _ _ pos bound
  exact ⟨by omega,h.1,tipCost _ _ pos bound⟩

theorem all (p:Phase c ls) :
    capacity c ls*(2000000*(grand u*blockWidth (grand u))) ≤
      284000000*(grand u*(grand u*blockWidth (grand u))) :=
  Nat.le_trans (Nat.mul_le_mul_right _ (reserved p).2.1) (by apply Nat.le_of_eq;ring)

#print axioms reserved
#print axioms one
#print axioms all
end Bias.Account
end WordRAM.Native
