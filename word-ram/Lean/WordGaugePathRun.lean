import WordGaugeIter
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7600
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat→Nat} {g : Birth F P}

namespace Trail
open WordOrbit.Parent Double BoardCalendar BoardWalk
open Relay (key parent Table putKey)
variable {q₀ : Tiles} {t₀ v e z : Nat} {G : ParityBR.Graph Nat} {pool : Nat→Roster} {xs : Legs}


def setup := Cmd.both (putAt 11 .zero (.reg .ti)) (putAt 11 (.reg .labels) (.reg .tj))
def path := Cmd.both setup (.loop .inner (.reg .terms) step)

structure Args (ρ : Env b) (N i r p : Nat) : Prop extends Const ρ where
  start : atReg ρ .ti i
  sender : atReg ρ .tj r
  stop : atReg ρ .width p
  len : atReg ρ .terms N

theorem execute (a : Args ρ N i r p)
    (ch : Chain q₀ i p xs) (m : Map h q₀ f xs p)
    (tbl : Relay.Table h) (le : xs.length≤N) :
    ∃z,Exec h ρ path z (582*N+90) ∧ Delta h z ∧ Relay.Table z ∧
      Same b (parent z) (update (parent h) (script f r xs)) := by
  have ss : Small b 11:=a.space.down (by decide)
  have sb : Small b 8:=a.space.down (by decide)
  let y:=put (put h .gram 8 11 0 i) .gram 8 11 1 r
  have fr : Frame h y 8 11:=(Frame.id.put _ _).put _ _
  have s:Slot y i r:=by
    refine ⟨?_,written sb ss (sb.down (by decide)) a.sender.fit⟩
    unfold y
    rw [read_put _ _ _ sb ss small_zero _ _ _ a.sender.fit,ite_eq_right (by simp)]
    exact written sb ss small_zero a.start.fit
  have tm:=fr.gr _ sb 4 (sb.down (by decide)) (.inr (by decide))
  have t:Relay.Table y:=fun k sk=>by rw [tm];exact tbl k sk
  have eq : Same b (parent y) (parent h):=by
    intro j sj;unfold parent Relay.key;rw [tm]
  have run : Exec h ρ setup y (43+43):=
    .both (.store (a.literal _ (by decide)) (a.literal _ (by decide)) zero_read (var_read a.start))
      (.store (a.literal _ (by decide)) (a.literal _ (by decide)) (var_read a.one) (var_read a.sender))
  obtain ⟨z,op,delta,l,w⟩:=iterate a.toConst a.stop ch (m.shift fr ss (.inr rfl)) s t _ eq
    (k:=0) Steps.start le (a.len.small.down (by omega))
  rw [Nat.zero_add] at op
  rw [show 582*N+90=43+43+(1+(1+N*582)+2) by omega]
  exact ⟨_,.both run (.loop (var_read a.len) op),(Delta.ofFrame fr (.inr rfl)).trans delta,l,w⟩

#print axioms execute
end Trail
end WordRAM.Native.Low32.Chrono
