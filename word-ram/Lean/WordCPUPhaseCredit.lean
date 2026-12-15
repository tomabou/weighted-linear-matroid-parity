import WordCPUPhaseProgram
import WordGlobalWidth

/-! Constant per-phase debit, separate polynomial address high-water mark.
Credit and high-water counters below are proof data, not RAM instructions. -/
namespace WordRAM.Native.PhaseProgram
open Lean.Grind Ordinary ParityCode PortChart.Exit PortChart.Exit.RoundState.Rotor
open WordOrbit WordRelative WordRelative.Source
set_option linter.unusedSectionVars false

def age (rank debt : Nat) := (rank-2-debt)/2
def water (rank debt initial jump : Nat) := initial+age rank debt*jump

theorem water_seed {rank debt initial jump : Nat} (d : debt+2=rank) :
    water rank debt initial jump=initial := by
  have z : rank-2-debt=0 := by omega
  simp [water,age,z]

theorem water_step {rank debt next initial jump : Nat} (d : debt=next+2)
    (bound : debt+2≤rank) :
    water rank next initial jump=water rank debt initial jump+jump := by
  have z : age rank next=age rank debt+1 := by unfold age;omega
  simp only [water,z,Nat.add_mul,Nat.one_mul,Nat.add_assoc]

theorem water_polynomial {rank debt initial jump n A B k : Nat}
    (r : rank≤n) (lo : initial≤A*(n+2)^(k+1)) (step : jump≤B*(n+2)^k) :
    water rank debt initial jump ≤ (A+B)*(n+2)^(k+1) := by
  have old : age rank debt≤n+2 := by unfold age;omega
  have band := Nat.mul_le_mul old step
  rw [show (n+2)*(B*(n+2)^k)=B*(n+2)^(k+1) by rw [Nat.pow_succ];ac_rfl] at band
  rw [Nat.add_mul]
  unfold water
  omega

theorem water_word {rank debt initial jump n A B k cold d : Nat}
    (r : rank≤n) (lo : initial≤A*(n+2)^(k+1)) (step : jump≤B*(n+2)^k)
    (small : Small cold (A+B)) (p : k+1≤12) :
    Small (WordGlobalWidth.bits cold d n) (water rank debt initial jump) :=
  (WordGlobalWidth.address small p).down (water_polynomial r lo step)

theorem water_word_wide {rank debt initial jump n A B k cold d extra : Nat}
    (r : rank≤n) (lo : initial≤A*(n+2)^(k+1)) (step : jump≤B*(n+2)^k)
    (small : Small extra (A+B)) (p : k+1≤12) :
    Small (WordGlobalWidth.bits cold d n+extra) (water rank debt initial jump) := by
  apply WordGlobalWidth.small_up (water_word (cold:=extra) (d:=d) r lo step small p)
  unfold WordGlobalWidth.bits
  omega

variable {F P : Type} {b f : Nat} [Lean.Grind.Field F] [DecidableEq F]
  [IntModule P] [LE P] [DecidableLE P] [DecidableEq P] [Std.IsLinearOrder P]
  [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {T : TensorBlocks.Table} {C : Codec F f} {I : InputROM b f} {prog : List Code}
  {sc : Scalars P} {u : Input F P}

/-- A constructive interface: the same actual bytecode image must provide all
three transition proofs. No oracle, selector, or runtime budget operation. -/
def fromStages
    (enter : Sheet F P→Machine b f→Prop)
    (contact : Cursor sc u→Machine b f→Prop)
    (credit : Sheet F P→Nat) (search finish deposit : Nat)
    (explore : ∀ {c : Cursor sc u} {ls : List (Invoice F P)}, Enabled T sc u c.x →
      Phase c ls → ∀ s,enter c.x s →
      ∃t p,Run C I prog s (.step t) p ∧ Enabled T sc u (contactAt c).x ∧ contact c t ∧
        p≤credit c.x+search)
    (reenter : ∀ {c : Cursor sc u},Enabled T sc u (contactAt c).x → 0<(after c).debt u →
      ∀t,contact c t → ∃v q,Run C I prog t (.step v) q ∧ enter (after c) v ∧
        q≤finish ∧ credit (after c)≤deposit)
    (terminal : ∀ {c : Cursor sc u},Enabled T sc u (contactAt c).x → (after c).debt u=0 →
      ∀t,contact c t → ∃o q,Run C I prog t (.finish o) q ∧
        reveal o=(contactAt c).x.harvest.result sc u ∧ q≤finish) :
    PhaseProgram T C I prog sc u (search+finish+deposit) where
  phaseIn:=enter
  atContact:=contact
  bank:=fun x _=>credit x
  finishBank:=fun _ _=>finish+deposit
  explore en ph s st := by
    obtain ⟨t,p,r,e,q,m⟩:=explore en ph s st
    exact ⟨t,p,r,e,q,by omega⟩
  renew en pos t atT := by
    obtain ⟨v,q,r,b,p,h⟩:=reenter en pos t atT
    exact ⟨v,q,r,b,by omega⟩
  halt en done t atT := by
    obtain ⟨o,q,r,h,j⟩:=terminal en done t atT
    exact ⟨o,q,r,h,by omega⟩

#print axioms fromStages
#print axioms water_step
end WordRAM.Native.PhaseProgram
