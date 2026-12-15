import WordFieldContactCardRead
import WordGaugeDeckIssue

namespace WordRAM.FieldCPU.ContactSeed.CardWords
open Lean.Grind WordRAM Native ParityCode Ordinary
open WordRAM.FieldCPU.DonorScan.Deck (Ink Site read)
open WordRAM.FieldCPU.DonorScan.Deck.Issue (cmds Provides perform putIx frame)
open WordBootAuxCPU (atPC)
open WordBootCursor (write write_read write_other)
open ParityPeelPass (Gate)
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000
set_option linter.unusedSectionVars false

def cardFields : List Ink := [(32,tipE),(33,budE),(34,modeE)]
def issueFields (pc : Nat) := cmds cardFields pc

variable {F : Type} [Lean.Grind.Field F] [DecidableEq F] {b f pc N : Nat}
  {H : File b} {σ : State b f} {C : Codec F f} {I : InputROM b f}
  {prog : List Code} {g : Gate Nat}

theorem emitFields (site : DonorScan.Deck.Site prog b pc (issueFields pc))
    (small : Small b 66) (dim : Small b N)
    (rows : g.row<N) (cols : g.col<N)
    (neg : atReg H.env .scale (-1)) (clear : H.env .hit=word b 0)
    (tip : ∃n,Eval H.main H.env tipE (PortTwin.tip g) n ∧ n≤800)
    (bud : ∃n,Eval H.main H.env budE (PortTwin.bud g) n ∧ n≤800)
    (mode : ∃n,Eval H.main H.env modeE (!g.tipRow).toNat n ∧ n≤500) :
    ∃τ cost, Run C I prog (atPC σ H pc) (.step (atPC τ H (pc+18))) cost ∧ cost≤2140+26*N ∧
      read τ 32=PortTwin.tip g ∧ read τ 33=PortTwin.bud g ∧ read τ 34=(!g.tipRow).toNat ∧
      (∀j,Small b j→j≠32→j≠33→j ≠ 34 → read τ j=read σ j) ∧ τ.data=σ.data ∧ τ.out=σ.out := by
  obtain ⟨a,ra,raFee⟩:=tip
  obtain ⟨d,rd,dt⟩:=bud
  obtain ⟨e,re,et⟩:=mode
  let x := PortTwin.tip g
  let y := PortTwin.bud g
  let z := (!g.tipRow).toNat
  have sx : x<N := by unfold x PortTwin.tip;split <;> assumption
  have sy : y<N := by unfold y PortTwin.bud;split <;> assumption
  have sz : z≤1 := by unfold z;cases g.tipRow <;> decide
  let T : List (Nat×Nat):=[(32,x),(33,y),(34,z)]
  let τ:=putIx σ T
  let fee:=9+a+13*x+(9+d+13*y+(9+e+13*z+0))
  have ready : Provides H cardFields T fee :=
    .cons ra (dim.down (by omega)) (.cons rd (dim.down (by omega))
      (.cons re (small.down (by omega)) .nil))
  have run := perform (C:=C) (I:=I) (σ:=σ) (show cardFields≠[] by decide) site ready neg clear
  have index' (j : Nat) (s : Small b j) (n₁ : j≠32) (n₂ : j≠33) (n₃ : j≠34) : read τ j=read σ j := by
    apply frame s
    intro p hp
    simp only [T,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl
    all_goals exact ⟨small.down (by dsimp;omega),by assumption⟩
  have x' : read τ 32=x := by
    change labelAt (write (write (write σ 32 x) 33 y) 34 z) (.reg 32)=x
    rw [write_other _ _ (small.down (show 34≤66 by decide)) (small.down (by decide)) (by decide : (32:Nat)≠34),
      write_other _ _ (small.down (show 33≤66 by decide)) (small.down (by decide)) (by decide : (32:Nat)≠33),
      write_read _ _ (dim.down (by omega))]
  have y' : read τ 33=y := by
    change labelAt (write (write (write σ 32 x) 33 y) 34 z) (.reg 33)=y
    rw [write_other _ _ (small.down (show 34≤66 by decide)) (small.down (by decide)) (by decide : (33:Nat)≠34),
      write_read _ _ (dim.down (by omega))]
  have z' : read τ 34=z := by unfold τ T putIx;exact write_read _ _ (small.down (by omega))
  have ct : fee≤2140+26*N := by unfold fee;omega
  exact ⟨τ,fee,run,ct,x',y',z',index',rfl,rfl⟩

#print axioms emitFields
end WordRAM.FieldCPU.ContactSeed.CardWords
