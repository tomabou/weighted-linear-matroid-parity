import PortMaskStrips
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The card loop has no dependence on the number, identities or
mask widths of the supplied old cuts. Both empty strips are supported. -/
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


namespace Masks
open PortChart.Exit (Harvest Books)
open ForestLine.Executable (Desk Proposal)
open PortGauge.Reroll (control)
open PortTwin.Seed (scratch)
open PortClipVacant (Pair Zero)
variable {h : Harvest F P} {w : Books P} {v b d r T U B Z H D N₀ W Q : Nat}
  {keys L X Y : List Nat} {g : Nat→Bool}
open PortRoster (Roster Encoded Shows Slot)
variable {r₀ : Roster} {T₀ : Nat}
open PortChart.Replay (hop jumped hopRun)

variable {E₀ : Nat}
variable {freshen : Bool} {p₀ : Nat×Nat}
variable {J' D' J₁ D₁ : Nat} {f : Nat→Gate Nat}

def scan (freshen : Bool) := loop (.le 48 47) (process freshen)
def amount (N d : Nat) := d*(38*N+57)+1

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem scanRun (sc : Scalars P) (u : Input F P)
    (a : House N M T U n w X Y x) (q : Head N M T U n J E E₀ x)
    (lo : T+2*N≤J) (hi : E≤D) (len : E=J+7*keys.length)
    (d : drafts N n w x J D keys) (h : ∀k∈keys,Models w n X Y freshen k (f k)) :
    ∃y,Runs sc u (scan freshen) x y (amount N keys.length) ∧
       Edit N M J E D (D+N*keys.length) x y ∧ Head N M T U n E E E₀ y ∧
       full N M y J D (keys.map f) := by
  induction keys generalizing J D x with
  | nil =>
    simp at len
    subst E
    have stop : test x (.le 48 47) := by rw [test,q.cursor,q.stop];omega
    exact ⟨x,(Runs.stop sc u stop (process freshen)).mono (by simp [amount]),
      by simpa using (Edit.refl (J:=J) (D:=D) (M:=M) (N:=N) x),q,trivial⟩
  | cons k ks ih =>
    rw [List.length_cons] at len
    have bot:=a.lo
    have mid:=a.mid
    have bank:=a.bank
    have go : ¬test x (.le 48 47) := by rw [test,q.cursor,q.stop];omega
    obtain ⟨v,r,c,g,p⟩ := processRun sc u a q lo (by omega) d.1 (h _ List.mem_cons_self)
    have d' : drafts N n w v (J+7) (D+N) ks := drafts.keep d.2
      (fun i b e=>c.keep _ (by omega) (by omega) (by omega) (by omega))
      (fun i b e=>c.keep _ (by omega) (by omega) (by omega) (by omega))
    obtain ⟨y,b,f',next,written⟩:=ih (c.house a lo (by omega)) g (by omega) (by omega)
      (by omega) d' (fun j m=>h j (List.mem_cons_of_mem _ m))
    have p' : Full N M J D (f k) y := p.keep
      (fun i b e=>f'.keep _ (by omega) (by omega) (by omega) (by omega))
      (fun i b e=>f'.keep _ (by omega) (by omega) (by omega) (by omega))
    refine ⟨y,(Runs.again go r b).mono ?_,?_,next,p',written⟩
    · unfold amount;rw [List.length_cons,Nat.succ_mul ks.length];omega
    rw [List.length_cons,Nat.mul_succ N,show D+(N*ks.length+N)=D+N+N*ks.length by omega]
    exact c.join f' (by omega) (by omega) (by omega) (by omega)

#print axioms scanRun
end Masks
end PortTwin
