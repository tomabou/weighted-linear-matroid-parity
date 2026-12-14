import PortSeedArcs
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Every arc pointer is compiled just once from the raw old support
peel. No oracle of matching indices is used. -/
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

namespace Seed
open StencilPivotQueue (Pairs words)
variable {xs : Pairs} {P₀ b d r : Nat}


variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem streamRun (sc : Scalars P) (u : Input F P) (lo : 49≤b)
    (away : b+2*xs.length≤d) (first : x.index 12=d) (dst : x.index 46=b)
    (mask : x.index 27=M) (stop : x.index 15=d+2*xs.length)
    (data : words (tape x) d xs) (bounded : ∀e∈xs,e.1<N ∧ e.2<N) :
    ∃ y, Runs sc u stream x y (streamFee N xs.length) ∧ Line b (b+2*xs.length) x y ∧
      y.index 46=b+2*xs.length ∧ arcs y M b xs := by
  induction xs generalizing x b d with
  | nil =>
    have done : test x (.le 15 12) := by rw [test,stop,first];simp
    exact ⟨x,(Runs.stop sc u done (address ;;ₚ address)).mono (by simp [streamFee]),
      by simpa using Line.refl (b:=b) x,by simpa using dst,trivial⟩
  | cons q xs ih =>
    obtain ⟨i,j⟩ := q
    rw [List.length_cons] at away stop
    have go : ¬test x (.le 15 12) := by rw [test,first,stop];omega
    obtain ⟨i',j'⟩ : i<N ∧ j<N := bounded (i,j) List.mem_cons_self
    obtain ⟨z,f,u₁,a,zr,zm⟩ := addressRun sc u lo first dst mask
      (show x.index d=i from data.1)
    obtain ⟨w,g,u₂,c,wr,wm⟩ := addressRun sc u (by omega) zr zm
      ((u₁.keep _ (by decide) (by decide) (by omega)).trans mask)
      ((u₁.keep (d+1) (by omega) (by omega) (by omega)).trans
        (show x.index (d+1)=j from data.2.1))
    have step : Line b (b+2) x w := u₁.trans u₂ (by omega) (by omega)
    have more : words (tape w) (d+2) xs := StencilPivotQueue.copy data.2.2
      (fun k l _=>step.keep k (by omega) (by omega) (by omega))
    obtain ⟨y,o,t,last,arcs⟩ := ih (b:=b+2) (d:=d+2) (by omega) (by omega) wr wm
      ((step.keep _ (by decide) (by decide) (by omega)).trans mask)
      (by rw [step.keep _ (by decide) (by decide) (by omega),stop];omega) more
      (fun e h=>bounded _ (List.mem_cons_of_mem _ h))
    have eq : b+2*(List.length ((i,j)::xs))=b+2+2*xs.length := by rw [List.length_cons];omega
    refine ⟨y,(Runs.again go (f.seq g) o).mono ?_,by rw [eq];exact step.trans t (by omega) (by omega),
      by rw [eq];exact last,?_,?_,arcs⟩
    · unfold streamFee
      rw [List.length_cons,Nat.succ_mul xs.length]
      omega
    · exact (t.keep b (by omega) (by omega) (by omega)).trans
        ((u₂.keep b (by omega) (by omega) (by omega)).trans a)
    · exact (t.keep _ (by omega) (by omega) (by omega)).trans c

#print axioms streamRun
end Seed
end PortTwin
