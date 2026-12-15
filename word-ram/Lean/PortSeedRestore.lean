import PortSeedWalk
import PortSeedStream
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Restore raw pairs in place for the next pivot controller. -/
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


structure Strip (b e : Nat) (x y : Ctrl F P) : Prop where
  keep : ∀k,(k<11 ∨ 17<k) → k<b ∨ e≤k → y.index k=x.index k
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem Strip.trans (f : Strip b d x y) (g : Strip d r y z) (l : b≤d) (h : d≤r) :
    Strip b r x z := ⟨fun k a w=>(g.keep k a (by omega)).trans (f.keep k a (by omega)),
      g.field.trans f.field,g.val.trans f.val,g.res.trans f.res⟩

theorem Strip.refl (x : Ctrl F P) : Strip b b x x := ⟨fun _ _ _=>rfl,rfl,rfl,rfl⟩

def raw := (block [.get 17 12] ;;ₚ difference 13 17) ;;ₚ block [.save 12 14,.inc 12]
def unwind := loop (.le 46 12) (raw ;;ₚ raw)
def restore := block [.mov 12 45] ;;ₚ unwind

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem rawRun (sc : Scalars P) (u : Input F P) (lo : 49≤b)
    (first : x.index 12=b) (mask : x.index 27=M) (src : x.index b=M+i) :
    ∃ y, Runs sc u raw x y (4*i+6) ∧ Strip b (b+1) x y ∧
      y.index b=i ∧ y.index 12=b+1 := by
  let a := after sc x [.get 17 12]
  have a17 : a.index 17=M+i := by simp [a,after,act,setI,put,first,src]
  have a27 : a.index 27=M := mask
  obtain ⟨z,e,f,v⟩ := differenceRun sc u (d:=13) (by decide) a27 a17
  have z12 : z.index 12=b := (f.same _ (by decide)).trans first
  let y := after sc z [.save 12 14,.inc 12]
  refine ⟨y,(((straight sc u x [.get 17 12]).seq e).seq
    (straight sc u z [.save 12 14,.inc 12])).mono ?_,⟨?_,f.field,f.val,f.res⟩,?_,?_⟩
  · change 1+(4*i+3)+2≤_;omega
  · intro k r w
    simp only [y,after,act,z12]
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega),f.same _ (by omega)]
    exact set_ne _ _ (by omega)
  · simp [y,after,act,setI,put,z12,v,show b≠12 by omega]
  · simp [y,after,act,setI,put,z12,show 12≠b by omega]

theorem unwindRun (sc : Scalars P) (u : Input F P) (lo : 49≤b)
    (first : x.index 12=b) (mask : x.index 27=M) (stop : x.index 46=b+2*xs.length)
    (data : arcs x M b xs) (bounded : ∀e∈xs,e.1<N ∧ e.2<N) :
    ∃ y, Runs sc u unwind x y (streamFee N xs.length) ∧ Strip b (b+2*xs.length) x y ∧
      words (tape y) b xs := by
  induction xs generalizing x b with
  | nil =>
    have done : test x (.le 46 12) := by rw [test,stop,first];simp
    exact ⟨x,(Runs.stop sc u done (raw ;;ₚ raw)).mono (by simp [streamFee]),
      by simpa using Strip.refl (b:=b) x,trivial⟩
  | cons q xs ih =>
    obtain ⟨i,j⟩ := q
    rw [List.length_cons] at stop
    have go : ¬test x (.le 46 12) := by rw [test,first,stop];omega
    obtain ⟨i',j'⟩ : i<N ∧ j<N := bounded (i,j) List.mem_cons_self
    obtain ⟨z,f,u₁,a,zr⟩ := rawRun sc u lo first mask data.1
    obtain ⟨w,g,u₂,c,wr⟩ := rawRun sc u (by omega) zr
      ((u₁.keep _ (by decide) (by omega)).trans mask)
      ((u₁.keep (b+1) (by omega) (by omega)).trans data.2.1)
    have step : Strip b (b+2) x w := u₁.trans u₂ (by omega) (by omega)
    have more : arcs w M (b+2) xs := data.2.2.keep
      (fun k l _=>step.keep k (by omega) (by omega))
    obtain ⟨y,o,t,tail⟩ := ih (b:=b+2) (by omega) wr
      ((step.keep _ (by decide) (by omega)).trans mask)
      (by rw [step.keep _ (by decide) (by omega),stop];omega) more
      (fun e h=>bounded _ (List.mem_cons_of_mem _ h))
    have eq : b+2*(List.length ((i,j)::xs))=b+2+2*xs.length := by rw [List.length_cons];omega
    refine ⟨y,(Runs.again go (f.seq g) o).mono ?_,by rw [eq];exact step.trans t (by omega) (by omega),
      ?_,?_,tail⟩
    · unfold streamFee
      rw [List.length_cons,Nat.succ_mul xs.length]
      omega
    · exact (t.keep b (by omega) (by omega)).trans ((u₂.keep b (by omega) (by omega)).trans a)
    · exact (t.keep (b+1) (by omega) (by omega)).trans c

theorem restoreRun (sc : Scalars P) (u : Input F P) (h : State N M P₀ J E x xs) :
    ∃ y, Runs sc u restore x y (1+streamFee N xs.length) ∧ Strip P₀ (P₀+2*xs.length) x y ∧
      words (tape y) P₀ xs := by
  let a := setI x 12 (x.index 45)
  have lo := h.floor
  have init : Runs sc u (block [.mov 12 45]) x a 1 := straight sc u x _
  have grip : Strip P₀ P₀ x a := ⟨fun _ e _=>set_ne _ _ (by omega),rfl,rfl,rfl⟩
  obtain ⟨y,e,f,d⟩ := unwindRun sc u (x:=a) lo h.first h.scratch h.last
    (h.data.keep (fun k l _=>grip.keep k (by omega) (by omega))) h.bounded
  exact ⟨y,init.seq e,grip.trans f (by omega) (by omega),d⟩

#print axioms rawRun
#print axioms restoreRun
end Seed
end PortTwin
