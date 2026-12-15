import PortSeedControl
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Move the post-peel cursor to the new deck. Save the two old
pointers in local registers first. -/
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

open PortGauge.Reroll (control)
variable {Z T U W : Nat}

structure Lane (K p e : Nat) (x y : Ctrl F P) : Prop where
  keep : ∀k,(k<11 ∨ 49≤k) → (k<K ∨ K+2≤k) → k<p ∨ e≤k → y.index k=x.index k
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

structure Start (x : Ctrl F P) (b d J E M P₀ : Nat) : Prop where
  first : x.index 12=b
  last : x.index 15=d
  scratch : x.index 27=M
  start : x.index 47=J
  stop : x.index 48=E
  initial : x.index 45=P₀
  write : x.index 46=P₀

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem prepRun (sc : Scalars P) (a : Saved t u x b d)
    (dim : x.index 1=physical u.n) (c : Control x (control t u.n) J E M P₀) :
    ∃ y, Runs sc u (prep t) x y (62*physical u.n+32) ∧
      Lane (key t u.n) P₀ P₀ x y ∧ Saved t u y J E ∧ Start y b d J E M P₀ := by
  obtain ⟨z,e,f,h⟩ := leadingRun sc a dim c
  let y := after sc z publish
  have lo := PortGauge.Deck.floor t u.n
  have same (k : Nat) (e : k≠40) (l : k<key t u.n ∨ key t u.n+2≤k) :
      y.index k=z.index k := by
    have below : k≠key t u.n := by omega
    have above : k≠key t u.n+1 := by omega
    simp [y,publish,after,act,setI,put,h.key,show 40≠key t u.n by omega,below,above,e]
  have pass : Lane (key t u.n) P₀ P₀ x y :=
    ⟨fun k g q _=>(same _ (by omega) q).trans (f.same _ g),f.field,f.val,f.res⟩
  have save : Saved t u y J E := by
    constructor
    · simp [y,publish,after,act,setI,put,h.key,h.start,show 40≠key t u.n by omega,
        show key t u.n≠40 by omega]
    · simp [y,publish,after,act,setI,put,h.key,h.stop,show 40≠key t u.n by omega,
        show 48≠key t u.n by omega]
  refine ⟨y,(e.seq (straight sc u z publish)).mono ?_,pass,save,
    (same _ (by decide) (by omega)).trans h.first,(same _ (by decide) (by omega)).trans h.last,
    (same _ (by decide) (by omega)).trans h.scratch,(same _ (by decide) (by omega)).trans h.start,
    (same _ (by decide) (by omega)).trans h.stop,(same _ (by decide) (by omega)).trans h.initial,
    (same _ (by decide) (by omega)).trans h.write⟩
  change leadFee _+3≤_
  unfold leadFee;omega

theorem lanesRun (sc : Scalars P) (a : Saved t u x (P₀+3*xs.length) (P₀+5*xs.length))
    (dim : x.index 1=physical u.n) (c : Control x (control t u.n) J E M P₀)
    (bot : key t u.n+2≤P₀) (room : P₀+2*xs.length≤M) (hi : M+physical u.n≤J)
    (data : words (tape x) (P₀+3*xs.length) xs)
    (bounded : ∀e∈xs,e.1<physical u.n ∧ e.2<physical u.n) :
    ∃ y, Runs sc u (prep t ;;ₚ stream) x y (62*physical u.n+32+streamFee (physical u.n) xs.length) ∧
      Lane (key t u.n) P₀ (P₀+2*xs.length) x y ∧ Saved t u y J E ∧
      State (physical u.n) M P₀ J E y xs := by
  obtain ⟨z,e,f,h,d⟩ := prepRun sc a dim c
  have lo := PortGauge.Deck.floor t u.n
  have old : words (tape z) (P₀+3*xs.length) xs := StencilPivotQueue.copy data
    (fun k l _=>f.keep k (by omega) (by omega) (by omega))
  obtain ⟨y,r,g,w,ar⟩ := streamRun sc u (by omega) (by omega) d.first d.write
    d.scratch (by rw [d.last];omega) old bounded
  have lane : Lane (key t u.n) P₀ (P₀+2*xs.length) x y :=
    ⟨fun k a c l=>(g.keep k (by omega) (by omega) l).trans (f.keep k a c (by omega)),
      g.field.trans f.field,g.val.trans f.val,g.res.trans f.res⟩
  refine ⟨y,e.seq r,lane,⟨(g.keep _ (by omega) (by omega) (by omega)).trans h.cursor,
    (g.keep _ (by omega) (by omega) (by omega)).trans h.stop⟩,by omega,room,hi,
    (g.keep _ (by decide) (by decide) (by omega)).trans d.initial,w,
    (g.keep _ (by decide) (by decide) (by omega)).trans d.scratch,
    (g.keep _ (by decide) (by decide) (by omega)).trans d.start,
    (g.keep _ (by decide) (by decide) (by omega)).trans d.stop,
    (lane.keep _ (by decide) (by omega) (by omega)).trans dim,ar,bounded⟩

#print axioms prepRun
#print axioms lanesRun
end Seed
end PortTwin
