import PortPackSeek
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PortGauge.Trim.Pack
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags
open PortBill (physical)
open PortController (span grand)
open PortPivot (Bid)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live)
open StencilPort (header)
open PortChart.Replay (Untouched hop jumped hopRun)
open PortChart.Exit (Harvest Books reserve rack)
open PortChart.Exit.Reopen (tip bud)
open PortChart.Exit.Compact (Alias axis cut chart accounts capacity Indexed Ribbon address)
open PortChart.Exit.Reopen.Gauge.Heritage (post)
open Reroll (control Same)
open Form (Raw)
set_option maxHeartbeats 1900000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {q : Bid}
    {x y z : Ctrl F P} {s : Store F} {a : Alias} {h : Harvest F P}
    {i j k d l n m o : Nat} {N T U M V B X Y W Z D E J R K S : Nat}
    {g : ForestLine.Executable.Shelf F} {w : Books P} {p : Region}
    {L G H A rs cs ks : List Nat} {routes : Nat→List Nat} {side : Bool}


def save (p r : Nat) := block [.save p r]
def scatter := save 17 13 ;;ₚ save 18 12 ;;ₚ save 19 12 ;;ₚ save 27 13 ;;ₚ block [.inc 27]
def stroke := seek ;;ₚ scatter
def sweep := loop (.le 28 27) stroke

structure Mark (y : Ctrl F P) (U T N i j : Nat) : Prop where
  direct : y.index (T+i)=j
  back : y.index (T+N+j)=i
  mapped : y.index (U+j)=i

def avoid (U T N i j k : Nat) := k≠T+i ∧ k≠T+N+j ∧ k≠U+j

structure Wrote (x y : Ctrl F P) (U T N X i j : Nat) : Prop extends Quiet x y where
  same : ∀k,keep k→k≠X→avoid U T N i j k→y.index k=x.index k
  mark : Mark y U T N i j
  raw : y.index X=j

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem saveRun (sc : Scalars P) (u : Input F P) (dst : x.index d=K) (src : x.index l=i) :
    Runs sc u (save d l) x (setI x K i) 1 := by
  have h:=straight sc u x [.save d l]
  simp only [after,act,dst,src] at h
  exact h

theorem scatterRun (sc : Scalars P) (u : Input F P) (h : Pending x N n T U X Y d)
    (loc : Located x z U T N X i j m) (p : Place N U T X) (hi : i<N) (hj : j<N) :
    ∃y,Runs sc u scatter z y 5 ∧ Wrote x y U T N X i j ∧ Pending y N n T U (X+1) Y m := by
  have bot:=p.low
  have gap:=p.band
  have room:=p.apart
  let z₁:=setI z (T+i) j
  let z₂:=setI z₁ (T+N+j) i
  let z₃:=setI z₂ (U+j) i
  let z₄:=setI z₃ X j
  let y:=setI z₄ 27 (X+1)
  have a₁ (k : Nat) (e : k<49) : z₁.index k=z.index k := set_ne _ _ (by omega)
  have a₂ (k : Nat) (e : k<49) : z₂.index k=z.index k :=
    (show z₂.index k=z₁.index k from set_ne _ _ (by omega)).trans (a₁ _ e)
  have a₃ (k : Nat) (e : k<49) : z₃.index k=z.index k :=
    (show z₃.index k=z₂.index k from set_ne _ _ (by omega)).trans (a₂ _ e)
  have a₄ (k : Nat) (e : k<49) : z₄.index k=z.index k :=
    (show z₄.index k=z₃.index k from set_ne _ _ (by omega)).trans (a₃ _ e)
  have low (k : Nat) (e : k<49) (f : k≠27) : y.index k=z.index k :=
    (show y.index k=z₄.index k from set_ne _ _ f).trans (a₄ _ e)
  have g₁ : Runs sc u (save 17 13) z z₁ 1 := saveRun sc u loc.direct loc.now
  have g₂ : Runs sc u (save 18 12) z₁ z₂ 1 := saveRun sc u
    ((a₁ _ (by decide)).trans loc.back) ((a₁ _ (by decide)).trans loc.old)
  have g₃ : Runs sc u (save 19 12) z₂ z₃ 1 := saveRun sc u
    ((a₂ _ (by decide)).trans loc.mapped) ((a₂ _ (by decide)).trans loc.old)
  have g₄ : Runs sc u (save 27 13) z₃ z₄ 1 := saveRun sc u
    ((a₃ _ (by decide)).trans loc.cur) ((a₃ _ (by decide)).trans loc.now)
  have g₅ : Runs sc u (block [.inc 27]) z₄ y 1 := by
    have q:=straight sc u z₄ [.inc 27]
    simp only [after,act,a₄ 27 (by decide),loc.cur] at q
    exact q
  refine ⟨y,g₁.seq (g₂.seq (g₃.seq (g₄.seq g₅))),⟨⟨loc.field,loc.value,loc.result⟩,?_,⟨?_,?_,?_⟩,?_⟩,
    ⟨?_,?_,?_,?_,set_eq _ _ _,?_,?_⟩⟩
  · intro k fixed ne off
    unfold y z₄ z₃ z₂ z₁
    rw [set_ne _ _ fixed.2.2.2.2.2.2.1,set_ne _ _ ne,set_ne _ _ off.2.2,
      set_ne _ _ off.2.1,set_ne _ _ off.1,loc.same _ fixed]
  · unfold y z₄ z₃ z₂ z₁
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega),set_ne _ _ (by omega),
      set_ne _ _ (by omega),set_eq]
  · unfold y z₄ z₃ z₂
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega),set_ne _ _ (by omega),set_eq]
  · unfold y z₄ z₃;rw [set_ne _ _ (by omega),set_ne _ _ (by omega),set_eq]
  · unfold y z₄;rw [set_ne _ _ (by omega),set_eq]
  · rw [low _ (by decide) (by decide),loc.same _ (by unfold keep;decide),h.threshold]
  · rw [low _ (by decide) (by decide),loc.same _ (by unfold keep;decide),h.direct]
  · rw [low _ (by decide) (by decide),loc.same _ (by unfold keep;decide),h.inverse]
  · rw [low _ (by decide) (by decide),loc.same _ (by unfold keep;decide),h.target]
  · rw [low _ (by decide) (by decide),loc.same _ (by unfold keep;decide),h.last]
  rw [low _ (by decide) (by decide),loc.fresh]

#print axioms scatterRun
end PortGauge.Trim.Pack
