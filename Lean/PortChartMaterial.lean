import PortChartSwitch

/-! The first post-augmentation chart is now physically resident in a fresh N×N row-major block. All input-dependent addresses are discovered by the machine. H and R are program constants, not advice dependent on the input. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P} {i j k l r c a b : Nat}


variable {D : Job F P}
variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

def materialize (R H : Nat) :=
  prep R H ;;ₚ makeStage ;;ₚ dispatch 47 49 ;;ₚ dispatch 48 50

theorem physical (D : Job F P) :
    ∃ y, Runs D.sc D.u (materialize D.reserve D.header) D.x y (2390*(D.u.m*D.N*D.N)) ∧
      Charted D (phase2 D.u D.d).M y := by
  obtain ⟨x,h,s⟩ := prepRun D
  obtain ⟨y,r,p⟩ := stageRun s
  have nd : (ends (ordinary D.u ++ units D.u)).Nodup := by
    rw [fullLabels _ D.even];exact List.nodup_range
  have v := stage_valid D.win D.stamped D.even (Std.le_refl _)
  have w := phase1_valid D.win D.stamped D.even
  have j := D.offer.line
  have order := PortPivot.order D.u D.d.line
  have l : PortPivot.lead D.u D.d.line<D.N := D.colBound (by omega)
  have t : PortPivot.trail D.u D.d.line<D.N := D.colBound (by omega)
  obtain ⟨z,hz,q⟩ := actualPivot v nd p (D.rootBound D.offer.row) l p.price.regs.first
    p.price.lead (by decide) (first_nz D.even D.offer)
  obtain ⟨u,hu,f⟩ := actualPivot w nd q (D.rootBound D.offer.col) t q.price.regs.second
    q.price.trail (by decide) (second_nz D.even D.offer)
  refine ⟨u,(h.seq (r.seq (hz.seq hu))).mono ?_,f⟩
  have b : D.N≤D.u.m*D.N := by simpa using Nat.mul_le_mul_right D.N D.legal.1
  have := Nat.mul_le_mul_right D.N b
  omega

end PortChart
