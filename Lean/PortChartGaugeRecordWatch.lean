import PortChartGaugeRecordWrite

/-! Preserve the mask start across preparation, and isolate the one new output word from the live matrix, old cards and volatile inputs. -/
namespace PortGauge
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun)
open PortPivot (Bid)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live Returned)

open StencilGaugeLane (flags)
open StencilClipLane (Bits)
open StencilPivotBuild (probe firstFee)
open PortChart.PriceBank (At ptrs read)
open StencilPivotWindow (ceiling bounds)
open StencilShearScalar (Preserve Saved)
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
namespace Deck
variable {F P : Type} {u : Input F P} {t : Table} {d r : Nat} {x y z : Ctrl F P}
    {i j k n p : Nat} {ys : List Nat} {H : Nat→Bool} {rev : Bool} {s s₂ : Store F}
    {l : Nat} {a : Recipe .rect (2*l) (4*l+1)}

open PortChart.Replay (Untouched hop jumped hopRun)
open Seek (Query Ready Bank Cells)
variable {K A B J M N R E W : Nat} {q : Query P}

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P}

theorem preparePointer (sc : Scalars P) (g : Gap t u M A x) (b : Live t u s x)
    (a : Anchor t u x J E) (c : Card (physical u.n) M A x q ys J) :
    ∃ y, Runs sc u prepare x y (prepFee (physical u.n)) ∧
      Changes t u M x y ∧ y.index (key t u.n)=J+7 ∧ Ready u q y ys ∧ y.index 27=M := by
  have lo := g.low
  have space := g.lo
  obtain ⟨m,p,w,advanced,f⟩ := loadRun sc a (by have := c.low;omega) M
  have now := c.keep ((w.guard g).still g)
  have dim : m.index 1=physical u.n := (w.buffer g b).live.factors.dim
  obtain ⟨y,z,d⟩ := copyRun sc u (now.sourceOf f lo dim)
  refine ⟨y,(p.seq z).mono (by unfold prepFee;omega),w.trans d.patch.changes,
    ?_,now.ready f lo d,?_⟩
  · have low := floor t u.n
    rw [d.patch.keep _ (by omega) (by omega),advanced]
  rw [d.patch.keep _ (.inl (by decide)) (.inl (by omega)),f.mask,now.scratch]

#print axioms preparePointer
end Deck
end PortGauge



namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {i j k l r t b d : Nat}


namespace Exit
open ForestLine.Executable (Book Desk Fork Cutout Clip)
open ParityProgressWitness (height)
open ParityPivotDual (col)
open ParityOptimal (pop_append dummy_price)
variable {a : Desk F P} {mark : Nat → Option Nat} {c : Cutout}

open ParityGuard (Role move)
open ParityShieldPort (depth)
open ForestLine (Touch)
open ForestLine.Executable (Frontline)
variable {w : Books P} {δ : Lex P}

open ForestLine.Executable.Desk (Response)
open ParityGuard (Closed)
open ParityDefect (single defect)
variable {s z y : Frontline F P} {u₁ u₂ : Books P} {response : Response}

namespace Reopen
open ParityConnectGate (Below Laminar)
open ForestLine.Executable (Roster)
variable {g : ForestLine.Executable.Shelf F}

namespace Gauge
open ForestLine.Executable (Shelf)
open ForestLine.CutShear (triangle shifted)
open ParityProjection (perform turn clears)
open ParityTight (sep_symm)
variable {routes : Nat→List Nat} {origin : Lex P} {x y : Nat}

namespace Device
open StencilClipSpec (agrees)
open FiveStore (eval dense Store)
open PortBill (physical)
open FiveBound (width)
variable {A : Nat→Nat→F} {s₀ s₁ : Store F}

open RollKernel (Recipe)
open FiveStoreBudget (credit tick)
open PortClip (Live Returned)
open PortGauge.Seek (Ready)
variable {l n j c₀ : Nat} {x₀ : Ctrl F P}

open PortGauge.Deck (Gap Card Anchor Saved Guard Still key prepare steer prepFee steerFee)
open Heritage (selector)
variable {h : Harvest F P} {todo ks : List Nat} {y₀ z₀ : Ctrl F P}
    {M A₀ J E : Nat} {g₁ g₂ : Tray F}

open PortGauge.Deck (Geometry)
variable {D S : Nat} {t₀ : TensorBlocks.Table}

open PortGauge.Trim.LogCmd (Address Stamp)
open PortGauge.Trim
variable {P₀ I₀ : Nat}

structure Observed (t : TensorBlocks.Table) (u : Input F P) (g : Tray F) (w : Books P)
    (k r : Nat) (s₀ s₁ : Store F) (x y : Ctrl F P) (j M A₀ d : Nat) : Prop where
  buffer : Live t u s₁ y
  guard : Guard t u M A₀ x y
  fixed : y.index (PortGauge.Deck.key t u.n)=x.index (PortGauge.Deck.key t u.n)
  letter : y.index (A₀+d)=r+1
  past : ∀i,i<d→y.index (A₀+i)=x.index (A₀+i)
  event : tick (width u.n) s₀ (packet (eval s₀) w k r)=some (s₁,j)
  matrix : agrees (clear g w k r).M (eval s₁) (clear g w k r).rows (clear g w k r).cols
  budget : j*width u.n+FiveStore.width s₁ ≤ FiveStore.width s₀+1
  narrow : FiveStore.width s₁<width u.n


variable [DecidableEq P] [Std.IsLinearOrder P]

theorem watched (a : Recipe .rect (2*l) (4*l+1)) (hc : required a≤c₀) (deg : Nat)
    (v : Vault sc u g w) (p : Pivot g w k r) (need : k∈todo)
    (choice : Spine.first w todo g k=some r)
    (live : Live a.tab u s₀ x₀) (size : ∀i∈g.axes,i<PortBill.physical u.n)
    (pre : agrees g.M (eval s₀) g.rows g.cols)
    (inp : Ready u (query w k) x₀ (opposite g w k))
    (addr : Address a.tab u M A₀ P₀ x₀) (g₀ : Gap a.tab u M A₀ x₀)
    (save : Saved a.tab u x₀ (P₀+7*d+7) E) (mask : x₀.index 27=M)
    (small : d<PortBill.physical u.n) :
    ∃ y s₁ j, Runs sc u (LogCmd.act a) x₀ y (tariff a u.n c₀ deg j+LogCmd.cost u.n) ∧
      Observed a.tab u g w k r s₀ s₁ x₀ y j M A₀ d := by
  have located := (found v p.key pre need).trans choice
  have le := slotsBound (k:=k) v size
  obtain ⟨m,seek,window,loaded⟩ := PortGauge.Seek.run sc live inp
    (fun _ a=>size _ (oppositeAxis a)) (size _ (v.scope _ p.key _ (exclusive v p.key).2)) located
  rw [arrangement.1,arrangement.2] at loaded
  have state := window.returned live
  obtain ⟨hd,hr,nz⟩ := slots v p
  have dl := size _ (List.mem_append_left _ hd)
  have gate := size _ (List.mem_append_right _ hr)
  have hn : 0<u.n := by unfold PortBill.physical at dl;omega
  have valid : PortGauge.Valid u.n s₀ (first w k r) (second w k r) :=
    ⟨dl,gate,by rw [←pre _ hd _ hr];exact nz⟩

  obtain ⟨step,fix₁⟩:=PortGauge.Deck.returned state g₀
  have p'₀:=p
  have p:=addr.move g₀ step
  have gap:=step.gap g₀
  obtain ⟨z,exec,stamp⟩:=LogCmd.annotateRun sc p gap (save.move g₀ step fix₁)
    state.buffer.live.factors.dim small loaded
  have equal : (if rotate w k then first w k r else second w k r)=r:=by
    unfold rotate first second
    cases row w k <;>rfl
  change Stamp m z (A₀+d) (if rotate w k then first w k r else second w k r) at stamp
  rw [equal] at stamp
  have inputs:=stamp.inputs gap ((window.keep 27 (by unfold PortGauge.Seek.Fixed;omega)).trans mask) loaded
  obtain ⟨y,s₁,j,act,event,out⟩ := PortGauge.run a sc (stamp.live gap p small state.buffer) inputs valid
  have spec := FiveStoreBudget.tick_spec event
  have guard:=stamp.guard gap
  have p':=p.move gap guard
  have g':=guard.gap gap
  obtain ⟨finish,fix₂⟩:=PortGauge.Deck.returned out g'
  have lo:=g₀.lo
  have hi:=g₀.hi
  have bot:=PortGauge.Deck.floor a.tab u.n
  have prev:=(PortGauge.Deck.returned state (addr.extra g₀)).1
  have next:=(PortGauge.Deck.returned out (p'.extra g')).1
  refine ⟨y,s₁,j,(seek.seq (exec.seq act)).mono ?_,
    out.buffer,step.trans (guard.trans finish),?_,?_,?_,event,after v p'₀ pre event,?_,
    spec.2.2 (FiveBound.width_pos hn)⟩
  · have cap:=fullFee a hn le hc deg j
    omega
  · rw [fix₂,stamp.keep _ (by unfold LogCmd.quiet;omega) (by omega),fix₁]
  · rw [next.keep _ (by omega) (by omega) (by omega),stamp.letter]
  · intro i hi'
    rw [next.keep _ (by omega) (by omega) (by omega),
      stamp.keep _ (by unfold LogCmd.quiet;omega) (by omega),
      prev.keep _ (by omega) (by omega) (by omega)]
  simpa only [PortGauge.edit,FiveStoreBudget.credit,FiveStoreBudget.force,Nat.zero_mul,Nat.add_zero] using spec.2.1

#print axioms watched

end Device
end Gauge
end Reopen
end Exit
end PortChart
