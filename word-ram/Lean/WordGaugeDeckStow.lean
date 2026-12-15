import WordGaugeDeckWire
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
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat→Nat} {g : Birth F P}

namespace Tint
open Ordinary WordRelative.Source WordOrbit.Stamp.Color
variable {f₀ : Nat} {codec : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code} {T : TensorBlocks.Table}
    {G : Book P} {s : Frontline F P}
    {e e₁ e₂ : Expr} {x₁ x₂ z₁ z₂ : Int}


namespace Alumni
open Salary.Roster
open WordOrbit.Packed (previous back)
open PortBill (physical)
open Flat (atAxis baseBook fromAxis fromCut)
open Ingest (Same)
variable {c:Cursor sc u} {U:Harvest F P} {B H:File b} {L₀:Nat→Nat→Int} {K R₀ w₀:Nat}
variable {xs:List Nat}

open WordRAM.Native.Low32.Chrono.Tint.Archive (count size)
local notation "totalC" => WordRAM.Native.Low32.Chrono.Tint.Archive.count
local notation "totalT" => WordRAM.Native.Low32.Chrono.Tint.Archive.size
open Ingest (addr sw)

open Reopen Reopen.Gauge Reopen.Gauge.Heritage
open WordRAM.FieldCPU.DonorScan.Deck (read Site Pad Stable)
open WordBootGate (save)
open WordBootAuxCPU (atPC)
open WordRAM.Native.Low32.Chrono.Tint.Archive (Stationary apexE)

open WordRAM.FieldCPU.DonorScan.Deck.Issue (cmds len putIx Provides perform frame)
open WordRAM.FieldCPU.DonorScan.Deck (Ink compute)
open WordBootCursor (write write_read write_other)
variable {d₀ M:Nat} {τ:Ordinary.State b f₀}

open Reopen.Gauge.Device
open WordRAM.FieldCPU.DonorScan (RawReady Labels)
variable {g₁:Tray F} {ks:List Nat} {X:Ctrl F P}

open WordRAM.FieldCPU (state)
open ParityRectRun (jump)
open WordRAM.FieldCPU.DonorScan (archiveFront stateIndex activeQuery liveOpposite)
open WordRAM.Native.Low32.Chrono.Tint.Archive (Chain more reached)
open StencilPort (header)
open StencilStartup (directory)
open PortClip (Live Returned)
open PortChart (tape)
open RollKernel (Recipe)
variable {S:FiveStore.Store F} {Y:Ctrl F P} {l halt:Nat}

open WordRAM.Native.Low32.Chrono.Tint.Archive (InputMap startAt Unchanged)
open WordBootWeightInit (litAt)
open WordBootGate (ownEnv captureAt)
open WordRAM.FieldCPU.Gift (Charged)

open WordRAM.FieldCPU.DonorScan.Deck (Filled)

theorem four (legal:u.Legal) (re:Reach T sc u (after c)):4*totalT c≤physical u.n:=by
  obtain ⟨D,n,p⟩:=re
  have r:=p.valid.1
  obtain ⟨_,tr⟩:=p.valid.2.1
  have s:=(WordAudit.sizes legal).2.1
  have z:(Flat.axes (after c)).length≤6*grand u:=(r.state.bounded tr).2
  rw [dimensions] at z;omega

theorem stow (a:Boot file.env c (room T u) (block T u))
    (pre:WordRAM.FieldCPU.Start prog u (jump X n) t) (fit:Small b t)
    (ch:Changes (lower b codec X) τ (room T u) (physical u.n))
    (v:Live T u S X) (cells:Filled τ (block T u) (room T u) 0 (totalT c) (logical c) (dense c))
    (bound:block T u+physical u.n≤X.index (header T+1)):
    Live T u S (reload X τ) ∧ Stowed T (reload X τ) c (room T u) (block T u):=by
  have h:36<header T:=by unfold header RollRowRoute.fence RollRowRoute.bank;omega
  have l:header T+1<room T u:=by unfold room directory;omega
  have low:directory T u.n+physical u.n*9≤room T u:=by unfold room;omega
  have lim:room T u+physical u.n≤block T u:=by unfold room block;omega
  have eq(i:Nat)(hi:i<24∨36<i)(off:i<room T u∨room T u+physical u.n≤i):
      (reload X τ).index i=X.index i:=by
    by_cases sm:Small b i
    · rw [reload_eq _ _ sm,ch.1 _ sm hi off]
      exact stateIndex codec sm (fit.down (pre.moves.2 i))
    exact ite_eq_right sm
  constructor
  · apply WordRAM.FieldCPU.Arena.preserve (Y:=tape (reload X τ)) v _ rfl
    intro i pin
    change i<7 ∨ i=9 ∨ (header T≤i ∧ i<directory T u.n+physical u.n*9) ∨ X.index (header T+1)≤i at pin
    exact eq i (by omega) (by omega)
  refine ⟨low,a.bounds,by rw [eq _ (by omega) (by omega)];exact bound,?_⟩
  intro j mj
  have fr (i:Nat)(m:i<4):Small b (room T u+4*j+i):=
    a.last.small.down (by unfold finish;omega)
  have t:=cells j mj
  rw [Nat.zero_add] at t
  exact ⟨(reload_eq _ _ (fr 0 (by decide))).trans (t 0 (by change 0<4;decide)),
    (reload_eq _ _ (fr 1 (by decide))).trans (t 1 (by change 1<4;decide)),
    (reload_eq _ _ (fr 2 (by decide))).trans (t 2 (by change 2<4;decide)),
    (reload_eq _ _ (fr 3 (by decide))).trans (t 3 (by change 3<4;decide))⟩

#print axioms stow
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
