import WordGaugeDeckSweep
import WordGaugeDeckSeedFrame
import WordGaugeDeckContact
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 480000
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

open Reopen.Gauge.Device (required)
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

open WordRAM.FieldCPU.DonorScan (afterNormalize normalizeLen normalizeTape sweepFrame visited
  withNormalize normalizeSuffix driveBounds_ofLength LoopFrame Slab raiseStart)
open Flat.Main (degree billOf total offset)
open StencilClipSpec (agrees)
open FiveBound (width)
open Reentry (Chart)
variable {W R:Nat} {L:Nat→Nat→Int} {weights:Ix b→Word b}

theorem contactFrame (a:Recipe .rect (2*l) (4*l+1)) (codec:Codec F f₀) (weights:Ix b→Word b)
    (front back:List Code) (n coefficient exponent R:Nat)
    (legal:u.Legal) (re:Reach a.tab sc u (contactAt c).x) (next:Reach a.tab sc u (after c))
    (w:W≤(u.n+2)^d) (z:Charged c H file L R₀ w₀ (WordRenewRoom.cap u W))
    (m:Hints H.main (src c)) (r:Record.Data H.main (physical u.n) (contactAt c).x)
    (g:X.index 16=grand u) (phys:X.index (header a.tab)=physical u.n)
    (live:Live a.tab u S X) (bound:block a.tab u+physical u.n≤X.index (header a.tab+1))
    (pre:WordRAM.FieldCPU.Start (image a (contactHead a.tab front d) back halt) u (jump X front.length) n)
    (model:agrees (rack (src c).board).M (FiveStore.eval S)
      (rack (src c).board).rows (rack (src c).board).cols)
    (length:(image a (contactHead a.tab front d) back halt).length≤n)
    (space:Small b (2*Flat.Main.offset d u.n)) (sp:Small b (peak a.tab u))
    (large:Small b (visited a c (block a.tab u) (contactStart a.tab c n) 0))
    (cost:required a≤coefficient) (width0:FiveStore.width S≤width u.n)
    (rect:StencilRepeat.fee a (physical u.n)≤R*(u.n*u.n)):
    let head:=contactHead a.tab front d
    ∃y Y S' t,Run codec ⟨Ordinary.image b codec u,weights⟩ (image a head back halt)
      (state codec file (jump X front.length)) (.step (state codec Y (jump y halt))) t ∧
      t≤contactFee a.tab c d coefficient exponent R ∧
      Live a.tab u S' y ∧ Stowed a.tab y c (room a.tab u) (block a.tab u) ∧
      agrees (post (src c) (contactAt c).x.routes).M (FiveStore.eval S')
        (post (src c) (contactAt c).x.routes).rows (post (src c) (contactAt c).x.routes).cols ∧
      Record.Data Y.main (physical u.n) (after c) ∧ atReg Y.env .ti 0 ∧
      Reentry.Frame file Y ∧ Chart (after c) Y.main (physical u.n+1) ∧
      Slab a.tab u (room a.tab u) (block a.tab u) X y ∧
      WordRAM.FieldCPU.Start (image a head back halt) u (jump y halt)
        (max halt (visited a c (block a.tab u) (contactStart a.tab c n) 0)):=by
  intro head
  let N:=contactStart a.tab c n
  have high:front.length+106≤n:=by
    have h:=(driveBounds_ofLength a head back halt length).longer
    rw [show head.length=front.length+106 from
      (launchLength ..).trans (by rw [normalizeLen])] at h
    omega
  have fit:Small b n:=large.down (by unfold visited contactStart;omega)
  obtain ⟨y,Y,t,rank,run,fee,pr,v,deck,stock,ch,boot,sl,ranks,keep,chart,slab,prices⟩:=
    seededFrame (codec:=codec) (I:=⟨Ordinary.image b codec u,weights⟩)
      (halt:=halt) a front back legal re next w z m r g phys live bound pre high fit space sp
  have h:n≤N:=Nat.le_add_right _ _
  have limits:=driveBounds_ofLength a head back halt (Nat.le_trans length h)
  have loop:LoopFrame X a codec c weights head back halt (room a.tab u) (block a.tab u) N
      (totalT c+totalC c) rank [] (totalC c) S (state codec Y (jump y head.length)):=by
    refine ⟨⟨y,rfl,v,deck,model,?_,slab⟩,stock,boot,sl,ranks⟩
    rw [visited,Nat.sub_self,Nat.zero_mul,Nat.add_zero];exact pr
  have pos:0<u.n:=by
    obtain ⟨h₁,h₂,_⟩:=WordAudit.sizes legal
    unfold physical at h₂;omega
  have cuts:totalC c≤physical u.n:=Nat.le_trans (show totalC c≤totalT c by
    change totalC c≤span u+2*totalC c;omega) (fits legal next)
  obtain ⟨z,Z,G',k,done,pay,live',stowed,ag,data,atEnd,same,fr',post⟩:=
    sweepFrame a codec weights head back N coefficient exponent R limits large
      legal re cost rfl prices ch loop pos width0 cuts rect
  have fr:Reentry.Frame Y Z:=⟨same.aux,same.digit,same.allHigh (boot.space.down (by decide))⟩
  have ck:Reentry.Keeps Y.main Z.main:=fun p _ h i j=>
    same.plane p i (boot.space.down (by omega)) (by omega) (by omega) j
  exact ⟨_,_,_,_,run.append done,Nat.add_le_add fee pay,live',stowed,ag,data,atEnd,keep.trans fr,chart.copy ck,fr',post⟩
#print axioms contactFrame
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
