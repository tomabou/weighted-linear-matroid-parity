import WordGaugeDeckLoad
import WordGaugeDeckTariff
import WordFieldDonorSweepComplete
import WordFieldDonorNormalizeTape
import WordFieldDonorPreparedImage
import WordHighChart
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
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

open WordRAM.FieldCPU.DonorScan (afterNormalize normalizeLen normalizeTape completedSweep visited
  withNormalize normalizeSuffix driveBounds_ofLength LoopData raiseStart)
open Flat.Main (degree billOf total offset)
open StencilClipSpec (agrees)
open FiveBound (width)
open Reentry (Chart)
variable {W R:Nat} {L:Nat→Nat→Int} {weights:Ix b→Word b}

def contactHead (T:TensorBlocks.Table) (front:List Code) (d:Nat):=
  launchDeck T (afterNormalize T front d)
def contactStart (T:TensorBlocks.Table) (c:Cursor sc u) (n:Nat):=n+readyFee T c
def initialPrice (c:Cursor sc u) (d:Nat):=58+8*degree d+
  (billOf (after c) (grand u)+17+GaugeRelocated.total (Flat.Main.total (after c)) (grand u)+1)

theorem positioned (a:Recipe .rect (2*l) (4*l+1)) (front back:List Code) (d halt:Nat):
    ∃suffix,image a (contactHead a.tab front d) back halt=
      front++WordRAM.FieldCPU.DonorScan.normalizeCode (header a.tab) d++suffix:=by
  let mid:=afterNormalize a.tab front d
  let head:=contactHead a.tab front d
  obtain ⟨v,g⟩:=WordRAM.FieldCPU.DonorScan.beforeBody a (prelude head halt) head.length back
  refine ⟨readyCode a.tab mid.length++(drive head.length halt++
    (WordRAM.FieldCPU.DonorScan.retained head.length++[.ordinary .abort]++v)),?_⟩
  change image a head back halt=_
  rw [image,g]
  simp only [prelude,head,contactHead,launchDeck,mid,afterNormalize,List.append_assoc]

theorem seeded (a:Recipe .rect (2*l) (4*l+1)) (front back:List Code)
    (legal:u.Legal) (re:Reach a.tab sc u (contactAt c).x) (next:Reach a.tab sc u (after c))
    (w:W≤(u.n+2)^d) (z:Charged c H file L R₀ w₀ (WordRenewRoom.cap u W))
    (m:Hints H.main (src c)) (r:Record.Data H.main (physical u.n) (contactAt c).x)
    (g:X.index 16=grand u) (phys:X.index (header a.tab)=physical u.n)
    (live:Live a.tab u S X) (bound:block a.tab u+physical u.n≤X.index (header a.tab+1))
    (pre:WordRAM.FieldCPU.Start (image a (contactHead a.tab front d) back halt) u (jump X front.length) n)
    (high:front.length+106≤n) (fit:Small b n)
    (space:Small b (2*Flat.Main.offset d u.n)) (sp:Small b (peak a.tab u)):
    let head:=contactHead a.tab front d
    ∃y Y t rank,Run codec I (image a head back halt) (state codec file (jump X front.length))
      (.step (state codec Y (jump y head.length))) t ∧
      t≤initialPrice c d+readyFee a.tab c ∧
      WordRAM.FieldCPU.Start (image a head back halt) u (jump y head.length) (contactStart a.tab c n) ∧
      Live a.tab u S y ∧ Stowed a.tab y c (room a.tab u) (block a.tab u) ∧
      Supply Y.main c ∧ Chain Y.main (physical u.n) c [] (totalC c) ∧
      Boot Y.env c (room a.tab u) (block a.tab u) ∧ atReg Y.env .ti (totalC c) ∧
      GaugeRelocated.Ranks Y.main (totalT c+totalC c) rank ∧
      Reentry.Frame file Y ∧ Chart (after c) Y.main (physical u.n+1) ∧
      ∀i j,j<(after c).book.cs.length→(after c).book.sets j i=true→
        (rank i=rank ((Flat.axes (after c)).length+j) ↔
          (activeQuery c j).target=(activeQuery c j).score (fromAxis c i)):=by
  intro head
  let mid:=afterNormalize a.tab front d
  have small:Small b 66:=sp.down (by unfold peak;omega)
  have pos:mid.length=front.length+22:=normalizeLen ..
  have size:Flat.Main.total (after c)=totalT c+totalC c:=by
    rw [Flat.Main.total,dimensions,show (after c).book.cs.length=totalC c from List.length_map _]
  have h:=stateIndex (x:=X) codec (sp.down (show header a.tab≤peak a.tab u by
    unfold peak block directory;omega)) (fit.down (pre.moves.2 _))
  have l₁:=stateIndex (x:=X) codec (small.down (show 16≤66 by decide)) (fit.down (pre.moves.2 _))
  obtain ⟨tail,placed⟩:=positioned a front back d halt
  obtain ⟨Y,J,G,rank,k,first,priceFee,rankAt,lo,hi,ext,idx,frame,aux,plane,neg,classes⟩:=
    normalizeTape (C:=codec) (I:=I) (σ:=lower b codec X) (header:=header a.tab)
      (d:=d) next legal w z front tail (h.trans phys) (l₁.trans g) space (fit.down (by omega))
  rw [←placed,←pos] at first
  change Run codec I (image a head back halt) (state codec file (jump X front.length))
    (.step (state codec Y (jump X mid.length))) k at first
  have continue₀:WordRAM.FieldCPU.Start (image a head back halt) u (jump X mid.length) n:=
    ⟨⟨show mid.length≤n by omega,pre.moves.2⟩,pre.prog,pre.rows,pre.pairs,pre.columns⟩
  obtain ⟨y,G',t,run,cost,pr,fr,kp,boot,sl,v,deck,stock,ch,rank',_⟩:=
    readyCtrl (codec:=codec) (I:=I) (halt:=halt) a mid back (fetchData z m r lo hi frame small)
      plane neg g phys legal re next live bound continue₀ (by omega) fit sp rankAt
  have p₁:Reentry.Frame file Y:=Reentry.Frame.normalize (small.down (by decide)) lo hi frame aux
  have p₂:Reentry.Frame Y G':=⟨kp,fr.stays.other _ (by decide),fun i j=>
    fr.stays.read 13 (small.down (by decide)) (by decide) (by decide) (by decide) i j⟩
  have src:Chart (after c) G (physical u.n+1):=⟨ext,idx⟩
  have chart:Chart (after c) G'.main (physical u.n+1):=
    src.copy ((Reentry.Keeps.normalize small hi frame).trans
      (fun p _ h=>fr.stays.read p (small.down (by omega)) (by omega) (by omega) (by omega)))
  rw [size] at rank'
  change Run codec I (image a head back halt) (state codec Y (jump X mid.length))
    (.step (state codec G' (jump y head.length))) t at run
  exact ⟨_,_,_,_,first.append run,Nat.add_le_add priceFee cost,
    raiseStart pr (Nat.add_le_add_left cost _),v,deck,stock,ch,boot,sl,rank',p₁.trans p₂,chart,classes⟩

#print axioms seeded
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
