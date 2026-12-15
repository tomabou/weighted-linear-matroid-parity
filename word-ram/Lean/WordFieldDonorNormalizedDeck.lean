import WordFieldDonorNormalizeTape
import WordFieldDonorPreparedImage
import WordGaugeDeckReady

/-! The price-normalization writeout is read directly by the physical
deck initializer. Both paths run in the same finite, prelinked image. -/
namespace WordRAM.FieldCPU.DonorScan
open Lean.Grind WordRAM Ordinary Native ParityCode ParityPrice
open PortChart.Exit.RoundState.Rotor (Cursor)
open PortChart.Exit.Reopen.Gauge.Device (query)
open PortController (grand)
open WordRelative.Source (after contactAt Reach)
open WordRAM.Native.Low32.Flat (axes baseBook fromCut fromAxis)
open WordRAM.FieldCPU.Gift (Charged)
open WordRAM.Native.Low32.Flat.Main (degree total billOf)
open RollKernel (Recipe)
open WordBootAuxCPU (atPC)
open WordRAM.Native.Low32.Chrono.Tint
open WordRAM.Native.Low32.Chrono.Tint.Archive (Chain size count)
open WordRAM.Native.Low32.Chrono (Record.Data)
open PortBill (physical)
open StencilPort (header)

set_option linter.unusedSectionVars false
set_option maxRecDepth 9000
set_option maxHeartbeats 340000

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {c : Cursor sc u}
  {b f d W R w l halt : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f}
  {A Q : File b} {L : Nat→Nat→Int}

def deckHead (T : TensorBlocks.Table) (front : List Code) (d : Nat) :=
  let head:=afterNormalize T front d
  head++Alumni.readyCode T head.length

theorem deckHeadLength (T : TensorBlocks.Table) (front : List Code) (d : Nat) :
    (deckHead T front d).length=front.length+22+84 := by
  unfold deckHead
  rw [List.length_append,Alumni.readyLength,normalizeLen]

theorem normalDeckImage {l : Nat} (a : Recipe .rect (2*l) (4*l+1))
    (front back : List Code) (d halt : Nat) :
    Alumni.image a (deckHead a.tab front d) back halt=
      withNormalize a d front
        (Alumni.readyCode a.tab (afterNormalize a.tab front d).length++
          Alumni.drive (deckHead a.tab front d).length halt)
        (deckHead a.tab front d).length back := by
  unfold Alumni.image Alumni.prelude withNormalize
  congr 1
  simp only [deckHead,List.append_assoc]

theorem normalizedDeck (a : Recipe .rect (2*l) (4*l+1))
    (contact : Reach a.tab sc u (contactAt c).x) (next : Reach a.tab sc u (after c))
    (legal : u.Legal) (weights : W≤(u.n+2)^d)
    (charged : Charged c A Q L R w (WordRenewRoom.cap u W))
    (hints : Alumni.Hints A.main (Alumni.src c))
    (routes : WordRAM.Native.Low32.Chrono.Record.Data A.main (physical u.n) (contactAt c).x)
    (front back : List Code)
    (phys : Native.Probe.index σ (header a.tab)=physical u.n)
    (grand0 : Native.Probe.index σ 16=grand u)
    (space : Small b (2*WordRAM.Native.Low32.Flat.Main.offset d u.n))
    (fit : Small b (front.length+22+84)) (low : Small b 66) (peak : Small b (Alumni.peak a.tab u)) :
    ∃ τ Z rank k,Run C I (Alumni.image a (deckHead a.tab front d) back halt) (atPC σ Q front.length)
      (.step (atPC τ Z (deckHead a.tab front d).length)) k ∧
      k≤58+8*degree d+(billOf (after c) (grand u)+17+GaugeRelocated.total (total (after c)) (grand u)+1)+
        Alumni.readyFee a.tab c ∧
      Alumni.Boot Z.env c (Alumni.room a.tab u) (Alumni.block a.tab u) ∧
      atReg Z.env .ti (count c) ∧ Alumni.Supply Z.main c ∧
      Chain Z.main (physical u.n) c [] (count c) ∧
      Deck.Filled τ (Alumni.block a.tab u) (Alumni.room a.tab u) 0 (size c)
        (Alumni.logical c) (Alumni.dense c) ∧
      Alumni.Changes σ τ (Alumni.room a.tab u) (4*size c) ∧
      GaugeRelocated.Ranks Z.main (total (after c)) rank ∧ Z.aux=Q.aux ∧
      ∀i j,j<(after c).book.cs.length→(after c).book.sets j i=true→
        (rank i=rank ((axes (after c)).length+j) ↔
          (query (baseBook c) (fromCut c j)).target=(query (baseBook c) (fromCut c j)).score (fromAxis c i)) := by
  let head:=deckHead a.tab front d
  let mid:=afterNormalize a.tab front d
  let inlet:=Alumni.readyCode a.tab mid.length++Alumni.drive head.length halt
  have pos : mid.length=front.length+22:=normalizeLen ..
  have endPos : head.length=mid.length+84 := by rw [deckHeadLength,pos]
  have eq : Alumni.image a head back halt=withNormalize a d front inlet head.length back :=
    normalDeckImage a front back d halt
  obtain ⟨tail,imageEq⟩:=normalizeSuffix a d front inlet head.length back
  obtain ⟨Y,J,G,rank,k,first,priceFee,rankAt,lo,hi,ext,idx,frame,aux,plane,neg,classes⟩:=
    normalizeTape (C:=C) (I:=I) (header:=header a.tab) (d:=d) next legal weights charged front tail
      phys grand0 space (fit.down (by omega))
  rw [←imageEq,←eq,←pos] at first
  have place : Deck.Site (Alumni.image a head back halt) b mid.length (Alumni.readyCode a.tab mid.length) := by
    refine ⟨by rw [Alumni.readyLength,pos];exact fit,?_⟩
    intro i mi
    rw [eq,pos,inletPlacement a d front inlet head.length back i
      (by unfold inlet; rw [List.length_append]; omega)]
    simp only [inlet,List.getD,List.getElem?_append_left mi]
    rw [pos]
  obtain ⟨τ,Z,j,last,fee,keep,aux',boot,cursor,stock,chain,filled,change⟩ :=
    Alumni.readyRun (codec:=C) (I:=I) (σ:=σ) place
      (Alumni.fetchData charged hints routes lo hi frame low) plane neg grand0 phys legal contact next peak
  rw [←endPos] at last
  have finalRanks : GaugeRelocated.Ranks Z.main (total (after c)) rank :=
    ⟨rankAt.small, fun i hi=>(keep.stays.read 22 (low.down (by decide)) (by decide) (by decide) (by decide) i 0).trans (rankAt.read i hi)⟩
  exact ⟨τ,Z,rank,k+j,first.append last,by omega,boot,cursor,stock,chain,filled,change,finalRanks,
    aux'.trans aux,classes⟩

#print axioms normalizedDeck
end WordRAM.FieldCPU.DonorScan
