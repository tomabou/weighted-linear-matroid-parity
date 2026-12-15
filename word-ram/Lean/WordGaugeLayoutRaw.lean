import WordGaugeLayoutAxis
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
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
open WordRAM.FieldCPU.Gift (Charged Trail)
open Salary.Carry (turns)
namespace Flag
open PortEpoch.Physical.Sparse (hitCuts expand complete rearrange)
variable {name:Nat→Nat} {col:Bool} {l:Nat}

open WordBootAuxCPU (atPC)
open WordBootGate (save)
open WordRAM.FieldCPU.DonorScan.Deck (read Site Pad)
open WordRAM.FieldCPU.DonorScan.Deck.Bits (loader transfer Stable)
set_option maxHeartbeats 2000000
variable {d₀ M:Nat} {τ:Ordinary.State b f₀}
open WordRAM.FieldCPU.DonorScan.Deck.Issue (cmds len putIx Provides perform frame)
open WordRAM.FieldCPU.DonorScan.Deck (Ink compute)
open WordBootCursor (write write_read write_other)
open WordBootGate (ownEnv captureAt)
open StencilPort (header)
open PortChart (queueBase)
local notation "nodes" => ParityPriceDigits.count
namespace Layout
open WordRAM.FieldCPU.ContactSeed

open WordRAM.FieldCPU.DonorScan.Deck.Bits (Source Filled)
theorem source (p:Plan file.env c) (f:Found file.main c)
    (legal:u.Legal) (re:Reach T sc u (contactAt c).x):
    Source (save file .hit 0) entryE (totalT c) (50+1200*totalC c+13*physical u.n) (logical c):=by
  refine ⟨p.neg,?_⟩
  intro j mj
  let ρ':=bind (save file .hit 0).env .inner j
  have d:atReg ρ' .inner j:=one_bound (p.size.small.down (Nat.le_of_lt mj))
  have a:Plan ρ' c:=⟨⟨p.one,p.neg,p.space⟩,p.size,p.cuts,p.wide⟩
  have m:=dense_lt mj
  have hi:logical c j<physical u.n:=high legal re m
  have sp:=p.wide.down (Nat.le_of_lt hi)
  obtain ⟨_,r,fee⟩:=accumulate a d mj f legal re (totalC c) (Nat.le_refl _)
  have z:=Eval.fold (var_read a.cuts) r
  by_cases l:dense c j<span u
  · rw [answer,ite_eq_right (by omega),Int.natCast_zero] at z
    have v:=Ingest.addrAt (h:=file.main) a.toConst _ d (a.size.small.down mj) 6 (by decide)
    rw [f.roster j (by rw [dimensions];exact mj)] at v
    have eq:logical c j=dense c j:=low l
    change Eval file.main ρ' (addr .inner 6) (dir (dense c j)) 28 at v
    rw [show dir (dense c j)=dir (logical c j) by rw [eq]] at v
    exact ⟨_,subone (.yes z v) a.neg sp,by omega,sp⟩
  have t:span u+2*totalC c=totalT c:=rfl
  rw [answer,ite_eq_left (by omega)] at z
  exact ⟨_,subone (.no z (by unfold dir;omega) z) a.neg sp,by omega,sp⟩

open Reopen Reopen.Gauge Reopen.Gauge.Heritage
theorem rackEq (c:Cursor sc u):
    (Flat.axes (after c)).map (fromAxis c)=(rack (src c).board).axes:=by
  have r:=(WordRelative.Source.cycle c).1.restart
  have idx:=Compact.Indexed.station r.present.base r.present.even
  let alias₀:=Compact.axis (span u) (baseBook c)
  change ((Compact.chart alias₀ (post (src c) (contactAt c).x.routes)).axes.map alias₀.get)=_
  have kp:Compact.Keeps alias₀ (post (src c) (contactAt c).x.routes):=idx.preserves
  rw [kp.axes,List.map_map]
  simp [Function.comp_def,Compact.Alias.decode]
  exact r.tour.toLayout.axes

variable {X:Ctrl F P}
theorem ofIndex (v:∀j<xs.length,X.index (p+j)=atAxis xs j):PortGauge.Form.Raw X p xs:=by
  induction xs generalizing p with
  | nil=>trivial
  | cons i xs ih=>
    refine ⟨v 0 (by simp),ih ?_⟩
    intro j e
    rw [show p+1+j=p+j.succ by omega]
    exact v _ (by simp [e])

theorem ofFilled (v:Filled σ p 0 (totalT c) (logical c))
    (same:∀i,p≤i→i<p+totalT c→X.index i=read σ i):
    PortGauge.Form.Raw X p (rack (src c).board).axes:=by
  rw [←rackEq]
  apply ofIndex
  intro i mi
  rw [List.length_map,dimensions] at mi
  have m:i<(Flat.axes (after c)).length:=by rw [dimensions];exact mi
  have a:=v i mi 0 (by simp)
  rw [Nat.zero_add] at a
  rw [same _ (by omega) (by omega)]
  change read σ (p+i)=logical c i at a
  simpa [logical,dense,atAxis,List.getElem?_map,List.getElem?_eq_getElem m] using a
#print axioms source
#print axioms ofFilled
end Layout

end Flag
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
