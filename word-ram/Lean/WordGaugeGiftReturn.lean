import WordGaugeGiftEntered
import WordGaugeGiftInstall
import WordFieldDonorLoopStep
namespace WordRAM.Native.Consult.Track
open Ordinary Probe ParityCode Lean.Grind FieldCPU Threaded Mixed
open ForestLine.Executable WordFredman
open PortChart.Exit.RoundState.Rotor ParityGuard
open StencilRelink (Frame Buffer)
open RollCode (Tape pack)
open PortBill (physical)
open FiveBound (width)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 550000

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f pc n k D ret top i j hit miss emptyPc m d u A R w addr base : Nat}
  {inp : Input F P} {x : Ctrl F P} {X : Tape F}
  {C : Codec F f} {σ τ : State b f} {H : File b} {weights : Ix b → Word b}
  {S : FiveStore.Store F} {prog : List Code} {a : RollKernel.Recipe .rect (2*k) (4*k+1)}
  {s : Sheet F P} {name : Nat → Nat} {sc : Scalars P} {T : TensorBlocks.Table}
  {h : Enabled T sc inp s} {role : Role} {o vv : Nat → Int}
  {xs : List Cell} {owner : Cell → Nat} {dec : Coord → Option Nat}
  {M : Nat → Int} {V : Store}





open Low32 Low32.Chrono Low32.Chrono.Tint
open WordWide (lit)
open ParityUnits ParitySenderTrack ParityGrowthFork
variable {A₀ : Desk F P} {N t : Nat} {Y : Mem b} {ρ : Env b} {B₀ : Reg}

open WordBootGate (ownEnv captureAt)
open WordBootAuxCPU (atPC)
open WordBootWeightInit (litAt)
open FieldCPU.Gift.Restore (Keeps)
open StencilPort (header)
variable {I : InputROM b f} {p q : Nat}

open FieldCPU.Gift.Restore (Open Pads raiseDir highRows highWidth visit)
open FieldCPU.Seal (slot kept)
open StencilStartup (directory)
open Pane (Directory)
open Roster (Slots)
open WordOrbit (Contact)
open WordBootAuxCPU (jumpAt)
open WordAudit.Foreign.Weave (OnHeader)
open Arena (Shown)
variable {Q : Slots} {D₀ : Nat→Nat} {K z p₁ : Nat} {G J : File b} {Z : Tape F}

variable {gatePc l exit : Nat}

open WordRAM.Native.Consult.Alias (AliasHeader)

open WordBootWiredImage (Tail)
open FieldCPU.Joined (Exits)
open RollKernel (Recipe)
open FieldCPU.Gift.Restore (visitEq prefixVisit)
variable {front rest back : List Code} {ex : Exits}

open FieldCPU.Repair.Reseat
open WordBootWiredImage (clockStart contactStart meeting)
variable {resume halt alt : Nat} {init extra : List Code} {ex₀ : Exits}
set_option maxRecDepth 9500


open Cross (FrameIn)
open WordRelative.Source (contactAt after account)
open WordSize (maxPrice)
open PortController (grand)
open Linear (RoomFor)
open FieldCPU.Gift.Restore (ceiling allowance)
open FieldCPU.Gift (Charged)
variable {c : PortChart.Exit.RoundState.Rotor.Cursor sc inp} {W : Nat}

open Low32.Chrono.Tint.Alumni (Hints src)
open FieldCPU.DonorScan (stateIndex)
open Low32.Chrono.Tint.Alumni

def stepAt (T:TensorBlocks.Table) (front:List Code) (q:Nat):=
  FieldCPU.Gift.Restore.exit T (first T front q)++Signals.code T

theorem stepAtLen (T:TensorBlocks.Table) (front:List Code) (q:Nat):
    (stepAt T front q).length=(FieldCPU.Gift.Restore.exit T (first T front q)).length+6:=by
  rw [stepAt,List.length_append,Signals.length]

theorem returnReady (r : FrameIn a.tab inp sc (contactAt c).x name S X H n top Q V M D₀ m K)
    (weights : Ix b → Word b) (site : Station a b q exit front rest prog)
    (prefixCode:rest=Signals.code a.tab++back)
    (routes:Low32.Chrono.Record.Data H.main (physical inp.n) (contactAt c).x)
    (size : xs.length < 2^d)
    (mem : LoadedTree X b f base m (grow d 0 xs))
    (headers : ∀ z∈xs, AliasHeader b n X (contactAt c).x.line name (owner z) z.1)
    (entries : ListOK (Listing r.en X .plus o xs owner dec (highRows inp) (highWidth inp) M V name b n m)
      X n l ((contactAt c).x.line.desk.domain .plus))
    (cur : X.ix 27=l) (pos : σ.pc.val=(landing a.tab front q rest).length)
    (bank : Banks H m (highRows inp) (highWidth inp) K 16 M V)
    (saved : Display C x X σ n)
    (start : Start prog inp (pack x X ((landing a.tab front q rest).length+140)) n)
    (space : Small b (goalBound a (contactAt c).x inp n front.length q))
    (buf : Buffer a.tab S (physical inp.n) (width inp.n) (directory a.tab inp.n) X)
    (head : Small b (header a.tab)) (room : Small b 66)
    (cap : Small b (Seal.slot (directory a.tab inp.n) (physical inp.n)+1))
    (sp : Small b (FieldCPU.Gift.Restore.ceiling a.tab inp (first a.tab front q) (goalBound a (contactAt c).x inp n front.length q) m+8484*inp.n+154))
    (head₁ : Small b (header a.tab+5)) (busy : 0<(after c).debt inp)
    (input : WordSize.Axis.Integers sc inp W)
    (room₁ : grand inp*(maxPrice inp W+maxPrice inp W)≤K)
    (safe : RoomFor b 3 1 K (highWidth inp) 1 1) :
    let fuel:=FieldCPU.Gift.Restore.ceiling a.tab inp (first a.tab front q) (goalBound a (contactAt c).x inp n front.length q) m
    ∃(B : File b) (Y : Tape F) (i : Nat) (L₀ : Nat→Nat→Int),
      Run C (env C inp weights) (prog) ⟨σ,H⟩
        (.step (state C B (pack x Y (stepAt a.tab front q).length))) i ∧
      i≤spent a (contactAt c).x inp d+(allowance inp m+350000*(grand inp*grand inp*highWidth inp))+Signals.cap c ∧
      Start (prog) inp (pack x Y (stepAt a.tab front q).length) (fuel+8484*inp.n+154) ∧
      Charged c B B L₀ (highRows inp) (highWidth inp) K ∧ Hints B.main (src c) ∧
      Low32.Chrono.Record.Data B.main (physical inp.n) (contactAt c).x ∧
      FieldCPU.Gift.Trail c H B ∧ (∀i j,get B.main .gram 7 i j=get H.main .gram 7 i j) ∧
      Buffer a.tab S (physical inp.n) (FiveBound.width inp.n) (directory a.tab inp.n) Y ∧
      (∀i,Small b i→28≤i→Y.ix i=X.ix i) ∧
      Y.ix 14=(contactAt c).x.debt inp ∧ Y.ix 15=2 ∧ Y.ix 16=grand inp ∧ Y.ix 23=Q.origin ∧
      Directory b fuel (directory a.tab inp.n) (physical inp.n) Y (contactAt c).x.line name ∧
      Y.ix (header a.tab)=physical inp.n ∧ Seal.kept (directory a.tab inp.n) (physical inp.n) inp Y :=by
  intro fuel
  obtain ⟨D,t⟩:=c.metric
  obtain ⟨E,bs,ts,ls,u⟩:=account c t
  obtain ⟨τ,J,Z,xs,run,le,same,gram,ds,pc,ok,st⟩:=enteredData r weights site size mem headers entries cur pos
    bank saved start space buf head room cap u.accounts.1.contact
  obtain ⟨post,h⟩:=site.relay
  rw [h] at st
  obtain ⟨B,Y,j,x₀,r₁,cost,pre,z,trail,bf,_,ix,d0,d1,d2,d3,d4,d5,d6⟩:=
    FieldCPU.Gift.Restore.regenerateSaved ok pc st sp head₁ weights busy input room₁ safe
  rw [←h] at r₁ pre
  let early:=FieldCPU.Gift.Restore.exit a.tab (first a.tab front q)
  let fuel':=fuel+8484*inp.n+154
  have eq:prog=early++Signals.code a.tab++(back++post):=by
    rw [h,visitEq,prefixCode];simp only [early,List.append_assoc]
  have len:early.length+6≤fuel':=by
    have p:=start.moves.1
    change (landing a.tab front q rest).length+140≤n at p
    rw [landing,List.length_append] at p
    change early.length+rest.length+140≤n at p
    unfold fuel' fuel FieldCPU.Gift.Restore.ceiling goalBound;omega
  have rows:tracks J.main 0 (physical inp.n) (number (contactAt c).x.line.desk):=by
    intro i hi;unfold get;rw [gram];exact r.rows _ hi
  have hist:Low32.Chrono.Record.Data J.main (physical inp.n) (contactAt c).x:=by
    intro k mk i mi;unfold Low32.Chrono.Record.Cell get;rw [gram];exact routes _ mk _ mi
  have here:=stateIndex (x:=pack x Y early.length) C (room.down (show 16≤66 by decide))
    (sp.down (pre.moves.2 16))
  have dim:=stateIndex (x:=pack x Y early.length) C head (sp.down (pre.moves.2 (header a.tab)))
  obtain ⟨Y',n',added,paid,keep,charge,hints,route⟩:=Signals.install (codec:=C) (I:=env C inp weights)
    early (back++post) (sp.down (show early.length+5≤fuel' by omega)) r.en.legal r.en.reached z trail
    rows ok.bank.mask hist (here.trans d2) (dim.trans d5)
  rw [←eq] at added
  have landed:Start prog inp (pack x Y (stepAt a.tab front q).length) fuel':=
    ⟨⟨by change (stepAt a.tab front q).length≤_;rw [stepAtLen];exact len,pre.moves.2⟩,
      pre.prog,pre.rows,pre.pairs,pre.columns⟩
  have frame:=Signals.other keep.main room
  rw [stepAtLen]
  refine ⟨Y',Y,_,x₀,(run.append r₁).append added,Nat.add_le_add (Nat.add_le_add le cost) paid,
    ?_,charge,hints,route,⟨?_,?_⟩,?_,bf,?_,d0,d1,d2,d3,d4,d5,d6⟩
  · rw [stepAtLen] at landed;exact landed
  · intro j i;rw [frame 8 (by decide),trail.live];unfold get;rw [gram]
  · intro i mi;rw [frame 11 (by decide),trail.runs _ mi]
  · intro i j;rw [frame 7 (by decide),z.history 7 (.inl rfl)];unfold get;rw [gram]
  intro i si hi
  rw [ix i si (by omega)]
  exact (ds.fixed i si (.inr (.inr (by omega)))).trans (same _ hi)

#print axioms returnReady
end WordRAM.Native.Consult.Track
