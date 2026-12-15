import WordGaugeBitmapPayment
import WordGaugeBitmapStation
namespace WordRAM.Native.Consult.Track
open ParityRectRun (jump)
open Ordinary Probe ParityCode Lean.Grind FieldCPU Threaded Mixed
open ForestLine.Executable WordFredman
open PortChart.Exit.RoundState.Rotor ParityGuard
open StencilRelink (Frame Buffer)
open RollCode (Tape pack)
open PortBill (physical)
open FiveBound (width)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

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



open FieldCPU.ContactSeed (rebaseCode rebased rebaseFee rebasePocket Pocket HighAt)

def bridge (T:TensorBlocks.Table) (front:List Code) (q:Nat):List Code:=
  Signals.code T++(markCode T front q++rebaseCode T (markEnd T front q))

def returnEnd (T:TensorBlocks.Table) (front:List Code) (q:Nat):=
  rebased T (markEnd T front q)

theorem bridgeShape (T:TensorBlocks.Table) (front back:List Code) (q:Nat):
    landing T front q (bridge T front q++back)=returnEnd T front q++back:=by
  simp only [landing,bridge,returnEnd,rebased,markEnd,stepAt,Flag.afterMark,markCode,List.append_assoc]

theorem returnRebased (r : FrameIn a.tab inp sc (contactAt c).x name S X H n top Q V M D₀ m K)
    (weights : Ix b → Word b) (site : Station a b q exit front rest prog)
    (prefixCode:rest=bridge a.tab front q++back)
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
    (space₁:Small b (FieldCPU.Gift.Restore.ceiling a.tab inp (first a.tab front q)
      (goalBound a (contactAt c).x inp n front.length q) m+8484*inp.n+154+Flag.charge a.tab c+rebaseFee a.tab inp.n))
    (head₁ : Small b (header a.tab+5)) (busy : 0<(after c).debt inp)
    (input : WordSize.Axis.Integers sc inp W)
    (room₁ : grand inp*(maxPrice inp W+maxPrice inp W)≤K)
    (baseHigh:directory a.tab inp.n+physical inp.n*physical inp.n≤X.ix (header a.tab+1))
    (safe : RoomFor b 3 1 K (highWidth inp) 1 1) :
    let fuel:=FieldCPU.Gift.Restore.ceiling a.tab inp (first a.tab front q) (goalBound a (contactAt c).x inp n front.length q) m

    let R:=returnEnd a.tab front q
    ∃(B : File b) (Y : Ctrl F P) (i j t : Nat) (L₀ : Nat→Nat→Int),
      Run C (env C inp weights) prog ⟨σ,H⟩ (.step (state C B (jump Y R.length))) (i+j+t) ∧
      i≤spent a (contactAt c).x inp d+(allowance inp m+350000*(grand inp*grand inp*highWidth inp))+Signals.cap c ∧
      j≤Flag.charge a.tab c ∧ t≤rebaseFee a.tab inp.n+11 ∧
      Start prog inp (jump Y R.length) (fuel+8484*inp.n+154+Flag.charge a.tab c+rebaseFee a.tab inp.n) ∧
      PortClip.Live a.tab inp (FiveStore.initial (src c).front.desk.shelf.M) Y ∧
      HighAt a.tab inp Y ∧ X.ix (header a.tab+1)+physical inp.n*physical inp.n≤Y.index (header a.tab+1) ∧
      Pocket a.tab c Y B name L₀ (highRows inp) (highWidth inp) K ∧
      (∀i j,get B.main .gram 7 i j=get H.main .gram 7 i j):=by
  intro fuel R
  let D:=markEnd a.tab front q
  let E:=rebaseCode a.tab D
  have e:rest=Signals.code a.tab++(markCode a.tab front q++(E++back)):=by
    rw [prefixCode,bridge];simp only [List.append_assoc,D,E]
  have sp:Small b (fuel+8484*inp.n+154):=space₁.down
    (Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..))
  obtain ⟨A,Z,i,j,L₀,run,price,fee,st,ch,mh,route,current,seven,panel,bf,flags,key,ext,_,arch⟩:=
    returnMarked r weights site e routes size mem headers entries cur pos bank saved start space buf
      head room cap sp head₁ busy input room₁ baseHigh safe
  let U:=pack x Z D.length
  have p:Pocket a.tab c U A name L₀ (highRows inp) (highWidth inp) K:=
    ⟨ch,mh,route,current,panel,flags,key,arch⟩
  have high:HighAt a.tab inp U:=by unfold HighAt;change _≤Z.ix _;rw [ext];exact baseHigh
  have h: R.length≤n:=by
    have v:=start.moves.1
    change (landing a.tab front q rest).length+140≤n at v
    rw [prefixCode,bridgeShape,List.length_append] at v
    exact Nat.le_trans (Nat.le_add_right ..) (Nat.le_trans (Nat.le_add_right ..) v)
  have le:R.length≤fuel+8484*inp.n+154+Flag.charge a.tab c:=by
    unfold fuel FieldCPU.Gift.Restore.ceiling goalBound;omega
  obtain ⟨post,here⟩:=site.relay
  have loc:prog=R++(back++post):=by
    rw [here,visitEq,prefixCode]
    simpa only [landing,List.append_assoc] using
      (congrArg (·++post) (bridgeShape a.tab front back q))
  rw [loc] at st
  obtain ⟨Y,B,t,r₂,cost,s₂,live,raised,hh,same,main,_⟩:=rebasePocket (X:=U) C weights D (back++post)
    r.en.legal bf r.model p r.small high (DonorScan.raiseStart st
      (Nat.add_le_add_left fee _)) le space₁
  change Run _ _ (R++(back++post)) _ _ _ at r₂
  change Start (R++(back++post)) _ _ _ at s₂
  rw [←loc] at r₂ s₂
  refine ⟨B,Y,i,j,t,L₀,run.append r₂,price,fee,cost,s₂,live,hh,?_,same,?_⟩
  · rw [←ext];exact raised
  intro u v;rw [main];exact seven _ _

#print axioms returnRebased
end WordRAM.Native.Consult.Track

