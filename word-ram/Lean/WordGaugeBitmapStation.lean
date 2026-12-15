import WordGaugeBitmapKeep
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


def markCode (T:TensorBlocks.Table) (front:List Code) (q:Nat):List Code:=
  let p:=(stepAt T front q).length
  Flag.beginCode T p++Flag.second T (p+40) true
theorem markCodeLen (T:TensorBlocks.Table) (front:List Code) (q:Nat):
    (markCode T front q).length=104:=rfl
def markEnd (T:TensorBlocks.Table) (front:List Code) (q:Nat):=
   Flag.afterMark T (stepAt T front q) true

theorem returnMarked (r : FrameIn a.tab inp sc (contactAt c).x name S X H n top Q V M D₀ m K)
    (weights : Ix b → Word b) (site : Station a b q exit front rest prog)
    (prefixCode:rest=Signals.code a.tab++(markCode a.tab front q++back))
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
    (baseHigh:directory a.tab inp.n+physical inp.n*physical inp.n≤X.ix (header a.tab+1))
    (safe : RoomFor b 3 1 K (highWidth inp) 1 1) :
    let fuel:=FieldCPU.Gift.Restore.ceiling a.tab inp (first a.tab front q) (goalBound a (contactAt c).x inp n front.length q) m

    let R:=markEnd a.tab front q
    ∃(B : File b) (Y : RollCode.Tape F) (i j : Nat) (L₀ : Nat→Nat→Int),
      Run C (env C inp weights) prog ⟨σ,H⟩ (.step (state C B (pack x Y R.length))) (i+j) ∧
      i≤spent a (contactAt c).x inp d+(allowance inp m+350000*(grand inp*grand inp*highWidth inp))+Signals.cap c ∧
      j≤Flag.charge a.tab c ∧
      Start prog inp (pack x Y R.length) (fuel+8484*inp.n+154+j) ∧
      Charged c B B L₀ (highRows inp) (highWidth inp) K ∧ Hints B.main (src c) ∧
      Low32.Chrono.Record.Data B.main (physical inp.n) (contactAt c).x ∧
      tracks B.main 0 (physical inp.n) (number (contactAt c).x.line.desk) ∧
      (∀i j,get B.main .gram 7 i j=get H.main .gram 7 i j) ∧
      Flag.Panels B.main c name ∧
      Buffer a.tab S (physical inp.n) (FiveBound.width inp.n) (directory a.tab inp.n) Y ∧
      PortBitmap.Marked (physical inp.n) (PortChart.queueBase a.tab inp) (src c).board.X (src c).board.Y Y ∧
      Y.ix (StencilPivotCursor.key (directory a.tab inp.n) (physical inp.n)+3)=ParityPriceDigits.count inp ∧
      Y.ix (header a.tab+1)=X.ix (header a.tab+1) ∧
      Y.ix 16=grand inp ∧ Seal.kept (directory a.tab inp.n) (physical inp.n) inp Y:=by
  intro fuel R
  obtain ⟨B,Y,i,L₀,run,price,pre,w,mh,routes',g,seven,bf,ix,_,_,here,_,ds,_,kept⟩:=
    returnReady r weights site prefixCode routes size mem headers entries cur pos bank saved start space buf
      head room cap sp head₁ busy input room₁ safe
  have bound:Y.ix (header a.tab+1)=X.ix (header a.tab+1):=
    ix _ (head₁.down (by omega)) (by unfold header RollRowRoute.fence RollRowRoute.bank;omega)
  have ext:=Flag.extent (X:=Y) (T:=a.tab) r.en.legal (by rw [bound];exact baseHigh)
  obtain ⟨post,e⟩:=site.relay
  have progEq:prog=R++(back++post):=by
    rw [e,visitEq,prefixCode];simp only [R,markEnd,Flag.afterMark,stepAt,markCode,List.append_assoc]
  have hi:(stepAt a.tab front q).length+104≤fuel+8484*inp.n+154:=by
    have p:=start.moves.1
    change (landing a.tab front q rest).length+140≤n at p
    rw [landing,prefixCode,List.length_append,List.length_append,List.length_append,markCodeLen] at p
    rw [stepAt,List.length_append]
    unfold fuel FieldCPU.Gift.Restore.ceiling goalBound;omega
  rw [progEq] at pre
  obtain ⟨A,Z,j,ev,fee,st,b₁,key,_,flags,z,z₁,z₂,f,p,off,_,ix16⟩:=
    Flag.native16 (codec:=C) (I:=env C inp weights) true (stepAt a.tab front q) (back++post)
      r.en.legal r.en.reached w mh g r.rows ds r.model.toIndexed routes' bf here ext pre
      (by omega) hi sp
  change Run _ _ (R++(back++post)) _ _ _ at ev
  change Start (R++(back++post)) _ _ _ at st
  rw [←progEq] at ev st
  refine ⟨_,_,_,_,_,run.append ev,price,fee,st,z,z₁,z₂,?_,?_,p,b₁,?_,key,
     (off _ (Flag.Outside.headerAt a.tab inp)).trans bound,ix16,Flag.Outside.kept r.en.legal off kept⟩
  · intro k mk
    rw [f.main.gr 8 (room.down (by decide)) 0 (room.down (by decide)) (by decide),g.live]
    exact r.rows _ mk
  · intro i j;rw [Flag.whole f.main room 7 (by decide),seven]
  simpa [Flag.address] using flags
#print axioms returnMarked
end WordRAM.Native.Consult.Track
