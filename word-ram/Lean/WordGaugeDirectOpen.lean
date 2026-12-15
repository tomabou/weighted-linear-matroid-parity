import WordGaugeLayoutComplete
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


open FieldCPU.Gift.Restore (visit regenerateSaved Open)

def directStep (T:TensorBlocks.Table) (front:List Code):=
  FieldCPU.Gift.Restore.exit T front++Signals.code T

def directMark (T:TensorBlocks.Table) (front:List Code):=
  Flag.afterMark T (directStep T front) true

def directEnd (T:TensorBlocks.Table) (front:List Code):=
  rebased T (directMark T front)

theorem directLayout (T:TensorBlocks.Table) (front back:List Code):
    ∃suffix,directEnd T front++back=visit T front suffix:=by
  simp only [visitEq,directEnd,rebased,directMark,Flag.afterMark,directStep,List.append_assoc]
  exact ⟨_,rfl⟩

theorem directRebased (r:Open T C inp sc (contactAt c).x name S x X σ H n Q V M D₀ m K)
    (weights:Ix b→Word b)
    (pos:σ.pc.val=front.length)
    (rows:tracks H.main 0 (physical inp.n) (number (contactAt c).x.line.desk))
    (routes:Low32.Chrono.Record.Data H.main (physical inp.n) (contactAt c).x)
    (start:Start (directEnd T front++back) inp (pack x X front.length) n)
    (len:(directEnd T front).length≤n)
    (room:Small b 66)
    (space₁:Small b (ceiling T inp front n m+8484*inp.n+154+Flag.charge T c+rebaseFee T inp.n))
    (head₁:Small b (header T+5)) (busy:0<(after c).debt inp)
    (input:WordSize.Axis.Integers sc inp W)
    (room₁:grand inp*(maxPrice inp W+maxPrice inp W)≤K)
    (baseHigh:directory T inp.n+physical inp.n*physical inp.n≤X.ix (header T+1))
    (safe:RoomFor b 3 1 K (highWidth inp) 1 1):
    let fuel:=ceiling T inp front n m
    let R:=directEnd T front
    ∃(B:File b) (Y:Ctrl F P) (i j t:Nat) (L₀:Nat→Nat→Int),
      Run C (env C inp weights) (R++back) ⟨σ,H⟩ (.step (state C B (jump Y R.length))) (i+j+t) ∧
      i≤allowance inp m+350000*(grand inp*grand inp*highWidth inp)+Signals.cap c ∧
      j≤Flag.charge T c ∧ t≤rebaseFee T inp.n+11 ∧
      Start (R++back) inp (jump Y R.length) (fuel+8484*inp.n+154+Flag.charge T c+rebaseFee T inp.n) ∧
      PortClip.Live T inp (FiveStore.initial (src c).front.desk.shelf.M) Y ∧
      HighAt T inp Y ∧ X.ix (header T+1)+physical inp.n*physical inp.n≤Y.index (header T+1) ∧
      Pocket T c Y B name L₀ (highRows inp) (highWidth inp) K ∧
      (∀i j,get B.main .gram 7 i j=get H.main .gram 7 i j):=by
  intro fuel R
  let L:=directStep T front
  let D:=directMark T front
  let early:=FieldCPU.Gift.Restore.exit T front
  let f₀:=fuel+8484*inp.n+154
  let prog₀:=R++back
  have sp:Small b f₀:=space₁.down (Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..))
  have long:L.length+104≤f₀:=by
    have e:D.length=L.length+104:=Flag.afterLength _ _ _
    have h:D.length≤R.length:=by unfold R directEnd rebased;rw [List.length_append];exact Nat.le_add_right ..
    unfold f₀ fuel Gift.Restore.ceiling;change R.length≤n at len;omega
  have length:L.length=early.length+6:=by rw [show L=early++Signals.code T by rfl,List.length_append,Signals.length]
  obtain ⟨post,e⟩:=directLayout T front back
  rw [e] at start
  obtain ⟨B,Y,i,L₀,run,price,pre,z,trail,bf,_,ix,_,_,d2,_,ds,d5,kept⟩:=
    regenerateSaved r pos start sp head₁ weights busy input room₁ safe
  rw [←e] at run pre
  have here:=stateIndex (x:=pack x Y early.length) C (room.down (show 16≤66 by decide))
    (sp.down (pre.moves.2 16))
  have dim:=stateIndex (x:=pack x Y early.length) C (head₁.down (show header T≤header T+5 by omega))
    (sp.down (pre.moves.2 (header T)))
  have tail:∃tail,prog₀=early++Signals.code T++tail:=by
    simp only [prog₀,R,directEnd,rebased,directMark,Flag.afterMark,directStep,early,List.append_assoc]
    exact ⟨_,rfl⟩
  obtain ⟨tail,eq⟩:=tail
  obtain ⟨Y',n',added,paid,keep,charge,hints,route⟩:=Signals.install (codec:=C) (I:=env C inp weights)
    early tail (sp.down (show early.length+5≤f₀ by omega)) r.en.legal r.en.reached z trail
    rows r.bank.mask routes (here.trans d2) (dim.trans d5)
  rw [←eq,←length] at added
  have landed:Start prog₀ inp (pack x Y L.length) f₀:=
    ⟨⟨by change L.length≤_;omega,pre.moves.2⟩,pre.prog,pre.rows,pre.pairs,pre.columns⟩
  have frame:=Signals.other keep.main room
  have g:Gift.Trail c H Y':=by
    constructor
    · intro j i;rw [frame 8 (by decide),trail.live]
    intro i mi;rw [frame 11 (by decide),trail.runs _ mi]
  have bound:Y.ix (header T+1)=X.ix (header T+1):=by
    have hi:=head₁.down (show header T+1≤header T+5 by omega)
    rw [ix _ hi (by unfold header RollRowRoute.fence RollRowRoute.bank;omega)]
    exact r.shown.keep _ hi (by unfold Arena.pinned directory;omega)
  have ext:=Flag.extent (X:=Y) (T:=T) r.en.legal (by rw [bound];exact baseHigh)
  let postMark:=rebaseCode T D++back
  have postEq:prog₀=D++postMark:=by unfold prog₀ R directEnd rebased postMark;rw [List.append_assoc]
  rw [postEq] at landed
  obtain ⟨top,model,small⟩:=r.model
  obtain ⟨A,Z,j,ev,fee,st,b₁,key,_,flags,zz,z₁,z₂,f,p,off,_,_⟩:=
    Flag.native16 (codec:=C) (I:=env C inp weights) true L postMark
      r.en.legal r.en.reached charge hints g rows ds model.toIndexed route bf d2 ext landed
      (by unfold f₀;omega) long sp
  change Run _ _ (D++postMark) _ _ _ at ev
  change Start (D++postMark) _ _ _ at st
  rw [←postEq] at ev st
  let U:=pack x Z D.length
  have panel:Pocket T c U A name L₀ (highRows inp) (highWidth inp) K:=by
    refine ⟨zz,z₁,z₂,?_,p,?_,key,Flag.Outside.kept r.en.legal off kept⟩
    · intro k mk
      rw [f.main.gr 8 (room.down (by decide)) 0 (room.down (by decide)) (by decide),g.live]
      exact rows _ mk
    simp [Flag.address] at flags
    exact flags
  have ext₀:Z.ix (header T+1)=X.ix (header T+1):=
    (off _ (Flag.Outside.headerAt T inp)).trans bound
  have high:HighAt T inp U:=by unfold HighAt;change _≤Z.ix _;rw [ext₀];exact baseHigh
  have le:R.length≤f₀+Flag.charge T c:=by unfold f₀ fuel Gift.Restore.ceiling;change R.length≤n at len;omega
  obtain ⟨W,B',t,r₂,cost,s₂,live,raised,hh,same,main,_⟩:=rebasePocket (X:=U) C weights D back
    r.en.legal b₁ model panel small high (DonorScan.raiseStart st (Nat.add_le_add_left fee _)) le space₁
  refine ⟨B',W,_,j,t,L₀,((run.append added).append ev).append r₂,Nat.add_le_add price paid,
    fee,cost,s₂,live,hh,?_,same,?_⟩
  · rw [←ext₀];exact raised
  intro u v;rw [main,Flag.whole f.main room 7 (by decide),frame 7 (by decide),z.history 7 (.inl rfl)]

#print axioms directRebased
end WordRAM.Native.Consult.Track
