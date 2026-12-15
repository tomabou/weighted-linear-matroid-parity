import WordGiftTrackRun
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

theorem entered (r : FrameIn a.tab inp sc s name S X H n top Q V M D₀ m K)
    (weights : Ix b → Word b) (site : Station a b q exit front rest prog)
    (size : xs.length < 2^d)
    (mem : LoadedTree X b f base m (grow d 0 xs))
    (headers : ∀ z∈xs, AliasHeader b n X s.line name (owner z) z.1)
    (entries : ListOK (Listing r.en X .plus o xs owner dec (highRows inp) (highWidth inp) M V name b n m)
      X n l (s.line.desk.domain .plus))
    (cur : X.ix 27=l) (pos : σ.pc.val=(landing a.tab front q rest).length)
    (bank : Banks H m (highRows inp) (highWidth inp) K 16 M V)
    (saved : Display C x X σ n)
    (start : Start prog inp (pack x X ((landing a.tab front q rest).length+140)) n)
    (space : Small b (goalBound a s inp n front.length q))
    (buf : Buffer a.tab S (physical inp.n) (width inp.n) (directory a.tab inp.n) X)
    (head : Small b (header a.tab)) (room : Small b 66)
    (cap : Small b (Seal.slot (directory a.tab inp.n) (physical inp.n)+1))
    (pairs : Contact s) :
    let u₀:=goalBound a s inp n front.length q
    ∃τ J Z t,Run C (env C inp weights) prog ⟨σ,H⟩ (.step ⟨τ,J⟩) t ∧
      t≤spent a s inp d ∧ Same X Z ∧ Display C x Z τ u₀ ∧ τ.pc.val=(first a.tab front q).length ∧
      Open a.tab C inp sc s name S x Z τ J u₀ Q V M D₀ m K ∧
      Start prog inp (pack x Z (first a.tab front q).length) u₀:=by
  obtain ⟨τ,J,Z,t,run,le,_,_,same,ans⟩:=onImage r weights site size mem headers entries cur pos
    bank saved start space buf head room cap
  obtain ⟨closed,i,j,e⟩:=pairs
  rcases ans with ⟨_,h,_⟩|⟨_,_,_,_,u,v,_,_,h⟩|⟨pc,display,ok,st⟩
  · rw [h] at e;cases e
  · rw [closed] at h;cases h
  exact ⟨τ,J,Z,t,run,le,same,display,pc.trans (firstSize ..).symm,ok,by rw [firstSize];exact st⟩

theorem final (r : FrameIn a.tab inp sc s name S X H n top Q V M D₀ m K)
    (weights : Ix b → Word b) (site : Station a b q exit front rest prog)
    (size : xs.length < 2^d)
    (mem : LoadedTree X b f base m (grow d 0 xs))
    (headers : ∀ z∈xs, AliasHeader b n X s.line name (owner z) z.1)
    (entries : ListOK (Listing r.en X .plus o xs owner dec (highRows inp) (highWidth inp) M V name b n m)
      X n l (s.line.desk.domain .plus))
    (cur : X.ix 27=l) (pos : σ.pc.val=(landing a.tab front q rest).length)
    (bank : Banks H m (highRows inp) (highWidth inp) K 16 M V)
    (saved : Display C x X σ n)
    (start : Start prog inp (pack x X ((landing a.tab front q rest).length+140)) n)
    (space : Small b (goalBound a s inp n front.length q))
    (buf : Buffer a.tab S (physical inp.n) (width inp.n) (directory a.tab inp.n) X)
    (head : Small b (header a.tab)) (room : Small b 66)
    (cap : Small b (Seal.slot (directory a.tab inp.n) (physical inp.n)+1))
    (pairs : Contact s) (blank : σ.out=[])
    (sp : Small b (ceiling a.tab inp (first a.tab front q) (goalBound a s inp n front.length q) m+
      14400*(inp.n*inp.n)+35)) (head₁ : Small b (header a.tab+5))
    (done : (s.reenter sc inp).debt inp=0) :
    ∃o j, Run C (env C inp weights) prog ⟨σ,H⟩ (.finish o) j ∧
      reveal o=s.harvest.result sc inp ∧
      j≤spent a s inp d+allowance inp m+22400*(inp.n*inp.n)+22 ∧ inp.right (reveal o):=by
  obtain ⟨τ,J,Z,t,run,le,_,_,pc,ok,st⟩:=entered r weights site size mem headers entries cur pos
    bank saved start space buf head room cap pairs
  obtain ⟨post,h⟩:=site.relay
  rw [h] at st
  have no : τ.out=[]:=ok.shown.out.trans (saved.out.symm.trans blank)
  obtain ⟨y,j,fin,value,cost,right⟩:=FieldCPU.Gift.Restore.terminal ok pc no st sp head₁ weights done
  rw [←h] at fin
  exact ⟨_,_,run.append fin,value,by omega,right⟩


theorem returnLive (r : FrameIn a.tab inp sc (contactAt c).x name S X H n top Q V M D₀ m K)
    (weights : Ix b → Word b) (site : Station a b q exit front rest prog)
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
        (.step (state C B (pack x Y (FieldCPU.Gift.Restore.exit a.tab (first a.tab front q)).length))) i ∧
      i≤spent a (contactAt c).x inp d+(allowance inp m+350000*(grand inp*grand inp*highWidth inp)) ∧
      Start (prog) inp (pack x Y (FieldCPU.Gift.Restore.exit a.tab (first a.tab front q)).length) (fuel+8484*inp.n+154) ∧
      (∃J,Charged c J B L₀ (highRows inp) (highWidth inp) K) ∧
      Buffer a.tab S (physical inp.n) (FiveBound.width inp.n) (directory a.tab inp.n) Y ∧
      (∀i,Small b i→28≤i→Y.ix i=X.ix i) ∧
      Y.ix 14=(contactAt c).x.debt inp ∧ Y.ix 15=2 ∧ Y.ix 16=grand inp ∧ Y.ix 23=Q.origin ∧
      Directory b fuel (directory a.tab inp.n) (physical inp.n) Y (contactAt c).x.line name ∧
      Y.ix (header a.tab)=physical inp.n ∧ Seal.kept (directory a.tab inp.n) (physical inp.n) inp Y :=by
  intro fuel
  obtain ⟨D,t⟩:=c.metric
  obtain ⟨E,bs,ts,ls,u⟩:=account c t
  obtain ⟨τ,J,Z,xs,run,le,same,ds,pc,ok,st⟩:=entered r weights site size mem headers entries cur pos
    bank saved start space buf head room cap u.accounts.1.contact
  obtain ⟨post,h⟩:=site.relay
  rw [h] at st
  obtain ⟨B,Y,j,x₀,r₁,cost,pre,z,bf,_,ix,d0,d1,d2,d3,d4,d5,d6⟩:=
    FieldCPU.Gift.Restore.regenerate ok pc st sp head₁ weights busy input room₁ safe
  rw [←h] at r₁ pre
  refine ⟨B,Y,_,x₀,run.append r₁,Nat.add_le_add le cost,pre,⟨J,z⟩,bf,?_,d0,d1,d2,d3,d4,d5,d6⟩
  intro i si hi
  rw [ix i si (by omega)]
  exact (ds.fixed i si (.inr (.inr (by omega)))).trans (same _ hi)

#print axioms entered
#print axioms final
#print axioms returnLive
end WordRAM.Native.Consult.Track
