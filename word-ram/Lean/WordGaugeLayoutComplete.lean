import WordGaugeLayoutLaunch
import WordGaugeVacancy
import WordGaugeLayoutCache
import WordGaugeBitmapStationRebase
import WordFieldContactCopyNative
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


open FieldCPU.ContactSeed.CopyMap (History setup populate)
open WordBootGate (save)
open WordRAM.FieldCPU.DonorScan.Deck (Site read)

def preface (T:TensorBlocks.Table):List Code:=
  [.lit .labels 1,.lit .scale (-1),.capture .terms (.reg (header T))]++FieldCPU.ContactSeed.CopyMap.setup
theorem preface_length (T:TensorBlocks.Table):(preface T).length=8:=rfl
def preFee (n:Nat):=100+700*physical n

open WordRelative.Source (Reach)
open PortChart.Exit PortChart.Exit.Chronicle
theorem spanRoom (legal:inp.Legal) (r:Reach T sc inp s):
    2*s.line.desk.vacant≤physical inp.n:=by
  obtain ⟨_,_,h⟩:=r
  obtain ⟨_,act⟩:=h.valid.2.1
  obtain ⟨_,l⟩:=WordOrbit.Stamp.exposed h
  have cc:=act.removalCeiling
  have lim:=(h.valid.1.state.bounded act).2
  have v:=(Compact.Indexed.station h.valid.1.state.mounted.st h.valid.1.state.even).all.length_eq
  rw [Compact.count,Compact.capacity] at v
  have g:=(WordAudit.sizes legal).2.1
  unfold Frontline.width at lim
  unfold Sheet.stamp at l
  unfold PortController.span at *
  omega

theorem prepareCache (r:FrameIn T inp sc s name S X H n top Q V M D₀ m K)
    (site:Site prog b p (preface T)) (pos:σ.pc.val=p)
    (history:History H.main s.book (physical inp.n))
    (bank:Banks H m (highRows inp) (highWidth inp) K 16 M V)
    (routes:Low32.Chrono.Record.Data H.main (physical inp.n) s)
    (saved:Display C x X σ n) (room:Small b 66)
    (dim:read σ (header T)=physical inp.n) (hi:Small b (physical inp.n+1)):
    ∃G t, Run C I prog ⟨σ,H⟩ (.step (atPC σ G (p+8))) t ∧ t≤preFee inp.n ∧
      FrameIn T inp sc s name S X G n top Q V M D₀ m K ∧
      Banks G m (highRows inp) (highWidth inp) K 16 M V ∧
      Low32.Chrono.Record.Data G.main (physical inp.n) s ∧
      Display C x X (go σ (p+8)) n ∧
      (∀i<physical inp.n,get G.main .gram 7 (physical inp.n+1) i=
        (s.book.copied s.line.desk.vacant i:Int)+1) ∧ History G.main s.book (physical inp.n):=by
  let N:=physical inp.n
  let L:=WordBootGate.save H .labels 1
  let U:=WordBootGate.save L .scale (-1)
  let A:=WordBootGate.save U .terms N
  have cap:Small b (p+8):=site.cap
  have r1:=nat_fits (room.down (show 1≤66 by decide))
  have r2:Fits b (-1):=by unfold Small at room;unfold Fits;omega
  have r3:=nat_fits (hi.down (show N≤physical inp.n+1 by unfold N;omega))
  have one:=litAt (C:=C) (I:=I) (σ:=σ) (H:=H) (dst:=.labels)
    (cap.down (show p≤p+8 by omega)) (site.line 0 (show 0<8 by decide)) r1
  have two:=litAt (C:=C) (I:=I) (σ:=σ) (H:=L) (dst:=.scale)
    (cap.down (show p+1≤p+8 by omega)) (site.line 1 (show 1<8 by decide)) r2
  have three:=captureAt (C:=C) (I:=I) (σ:=σ) (H:=U) (dst:=.terms) (a:=.reg (header T))
    (cap.down (show p+2≤p+8 by omega)) (site.line 2 (show 2<8 by decide))
  unfold WordRAM.FieldCPU.DonorScan.Deck.read at dim
  rw [dim] at three
  have cfg:Const A.env:=⟨ownEnv H .labels r1,ownEnv L .scale r2,room⟩
  have sh:=spanRoom r.en.legal r.en.reached
  have split:2*s.line.desk.vacant+2*(N/2-s.line.desk.vacant)=N:=by
    unfold N;unfold physical at *;omega
  obtain ⟨G,t,run,fee,copied,fr,aux,env⟩:=populate (C:=C) (I:=I) (σ:=σ) (D:=s.line.desk) (H:=A)
    (show Site prog b (p+3) FieldCPU.ContactSeed.CopyMap.setup from site.right) cfg (ownEnv U .terms r3) hi history
      r.rows (WordOrbit.Packed.high r.en.legal r.en.reached).2 split
  have pass:Cross.VaultPass H G N:=by
    refine ⟨fr,aux,?_⟩
    rintro i (rfl|rfl) <;>exact env _ (by decide) (by decide)
  obtain ⟨v,k⟩:=r.cache bank pass room (hi.down (by omega))
  have at₀:atPC σ H p=⟨σ,H⟩:=by
    rw [←pos]
    simp only [atPC,Ordinary.go,show idx b σ.pc.val=σ.pc from Fin.ext (idx_eq σ.pc.isLt)]
  rw [at₀] at one
  refine ⟨_,_,.more one (.more two (.more three run)),?_,v,k,?_,⟨saved.fixed,saved.data,saved.out,saved.low⟩,copied,?_⟩
  · unfold preFee;unfold N at *;omega
  · intro j mj i mi
    unfold Low32.Chrono.Record.Cell
    rw [pass.unseen room (j:=15) (by decide) (by decide)];exact routes j mj i mi
  exact ⟨fun j hj=>(pass.unseen room (j:=2) (by decide) (by decide) _ _).trans (history.left j hj),
    fun j hj=>(pass.unseen room (j:=2) (by decide) (by decide) _ _).trans (history.right j hj),history.bound⟩

#print axioms prepareCache
end WordRAM.Native.Consult.Track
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


open FieldCPU.ContactSeed.CopyMap (History setup populate)
open WordBootGate (save)
open WordRAM.FieldCPU.DonorScan.Deck (Site read)

theorem returnCached (r : FrameIn a.tab inp sc (contactAt c).x name S X H n top Q V M D₀ m K)
    (weights : Ix b → Word b) (site : Station a b q exit front (rest++preface a.tab) prog)
    (prefixCode:rest=bridge a.tab front q++back)
    (history:History H.main (contactAt c).x.book (physical inp.n))
    (routes:Low32.Chrono.Record.Data H.main (physical inp.n) (contactAt c).x)
    (size : xs.length < 2^d)
    (mem : LoadedTree X b f base m (grow d 0 xs))
    (headers : ∀ z∈xs, AliasHeader b n X (contactAt c).x.line name (owner z) z.1)
    (entries : ListOK (Listing r.en X .plus o xs owner dec (highRows inp) (highWidth inp) M V name b n m)
      X n l ((contactAt c).x.line.desk.domain .plus))
    (cur : X.ix 27=l) (pos : σ.pc.val=(landing a.tab front q rest).length)
    (bank : Banks H m (highRows inp) (highWidth inp) K 16 M V)
    (saved : Display C x X σ n)
    (start : Start prog inp (pack x X ((landing a.tab front q (rest++preface a.tab)).length+140)) n)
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
    ∃(B : File b) (Y : Ctrl F P) (i j t k₀ : Nat) (L₀ : Nat→Nat→Int),
      Run C (env C inp weights) prog ⟨σ,H⟩ (.step (state C B (jump Y R.length))) (k₀+(i+j+t)) ∧ k₀≤preFee inp.n ∧
      i≤spent a (contactAt c).x inp d+(allowance inp m+350000*(grand inp*grand inp*highWidth inp))+Signals.cap c ∧
      j≤Flag.charge a.tab c ∧ t≤rebaseFee a.tab inp.n+11 ∧
      Start prog inp (jump Y R.length) (fuel+8484*inp.n+154+Flag.charge a.tab c+rebaseFee a.tab inp.n) ∧
      PortClip.Live a.tab inp (FiveStore.initial (src c).front.desk.shelf.M) Y ∧
      HighAt a.tab inp Y ∧ X.ix (header a.tab+1)+physical inp.n*physical inp.n≤Y.index (header a.tab+1) ∧
      Pocket a.tab c Y B name L₀ (highRows inp) (highWidth inp) K ∧
      (∀i<physical inp.n,get B.main .gram 7 (physical inp.n+1) i=((src c).ledger.copied (src c).front.desk.vacant i:Int)+1) ∧
      (∃A₀:File b, Low32.Chrono.Index A₀.main (physical inp.n) (src c).ledger ∧
        History A₀.main (src c).ledger (physical inp.n) ∧
        ∀i j,get B.main .gram 7 i j=get A₀.main .gram 7 i j):=by
  intro fuel R
  let P₀:=landing a.tab front q rest
  have len:(landing a.tab front q (rest++preface a.tab)).length=P₀.length+8:=by
    simp only [P₀,landing,List.length_append,preface_length,Nat.add_assoc]
  have preCap:Small b (P₀.length+8):=by
    have h:=start.moves.1
    change (landing a.tab front q (rest++preface a.tab)).length+140≤n at h
    rw [len] at h
    exact space.down (by unfold goalBound;omega)
  have loc:Site prog b P₀.length (preface a.tab):=by
    obtain ⟨post,word⟩:=site.relay
    have eq:prog=P₀++preface a.tab++post:=by
      rw [word,visitEq]
      simp only [P₀,landing,List.append_assoc]
    refine ⟨preCap,fun i ti=>?_⟩
    rw [eq]
    exact WordBootCell.embedded _ _ _ _ ti
  have hi:Small b (physical inp.n+1):=cap.down (by unfold Seal.slot;omega)
  have dim:read σ (header a.tab)=physical inp.n:=
    (saved.fixed _ head (.inr (.inr (StencilQuiet.low a.tab)))).trans buf.live.dim
  obtain ⟨G,k₀,setupRun,price,r',bank',routes',saved',copies,past⟩:=
    prepareCache (C:=C) (I:=env C inp weights) r loc pos history bank routes saved room dim hi
  have pre₁:rest++preface a.tab=bridge a.tab front q++(back++preface a.tab):=by
    rw [prefixCode,List.append_assoc]
  have pos₁:(go σ (P₀.length+8)).pc.val=(landing a.tab front q (rest++preface a.tab)).length:=by
    rw [len];exact idx_eq preCap
  obtain ⟨B,Y,i,j,t,L₀,run,fee,h₁,h₂,st,live,high,hh,pocket,seven⟩:=
    returnRebased r' weights site pre₁ routes' size mem headers entries cur pos₁ bank' saved' start
      space buf head room cap space₁ head₁ busy input room₁ baseHigh safe
  refine ⟨B,Y,i,j,t,k₀,L₀,setupRun.append run,price,fee,h₁,h₂,st,live,high,hh,pocket,?_,G,r'.bank.mask,past,seven⟩
  intro i hi'
  rw [seven];exact copies _ hi'

#print axioms returnCached
end WordRAM.Native.Consult.Track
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


open FieldCPU.ContactSeed.CopyMap (History setup populate)
open WordBootGate (save)
open WordRAM.FieldCPU.DonorScan.Deck (Site read)

def beforeCards (T:TensorBlocks.Table) (front : List Code) (q:Nat):List Code :=
  let R:=returnEnd T front q
  bridge T front q++(Flag.Layout.feed T R.length ++ Flag.Layout.pump T (R.length+204))
theorem cardsShape (T:TensorBlocks.Table) (front back:List Code) (q:Nat):
    landing T front q (beforeCards T front q++back)=Flag.Layout.landed T (returnEnd T front q)++back:=by
  simp only [beforeCards,List.append_assoc]
  rw [bridgeShape]
  simp only [Flag.Layout.landed,Flag.Layout.deposit,List.append_assoc]
theorem returnBuilt (r : FrameIn a.tab inp sc (contactAt c).x name S X H n top Q V M D₀ m K)
    (weights : Ix b → Word b) (site : Station a b q exit front (rest++preface a.tab) prog)
    (prefixCode:rest=beforeCards a.tab front q++back)
    (next:WordRelative.Source.Reach a.tab sc inp (after c))
    (history:History H.main (contactAt c).x.book (physical inp.n))
    (routes:Low32.Chrono.Record.Data H.main (physical inp.n) (contactAt c).x)
    (size : xs.length < 2^d)
    (mem : LoadedTree X b f base m (grow d 0 xs))
    (headers : ∀ z∈xs, AliasHeader b n X (contactAt c).x.line name (owner z) z.1)
    (entries : ListOK (Listing r.en X .plus o xs owner dec (highRows inp) (highWidth inp) M V name b n m)
      X n l ((contactAt c).x.line.desk.domain .plus))
    (cur : X.ix 27=l) (pos : σ.pc.val=(landing a.tab front q rest).length)
    (bank : Banks H m (highRows inp) (highWidth inp) K 16 M V)
    (saved : Display C x X σ n)
    (start : Start prog inp (pack x X ((landing a.tab front q (rest++preface a.tab)).length+140)) n)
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

    let R:=Flag.Layout.landed a.tab (returnEnd a.tab front q)
    ∃(B : File b) (Y : Ctrl F P) (i j t k₀ k₁ : Nat) (L₀ : Nat→Nat→Int),
      Run C (env C inp weights) prog ⟨σ,H⟩ (.step (state C B (jump Y R.length))) (k₀+(i+j+t)+k₁) ∧ k₀≤preFee inp.n ∧ k₁≤2*Flag.Layout.allowance a.tab inp.n ∧
      i≤spent a (contactAt c).x inp d+(allowance inp m+350000*(grand inp*grand inp*highWidth inp))+Signals.cap c ∧
      j≤Flag.charge a.tab c ∧ t≤rebaseFee a.tab inp.n+11 ∧
      Start prog inp (jump Y R.length) (fuel+8484*inp.n+154+Flag.charge a.tab c+rebaseFee a.tab inp.n+k₁) ∧
      PortClip.Live a.tab inp (FiveStore.initial (src c).front.desk.shelf.M) Y ∧
      HighAt a.tab inp Y ∧ X.ix (header a.tab+1)+physical inp.n*physical inp.n≤Y.index (header a.tab+1) ∧
      Pocket a.tab c Y B name L₀ (highRows inp) (highWidth inp) K ∧
      Plan B.env c ∧ atReg B.env .terms (physical inp.n) ∧
      Flag.Layout.Loaded a.tab c Y ∧ Flag.Layout.Point Y.index a.tab c ∧
      (∀i<physical inp.n,get B.main .gram 7 (physical inp.n+1) i=((src c).ledger.copied (src c).front.desk.vacant i:Int)+1) ∧
      (∃A₀:File b, Low32.Chrono.Index A₀.main (physical inp.n) (src c).ledger ∧
        History A₀.main (src c).ledger (physical inp.n) ∧
        ∀i j,get B.main .gram 7 i j=get A₀.main .gram 7 i j):=by
  intro fuel R
  let D:=returnEnd a.tab front q
  let E:=Flag.Layout.feed a.tab D.length ++ Flag.Layout.pump a.tab (D.length+204)
  have pre₁:rest=bridge a.tab front q++(E++back):=by
    rw [prefixCode];simp only [beforeCards,D,E,List.append_assoc]
  obtain ⟨G,Z,i,j,t,k₀,L₀,run,fee,h₁,h₂,h₃,st,live,high,hh,pocket,seven,old⟩:=
    returnCached r weights site pre₁ history routes size mem headers entries cur pos bank saved start
      space buf head room cap space₁ head₁ busy input room₁ baseHigh safe
  obtain ⟨post,here⟩:=site.relay
  have code:prog=R++(back++(preface a.tab++post)):=by
    rw [here,visitEq,prefixCode]
    simpa only [landing,List.append_assoc] using
      (congrArg (·++(preface a.tab++post)) (cardsShape a.tab front back q))
  have h:D.length+253≤n:=by
    have v:=start.moves.1
    change (landing a.tab front q (rest++preface a.tab)).length+140≤n at v
    rw [prefixCode,List.append_assoc,cardsShape,List.length_append,Flag.Layout.landedLen] at v
    unfold D;omega
  have len:D.length+253≤fuel+8484*inp.n+154+Flag.charge a.tab c+rebaseFee a.tab inp.n:=by
    unfold fuel FieldCPU.Gift.Restore.ceiling goalBound;omega
  rw [code] at st
  obtain ⟨Y,B,k₁,run',bound,st',live',high',pocket',main,_,plan,terms,loaded,point,off,_,_⟩:=
    Flag.Layout.landing (codec:=C) (I:=env C inp weights) (front:=D) (back:=back++(preface a.tab++post))
      r.en.legal r.en.reached next pocket live high st len space₁
  change Run _ _ (R++(back++(preface a.tab++post))) _ _ _ at run'
  change Start (R++(back++(preface a.tab++post))) _ _ _ at st'
  rw [←code] at run' st'
  refine ⟨B,Y,i,j,t,k₀,k₁,L₀,run.append run',fee,bound,h₁,h₂,h₃,st',live',high',?_,pocket',
    plan,terms,loaded,point,?_,?_⟩
  · have high₀:Arena.pinned a.tab (physical inp.n) (directory a.tab inp.n) (PortChart.tape Z) (header a.tab+1):=by
      have d:header a.tab+1<directory a.tab inp.n:=by unfold directory;omega
      exact .inr (.inr (.inl ⟨by omega,by omega⟩))
    have x:=Flag.Layout.pinnedSafe r.en.legal next high high₀
    rw [off _ x.1 x.2];exact hh
  · rw [main];exact seven
  rw [main];exact old
#print axioms returnBuilt
end WordRAM.Native.Consult.Track
