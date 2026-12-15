import WordSpotChoice
import WordSpotDeckGate
import WordHighRooted
import WordGiftPosted




namespace WordAudit.Clock.Agenda.Send
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
open Cycle (loc)
open Lean.Grind ParityCode FieldCPU ForestLine.Executable PortChart.Exit PortChart.Exit.RoundState.Rotor
open PortController (grand)
open StencilPort (header)
open Pane (address)
open Shelf (height cells lbuf rbuf)
open WordClockMin (task)
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Vacant)
open Alarm (ReadyClock)
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {D N p n b f pc g h z i j k m R w K:Nat} {x:Sheet F P} {u:ParityCode.Input F P} {sc:Scalars P}
  {C:Codec F f} {I:InputROM b f} {prog:List Code} {σ τ υ δ:State b f} {H:File b}
  {name:Nat→Nat} {tab:TensorBlocks.Table}


open Low32
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (LowNext capped)
variable {t:Slots} {B:File b} {γ:State b f}

open RollCode (Tape pack)
open Spot (Cabinet Receivers kind high)
open Arena (liftTape)
variable {X:RollCode.Tape F} {control:Ctrl F P} {A:Virtual.Feed.Map}

open StencilRelink (Buffer)
open Virtual.Feed (Quoted rows)
open Consult.Track.Live (Panel)
open WordAudit.Clock.Agenda (shift)
variable {dec:Coord→Option Nat} {V:Store} {M:Nat→Int} {L U:Nat→Nat} {S:FiveStore.Store F}
  {stage w:Nat} {β:State b f}

open Consult.Track.Flow.Grow (Posted)
open StencilStartup (directory)
open PortBill (physical)
open FieldCPU.Gift.Restore (highWidth highRows)
variable {top:Nat} {Q:WordRAM.Native.Consult.Roster.Slots} {D₀:Nat→Nat}

open Consult.Track (Roots Pointers)
open Consult (Display Stops)
open RollKernel (Recipe)
open FiveBound
open WordAudit.Clock.Agenda (population)
variable {recipe:Recipe .rect (2*k) (4*k+1)} {weights:Ix b→Word b}
  {ret out hit exit d:Nat} {lane:Bool} {Z:RollCode.Tape F} {stock:File b}

open Consult.Track.Flow.Grow (History digits)
open Consult.Cross (Weak)
open Chrono Chrono.Tint
open Bias.Pay.Cycle (Rooted)
open WordOrbit.Address (axes)
variable {meet rise quiet mid:Nat} {J Y:File b}

def surviving (D N i:Nat):Prop:= 49≤i ∧ (i<D+42*N ∨ (D+60*N≤i ∧ i<D+80*N))

structure Remaining (tab:TensorBlocks.Table) (u:ParityCode.Input F P) (sc:Scalars P) (x:Sheet F P)
    (name:Nat→Nat) (S:FiveStore.Store F) (X:RollCode.Tape F) (B:File b)
    (limit top:Nat) (Q:Consult.Roster.Slots) (V:Store) (M:Nat→Int) (D₀:Nat→Nat) (m K:Nat)
    (L U:Nat→Nat) : Prop where
  post:Weak tab u sc x name S X B limit top Q V M D₀ m K
  flags:Consult.Track.Flow.Flags B.main (physical u.n) x.line.desk
  active:Present B.main (physical u.n) (axes x)
  mark:Chrono.Tint.Marker.Stored B.main x.line
  hist:History B sc u x V M m Q.origin
  decoded:∀i∈axes x,Decode.Data B.main x.line name i
  rooted:Rooted tab sc u x V M m B
  prices:Panel B V M m (highRows u) (highWidth u) K L U
    (rows (shift (directory tab u.n) (physical u.n)) (physical u.n))

theorem remain (a:Posted tab u sc x name S X H n top Q V M D₀ m K L U A)
    (root:Rooted tab sc u x V M m H) (le:n≤stage) (sm:Small b stage)
    (gr:J.main .gram=H.main .gram)
    (price:Panel J V M m (highRows u) (highWidth u) K L U
      (rows (shift (directory tab u.n) (physical u.n)) (physical u.n)))
    (keep:∀i,surviving (directory tab u.n) (physical u.n) i→Z.ix i=X.ix i):
    Remaining tab u sc x name S Z J stage top Q V M D₀ m K L U:=by
  let D:=directory tab u.n
  let N:=physical u.n
  have ht:49≤header tab:=by unfold header RollRowRoute.fence RollRowRoute.bank RollRoute.base;omega
  have low:header tab+5≤D:=by unfold D directory;omega
  have r:=a.post
  obtain ⟨ready,_,_,_,_,act⟩:=r.en.reached.authorized
  have names (i : Nat) (mi : i∈x.line.desk.shelf.axes) :=
    Nat.lt_of_lt_of_le (r.model.lt _ mi) r.small
  have dims:=WordAudit.sizes r.en.legal
  have len : x.line.desk.shelf.axes.length≤N:=by
    have sz : x.line.desk.shelf.axes.length≤6*grand u:=(ready.state.bounded act).2
    unfold N;omega
  have bounds:=WordOrbit.Packed.high r.en.legal r.en.reached
  have d:=WordContactView.directory (Y:=Z) r.dir names bounds.2 len
    (fun i l m=>keep i (by unfold surviving;omega))
  have eq (p i j):get J.main .gram p i j=get H.main .gram p i j:=by unfold WordRAM.get;rw [gr]
  refine ⟨?_,Consult.Track.Flow.Grow.preserveFlags a.flags (fun _ _ _ _=>eq ..),
    fun _ hi=>(eq ..).trans (a.active _ hi),fun _ hi=>(eq ..).trans (a.mark _ hi),
    a.hist.move a.loaded.1.space (fun _ _ _ _ _=>eq ..),?_,root.carry (fun _ _ _=>eq ..),price⟩
  · have z:=r.archive
    refine ⟨r.en,Gift.Restore.raiseDir (T:=tab) (u:=u) (s:=x) d le sm,r.model,r.small,
      ⟨(keep _ ?_).trans z.1,(keep _ ?_).trans z.2⟩,
      ?_,r.bank.banks price.tags.store gr,?_,⟨?_,?_,r.live.room⟩⟩
    · unfold Seal.slot surviving;omega
    · unfold Seal.slot surviving;omega
    · rw [keep _ (by unfold surviving;omega)];exact r.narrow
    · intro i mi;unfold WordRAM.get;rw [gr];exact r.rows i mi
    · intro i mi;unfold WordRAM.get;rw [gr];exact r.live.toTable i mi
    intro i mi;unfold Chrono.Relay.parent Chrono.Relay.key WordRAM.get;rw [gr];exact r.live.valid i mi
  intro i mi
  have t:=a.decoded _ mi
  exact ⟨(eq ..).trans t.inv,(eq ..).trans t.fwd,(eq ..).trans t.row⟩

#print axioms remain
end WordAudit.Clock.Agenda.Send





namespace WordAudit.Clock.Agenda.Send
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
open Cycle (loc)
open Lean.Grind ParityCode FieldCPU ForestLine.Executable PortChart.Exit PortChart.Exit.RoundState.Rotor
open PortController (grand)
open StencilPort (header)
open Pane (address)
open Shelf (height cells lbuf rbuf)
open WordClockMin (task)
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Vacant)
open Alarm (ReadyClock)
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {D N p n b f pc g h z i j k m R w K:Nat} {x:Sheet F P} {u:ParityCode.Input F P} {sc:Scalars P}
  {C:Codec F f} {I:InputROM b f} {prog:List Code} {σ τ υ δ:State b f} {H:File b}
  {name:Nat→Nat} {tab:TensorBlocks.Table}


open Low32
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (LowNext capped)
variable {t:Slots} {B:File b} {γ:State b f}

open RollCode (Tape pack)
open Spot (Cabinet Receivers kind high)
open Arena (liftTape)
variable {X:RollCode.Tape F} {control:Ctrl F P} {A:Virtual.Feed.Map}

open StencilRelink (Buffer)
open Virtual.Feed (Quoted rows)
open Consult.Track.Live (Panel)
open WordAudit.Clock.Agenda (shift)
variable {dec:Coord→Option Nat} {V:Store} {M:Nat→Int} {L U:Nat→Nat} {S:FiveStore.Store F}
  {stage w:Nat} {β:State b f}

open Consult.Track.Flow.Grow (Posted)
open StencilStartup (directory)
open PortBill (physical)
open FieldCPU.Gift.Restore (highWidth highRows)
variable {top:Nat} {Q:WordRAM.Native.Consult.Roster.Slots} {D₀:Nat→Nat}

open Consult.Track (Roots Pointers)
open Consult (Display Stops)
open RollKernel (Recipe)
open FiveBound
open WordAudit.Clock.Agenda (population)
variable {recipe:Recipe .rect (2*k) (4*k+1)} {weights:Ix b→Word b}
  {ret out hit exit d:Nat} {lane:Bool} {Z:RollCode.Tape F} {stock:File b}

open Consult.Track.Flow.Grow (History digits)
open Consult.Cross (Weak)
open Chrono Chrono.Tint
open Bias.Pay.Cycle (Rooted)
open WordOrbit.Address (axes)
variable {meet rise quiet mid:Nat} {J Y:File b}

open Spot.Tariff (per)
def tripMax (recipe:Recipe .rect (2*k) (4*k+1)) (u:ParityCode.Input F P) (x:Sheet F P):=
  gateFee x (physical u.n) (highRows u) (highWidth u) (grand u)+slack recipe u x (height (grand u))

def tripFee (recipe:Recipe .rect (2*k) (4*k+1)) (u:ParityCode.Input F P) (x:Sheet F P):=
  per recipe u x + loadTotal (physical u.n)+12

theorem tripCost (recipe:Recipe .rect (2*k) (4*k+1)) (u:ParityCode.Input F P) (x:Sheet F P):
    gateFee x (physical u.n) (highRows u) (highWidth u) (grand u)+
    playFee recipe u x (height (grand u)) (highRows u) (highWidth u)≤tripFee recipe u x:=by
  have h:=billed x (physical u.n) (highRows u) (highWidth u) (grand u)
  unfold gateFee tripFee per playFee Spot.fee Spot.Tariff.builder Spot.Tariff.scan
  simp only [kind,ite_true,Bool.false_eq_true,ite_false,highRows,highWidth] at *
  omega

theorem round (posted₀:Posted recipe.tab u sc x name S X H n top Q V M D₀ m K L U A)
    (root:Rooted recipe.tab sc u x V M m H) (weights:Ix b→Word b)
    (d₀:Display C control X σ n)
    (bf:Buffer recipe.tab S (physical u.n) (FiveBound.width u.n) (directory recipe.tab u.n) X)
    (start:Start prog u (pack control X (gatePc recipe.tab pc)) n)
    (hi:directory recipe.tab u.n+120*physical u.n≤X.ix (header recipe.tab+1))
    (atlas:Shelf.Atlas σ (directory recipe.tab u.n) (physical u.n) (grand u))
    (set₁:index σ 17=directory recipe.tab u.n+11*physical u.n) (set₂:index σ 19=physical u.n)
    (set₃:index σ 20=shift (directory recipe.tab u.n) (physical u.n))
    (pos:σ.pc.val=pc)
    (site:GateAt recipe.tab b pc prog)
    (plus:ProbeAt recipe true b (gatePc recipe.tab pc) meet mid prog n)
    (idle:ProbeAt recipe false b mid rise quiet prog n)
    (room:Small b (n+tripMax recipe u x)):
    let D:=directory recipe.tab u.n
    let N:=physical u.n
    let dest:=actionPc x meet rise quiet
    ∃J Z j z,Run C (env C u weights) prog ⟨σ,H⟩
        (.step (FieldCPU.state C J (pack control Z dest))) j ∧ j≤tripFee recipe u x ∧
      n≤z ∧ z≤n+tripMax recipe u x ∧
      Buffer recipe.tab S N (FiveBound.width u.n) D Z ∧
      (∀i,surviving D N i→Z.ix i=X.ix i) ∧ D+120*N≤Z.ix (header recipe.tab+1) ∧
      Start prog u (pack control Z dest) z ∧ J.main .gram=H.main .gram ∧
      Roots J x name Z z (selected x) ∧
      Shelf.Atlas (lower b C (pack control Z dest)) D N (grand u) ∧
      Remaining recipe.tab u sc x name S Z J z top Q V M D₀ m K L U:=by
  let D:=directory recipe.tab u.n
  let N:=physical u.n
  let dest:=actionPc x meet rise quiet
  let w:=slack recipe u x (height (grand u))
  have sm:Small b n:=room.down (by omega)
  obtain ⟨ad,a,shown,ready,pr⟩:=posted posted₀ d₀ bf bf.live.dim start hi sm atlas set₁ set₂ set₃
  have siteLow:=ad.low
  have ht:49≤header recipe.tab:=by unfold header RollRowRoute.fence RollRowRoute.bank RollRoute.base;omega
  have width:=ad.small
  unfold tripMax at room
  obtain ⟨δ,B,G,i,t,le,_,clean,st,washed,bank,at₁,low,pre,mem,ok,cab⟩:=
    gate (I:=env C u weights) site ready ad posted₀.quoted pr pos a shown start bf hi (room.down (by omega))
  have size:(population x).length<2^height (grand u):=by
    have len:=ad.len
    have pop:(population x).length≤(task x).xs.length:=by
      rw [(Spot.sorted x).exactList.length_eq];exact List.length_filter_le _ _
    exact Nat.lt_of_le_of_lt (pop.trans len) (Shelf.small _ atlas.okay).1
  have model:WordField.Model x.line A.name top S:=by rw [posted₀.names];exact posted₀.post.model
  have valid:Small b (n+i+w):=room.down (by unfold w; omega)
  obtain ⟨J,Z,j,v,c,prices,buf,keep,up,beg,g,roots⟩:=
    priority (C:=C) posted₀.post.en weights (plus.grow (Nat.le_add_right _ _))
      (idle.grow (Nat.le_add_right _ _)) size model posted₀.post.small posted₀.quoted bank cab pre valid mem
      (Nat.le_trans (Nat.le_add_right _ 5) ad.low) ok
  have joined:Run C (env C u weights) prog ⟨σ,H⟩ (.step (FieldCPU.state C J (pack control Z dest))) (i+j):=by
    apply t.append
    change Run _ _ _ ⟨lower b C (pack control (liftTape X δ) (gatePc recipe.tab pc)),G⟩ _ _ at v
    rw [low] at v
    exact v
  have eq(i) (h:surviving D N i):Z.ix i=X.ix i:=by
    unfold surviving D N at h
    have si:=width.down (show i≤directory recipe.tab u.n+120*physical u.n by omega)
    rw [keep _ (by unfold high;omega),tapeWord _ _ si,clean.ix _ si (by unfold persistent;omega)]
    exact d₀.fixed _ si (.inr (.inr (by omega)))
  have gr:J.main .gram=H.main .gram:=by
    rw [g,←st.main]
    funext i j k
    exact washed.clean.bank false .gram i j k (by simp [Scratch.Reserved])
  have at₂:Shelf.Atlas (lower b C (pack control Z dest)) D N (grand u):=by
    apply at₁.keep
    intro i l h
    have :=Shelf.small _ atlas.okay
    have :=atlas.small
    unfold Shelf.links at h
    unfold Shelf.cells at l h
    have si:=width.down (show i≤directory recipe.tab u.n+120*physical u.n by omega)
    rw [(Spot.lowered C beg valid dest).fixed _ si (.inr (.inr (by omega))),
      keep _ (by unfold high;omega),tapeWord _ _ si]
  rw [posted₀.names] at roots
  exact ⟨J,Z,i+j,n+i+w,joined,Nat.le_trans (Nat.add_le_add le c) (tripCost recipe u x),by omega,
    by unfold tripMax w;omega,buf,eq,up,beg,gr,roots,at₂,remain posted₀ root (by omega) valid gr prices eq⟩

#print axioms tripCost
#print axioms round
end WordAudit.Clock.Agenda.Send
