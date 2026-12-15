import WordAuditCall
import WordAuditReturn
import WordAuditWatch
/-! The caller supplies a live-axis directory, not the chosen set or the answer. -/
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open ParityPriceRead (Enc)
open WordRAM
open WordGram (Terms combination)
variable {m k j i r w b v:Nat} {mem:Mem b} {ρ:Env b}

namespace Foreign.Weave
open WordAudit.Foreign.Select (Resident)
open WordAudit.Foreign.Merge
open WordRAM.Native WordRAM.Ordinary
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:ParityPrice.Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}


open WordOrbit.Address (axes)

open WordAudit.Anchor (Pinned matrix bid)
open WordOrbit.Raw (LowBank)
open PortChart.Exit.Doorway (Sites)
open FiveIndexCost (depth)
variable {buf:Nat→Nat→Int} {Y:File b} {cursor p miss front:Nat}


open WordRAM.FieldCPU (Driver Start env)
open WordRAM.FieldCPU.Arena (Shown)
open WordRAM.FieldCPU.Portal (Holes dest)
open WordRAM.FieldCPU.Portal.Loop (Armed enter returned Doors)
open WordRAM.FieldCPU.Joined (Exits)
open StencilRelink (Buffer)
open RollCode (Tape pack)
variable {X:Tape F} {ctrl:Ctrl F P} {seed:Nat} {out:Exits}
   {recipe:RollKernel.Recipe .rect (2*seed) (4*seed+1)} {S:FiveStore.Store F}
   {N W ptr:Nat} {weights : Ix b→Word b}
   {es : List (FiveStore.Op F)} {bills reads host : Nat} {post : Machine b f→Prop}


open WordRAM.Native.Pane (Directory address order)
open RollCode (Tape)
variable {R B A:Nat}
theorem retainedCarry {bill:Bill} {t:WordAudit.Tick F P}
    (track:Tracked u x D) (paid:Debit a D y E bill) (issue:Issued u x bill D E t)
    (mj:j∈t.children) (L:Doors b pc out prog) (atPc:σ.pc.val=pc+2)
    (finish:Small b out.found) (absent:Small b out.absent)
    (pre:Start prog u (pack ctrl X (pc+2)) n)
    (shown:Shown C ctrl recipe.tab N ptr X σ n)
    (buffer:Buffer recipe.tab S N W ptr X)
    (holes:Holes recipe.tab N ptr X p q (2^depth (6*grand u)))
    (bank:LowBank sc (grand u) z.book buf) (pin:Pinned z x name top)
    (orig:Ready sc u z)
    (park:Stowed σ cursor base p q (depth (6*grand u)) (2^depth (6*grand u)))
    (deck:Corridor σ name (axes x))
    (parent:index σ 14=g) (scale:index σ 15=grand u)
    (resident:∀k δ,t.key=some (k,δ)→Resident sc u z x buf k j H name mapping c g top r w ∧
      index σ 16=name (Notify.entry x k))
    (tail:∀k δ,t.key=some (k,δ)→∀ (υ : State b f) (Y : File b),Watch.kept H Y→
      υ.pc.val=dest out (response u x j k t name)→
      (∀ i,response u x j k t name=some i→index υ 20=i)→
      (∀i,Small b i→(14≤i ∧ i≤16 ∨ 26<i)→i<p→i<q→index υ i=index σ i)→
      Shown C ctrl recipe.tab N ptr X υ (n+due (grand u) r w)→
      Driver recipe C u weights prog post S es bills ⟨υ,Y⟩ reads host) :
    Driver recipe C u weights prog post S es bills ⟨σ,H⟩ reads (due (grand u) r w+host) := by
  obtain ⟨ρ,push,pos,saved⟩:=enter (C:=C) (I:=env C u weights) (H:=H) L atPc
  have shape:=park.wake saved
  have axesDeck:=deck.opened saved
  obtain ⟨k,δ,key,execute⟩:=Template.certified (C:=C) (I:=env C u weights) (H:=H)
    (mapping:=mapping) (c:=c) (r:=r) (w:=w) track paid issue mj L.process pos
    (L.hit.cap.down (Nat.le_add_right _ _)) (L.miss.cap.down (Nat.le_add_right _ _))
    axesDeck bank pin orig
    ((saved.keep 14 (L.low.down (by decide)) (by decide) (by decide) (by decide) (by decide)).trans parent)
    ((saved.keep 15 (L.low.down (by decide)) (by decide) (by decide) (by decide) (by decide)).trans scale) shape
  obtain ⟨loaded,entry⟩:=resident k δ key
  obtain ⟨τ,Y,cost,run,ans,frame,valid,file,le⟩:=execute loaded
    ((saved.keep 16 (L.low.down (by decide)) (by decide) (by decide) (by decide) (by decide)).trans entry)
  obtain ⟨υ,path,pc',result,ok,back⟩:=returned L finish absent pre shown buffer holes push saved run ans frame
  have credit : 6+cost+5≤due (grand u) r w := by unfold due;omega
  refine Driver.pad (Nat.le_refl reads) (Nat.add_le_add_right credit host)
    (.host path (tail k δ key υ Y file pc' result ?_ ?_))
  · intro i si hi lt rt
    exact (back i si (by omega)).trans ((frame.keep i si (by omega) (.inl lt) (.inl rt)).trans
      (saved.keep i si (by omega) (by omega) (by omega) (by omega)))
  exact ⟨ok.keep,ok.data,ok.out,fun i h=>Nat.le_trans (ok.low i h) (Nat.add_le_add_left credit n)⟩

open WordRAM.FieldCPU.Arena (Low bound pinned)
open StencilPort (header)

theorem stableCarry {bill:Bill} {t:WordAudit.Tick F P}
    (track:Tracked u x D) (paid:Debit a D y E bill) (issue:Issued u x bill D E t)
    (mj:j∈t.children) (L:Doors b pc out prog) (location:Lines b start (dock start pc) prog) (atPc:σ.pc.val=start)
    (finish:Small b out.found) (absent:Small b out.absent)
    (pre:Start prog u (pack ctrl X (pc+2)) n)
    (shown:Shown C ctrl recipe.tab N ptr X σ n)
    (buffer:Buffer recipe.tab S N W ptr X)
    (holes:Holes recipe.tab N ptr X p q (2^depth (6*grand u)))
    (bank:LowBank sc (grand u) z.book buf) (pin:Pinned z x name top)
    (orig:Ready sc u z)
    (park:Stowed σ cursor base p q (depth (6*grand u)) (2^depth (6*grand u)))
    (dir:Pane.Directory b B ptr N X x.line name) (live:OnHeader σ X ptr N)
    (below:∀i∈axes x,name i<N) (length:(axes x).length≤N)
    (toLeft:ptr+16*N≤index σ 25)
    (clean:index σ 25+(axes x).length≤cursor ∧ index σ 25+(axes x).length≤base ∧
      index σ 25+(axes x).length≤p ∧ index σ 25+(axes x).length≤q)
    (srcAt:index σ 26=ptr+15*N) (count:index σ 24=(axes x).length)
    (sm:Small b (n+deckCost (axes x).length))
    (parent:index σ 14=g) (scale:index σ 15=grand u)
    (resident:∀k δ,t.key=some (k,δ)→Resident sc u z x buf k j H name mapping c g top r w ∧
      index σ 16=name (Notify.entry x k))
    (tail:∀k δ,t.key=some (k,δ)→∀ (υ : State b f) (Y : File b),Watch.kept H Y→
      υ.pc.val=dest out (response u x j k t name)→
      (∀ i,response u x j k t name=some i→index υ 20=i)→
      (∀i,Small b i→(14≤i ∧ i≤16 ∨ 26<i)→i<p→i<q→
        (i<index σ 25 ∨ index σ 25+(axes x).length≤i)→index υ i=index σ i)→
      Shown C ctrl recipe.tab N ptr X υ (n+deckCost (axes x).length+due (grand u) r w)→
      Driver recipe C u weights prog post S es bills ⟨υ,Y⟩ reads host) :
    Driver recipe C u weights prog post S es bills ⟨σ,H⟩ reads (deckCost (axes x).length+(due (grand u) r w+host)) := by

  unfold dock at location
  obtain ⟨copy,transfer⟩:=Notify.segments location
  rw [span] at transfer
  have cap:Capped (index σ) n:=by
    intro i
    have e:=shown.low _ (idx b i).isLt
    rw [index,show idx b (idx b i).val=idx b i from Fin.ext (idx_eq (idx b i).isLt)] at e
    exact e
  obtain ⟨τ,fee,path,pay,pc',deck,_,_,stored,_,keep,data,res⟩:=
    liveDeck (I:=env C u weights) (C:=C) (H:=H) dir live below length toLeft clean
      srcAt count park copy atPc cap (sm.down (by unfold deckCost;omega))
  let v:=go τ (pc+2)
  have hop:WordRAM.Native.Tick C (env C u weights) prog ⟨τ,H⟩ (.step ⟨v,H⟩) 1:=
    transfer.issue (i:=0) (op:=.jump (pc+2)) (show 0<1 by decide) pc' rfl rfl
  have route:=path.append (.one hop)
  have le:fee+1≤deckCost (axes x).length:=by unfold deckCost;omega
  have pre':Start prog u (pack ctrl X (pc+2)) (n+deckCost (axes x).length):=
    ⟨⟨Nat.le_trans pre.moves.1 (Nat.le_add_right _ _),fun i=>Nat.le_trans (pre.moves.2 i)
      (Nat.le_add_right _ _)⟩,Nat.le_trans pre.prog (Nat.le_add_right _ _),
      Nat.le_trans pre.rows (Nat.le_add_right _ _),Nat.le_trans pre.pairs (Nat.le_add_right _ _),
      Nat.le_trans pre.columns (Nat.le_add_right _ _)⟩
  have next:Shown C ctrl recipe.tab N ptr X v (n+deckCost (axes x).length):=by
    refine ⟨?_,data.trans shown.data,res.trans shown.out,?_⟩
    · intro i si pin
      refine Eq.trans ?_ (shown.keep i si pin)
      have low:=StencilQuiet.low recipe.tab
      have high:=holes.end₁
      have lower:=dir.lo
      have edge:=clean.2.2.1
      have endAt:index σ 25+(axes x).length≤X.ix (header recipe.tab+1):=
        Nat.le_trans edge (Nat.le_trans (Nat.le_add_right _ _) high)
      have first:26<index σ 25:=by omega
      have legal:i<7 ∨ i=9 ∨ 27≤i:=by
        rcases pin with h|h|⟨h,_⟩|h <;> omega
      have off:i<index σ 25 ∨ index σ 25+(axes x).length≤i:=by
        rcases pin with h|h|⟨_,h⟩|h <;> omega
      exact keep i si (by unfold Safe Quiet;omega) off
    intro i _
    have before:Low σ n:=by
      intro i
      have e:=shown.low _ i.isLt
      rw [index,show idx b i.val=i from Fin.ext (idx_eq i.isLt)] at e
      exact e
    exact Nat.le_trans (WordRAM.FieldCPU.Arena.bound before pre.prog route (idx b i)) (Nat.add_le_add_left le n)
  have retained (i:Nat)(a:14≤i)(z:i≤16):index v i=index σ i:=
    keep i (L.low.down (by omega)) (by unfold Safe Quiet;omega) (.inl (by have:=dir.lo;omega))
  have retain:Stowed v cursor base p q (depth (6*grand u)) (2^depth (6*grand u)):=
    stored.keep (fun _ _ _ _ _=>rfl)
  have deck':Corridor v name (axes x):=⟨deck.low,deck.stop,deck.left,deck.data⟩
  refine Driver.pad (Nat.le_refl reads) (Nat.add_le_add_right le _)
    (.host route (retainedCarry track paid issue mj L (idx_eq (L.push.cap.down (Nat.le_add_right _ _)))
      finish absent pre' next buffer holes bank pin orig retain deck'
      ((retained 14 (by decide) (by decide)).trans parent)
      ((retained 15 (by decide) (by decide)).trans scale)
      (mapping:=mapping) (c:=c) ?_ ?_))
  · intro k δ key
    obtain ⟨ok,entry⟩:=resident k δ key
    exact ⟨ok,(retained 16 (by decide) (by decide)).trans entry⟩
  intro k δ key z Y file pcDone answer stable done
  refine tail k δ key z Y file pcDone answer ?_ done
  intro i si hi l r off
  exact (stable i si hi l r).trans (keep i si (by unfold Safe Quiet;omega) off)



theorem vaultCarry {bill:Bill} {t:WordAudit.Tick F P}
    (track:Tracked u x D) (paid:Debit a D y E bill) (issue:Issued u x bill D E t)
    (mj:j∈t.children) (L:Doors b pc out prog) (location:Lines b start (hub start pc) prog) (atPc:σ.pc.val=start)
    (finish:Small b out.found) (absent:Small b out.absent)
    (pre:Start prog u (pack ctrl X (pc+2)) n)
    (shown:Shown C ctrl recipe.tab N ptr X σ n)
    (buffer:Buffer recipe.tab S N W ptr X)
    (holes:Holes recipe.tab N ptr X p q (2^depth (6*grand u)))
    (bank:LowBank sc (grand u) z.book buf) (pin:Pinned z x name top)
    (orig:Ready sc u z)
    (park:Vault σ cursor base p q (depth (6*grand u)) (2^depth (6*grand u)))
    (dir:Pane.Directory b B ptr N X x.line name) (live:OnHeader σ X ptr N)
    (below:∀i∈axes x,name i<N) (length:(axes x).length≤N)
    (toLeft:ptr+16*N≤index σ 25)
    (clean:index σ 25+(axes x).length≤cursor)
    (atVault:index σ 10=cursor+7)
    (srcAt:index σ 26=ptr+15*N) (count:index σ 24=(axes x).length)
    (sm:Small b (n+15+deckCost (axes x).length))
    (parent:index σ 14=g) (scale:index σ 15=grand u)
    (resident:∀k δ,t.key=some (k,δ)→Resident sc u z x buf k j H name mapping c g top r w ∧
      index σ 16=name (Notify.entry x k))
    (tail:∀k δ,t.key=some (k,δ)→∀ (υ : State b f) (Y : File b),Watch.kept H Y→
      υ.pc.val=dest out (response u x j k t name)→
      (∀ i,response u x j k t name=some i→index υ 20=i)→
      (∀i,Small b i→(14≤i ∧ i≤16 ∨ 26<i)→i<cursor→
        (i<index σ 25 ∨ index σ 25+(axes x).length≤i)→index υ i=index σ i)→
      Vault υ cursor base p q (depth (6*grand u)) (2^depth (6*grand u))→
      OnHeader υ X ptr N→
      Shown C ctrl recipe.tab N ptr X υ (n+15+deckCost (axes x).length+due (grand u) r w)→
      Driver recipe C u weights prog post S es bills ⟨υ,Y⟩ reads host) :
    Driver recipe C u weights prog post S es bills ⟨σ,H⟩ reads (15+(deckCost (axes x).length+(due (grand u) r w+host))) := by


  unfold hub at location
  obtain ⟨head,body⟩:=Notify.segments location
  rw [span] at body
  have cap:Capped (index σ) n:=by
    intro i
    have e:=shown.low _ (idx b i).isLt
    rw [index,show idx b (idx b i).val=idx b i from Fin.ext (idx_eq (idx b i).isLt)] at e
    exact e
  obtain ⟨τ,fee,run,price,pos,stow,off,data,res⟩:=
    park.unlock (C:=C) (I:=env C u weights) (H:=H) atVault head atPc cap (sm.down (by omega))
  have pre':Start prog u (pack ctrl X (pc+2)) (n+15):=
    ⟨⟨Nat.le_trans pre.moves.1 (by omega),fun i=>Nat.le_trans (pre.moves.2 i)
      (by omega)⟩,Nat.le_trans pre.prog (by omega),
      Nat.le_trans pre.rows (by omega),Nat.le_trans pre.pairs (by omega),
      Nat.le_trans pre.columns (by omega)⟩
  have ptrLo:=dir.lo
  have aLeft:=park.2.1
  have pLeft:=park.2.2.1
  have qLeft:=park.2.2.2.1
  have next:Shown C ctrl recipe.tab N ptr X τ (n+15):=by
    refine ⟨?_,data.trans shown.data,res.trans shown.out,?_⟩
    · intro i si pin
      refine Eq.trans ?_ (shown.keep i si pin)
      have min:=StencilQuiet.low recipe.tab
      have high:=holes.end₁
      have floor:26<p:=by omega
      have last:26<X.ix (header recipe.tab+1):=Nat.lt_of_lt_of_le floor
        (Nat.le_trans (Nat.le_add_right _ _) high)
      rcases pin with hl|he|⟨hm,_⟩|hh
      · exact off i si (.inl hl)
      · exact off i si (.inr (.inl he))
      · exact off i si (.inr (.inr (.inr (by omega))))
      exact off i si (.inr (.inr (.inr (by omega))))
    intro i _
    have before:Low σ n:=by
      intro i
      have e:=shown.low _ i.isLt
      rw [index,show idx b i.val=i from Fin.ext (idx_eq i.isLt)] at e
      exact e
    exact Nat.le_trans (WordRAM.FieldCPU.Arena.bound before pre.prog run (idx b i))
      (Nat.add_le_add_left price n)
  have lane (i:Nat) (lo:14≤i) (hi:i<21 ∨ 24≤i ∧ i≤26):index τ i=index σ i:=
    off i (L.low.down (by omega)) (by omega)
  have on:OnHeader τ X ptr N:=by
    intro i lo hi
    exact (off i (dir.cap.down (by have:=dir.hi;omega)) (by omega)).trans (live i lo hi)
  have eq:=lane 25 (by decide) (by decide)
  refine Driver.pad (Nat.le_refl reads) (Nat.add_le_add_right price _)
    (.host run (stableCarry track paid issue mj L body pos finish absent pre' next buffer holes
      bank pin orig stow dir on below length (by omega)
      ⟨by omega,by omega,by omega,by omega⟩
      ((lane 26 (by decide) (by decide)).trans srcAt)
      ((lane 24 (by decide) (by decide)).trans count) sm
      ((lane 14 (by decide) (by decide)).trans parent)
      ((lane 15 (by decide) (by decide)).trans scale)
      (mapping:=mapping) (c:=c) (r:=r) (w:=w) ?_ ?_))
  · intro k δ key
    obtain ⟨ok,entry⟩:=resident k δ key
    exact ⟨ok,(lane 16 (by decide) (by decide)).trans entry⟩
  intro k δ key v Y file pcDone answer stable done
  refine tail k δ key v Y file pcDone answer ?_ ?_ ?_ done
  · intro i si hi lt free
    exact (stable i si hi (by omega) (by omega) (by omega)).trans (off i si (by omega))
  · have ok:Small b (cursor+8):=by
      obtain ⟨ρ,t,_⟩:=park.2.2.2.2
      exact t.shape.prepare.hi.down (by omega)
    refine park.keep ok ?_
    intro i si lo l r
    exact (stable i si (by omega) l r (.inr (by omega))).trans (off i si (by omega))
  intro i lo hi
  have si:Small b i:=dir.cap.down (by have:=dir.hi;omega)
  exact (stable i si (by omega) (by omega) (by omega) (.inl (by omega))).trans (on i lo hi)


open WordRAM.FieldCPU.Gauss (arena high)
open PortChart (Job)
variable {resume:Nat} {job:Job F P} {tab:TensorBlocks.Table}

def Shelf (σ υ:State b f) (ptr N:Nat) : Prop :=
  ∀i,Small b i→(14≤i ∧ i≤16 ∨ 26<i)→i<ptr+64*N→(i<ptr+60*N ∨ ptr+61*N≤i)→index υ i=index σ i

theorem requestCarry {bill:Bill} {t:WordAudit.Tick F P} {a0:Ready sc job.u x}
    (metaEq:job.header=header recipe.tab) (placed:high job≤X.ix (header recipe.tab+1))
    (track:Tracked job.u x D) (paid:Debit a0 D y E bill) (issue:Issued job.u x bill D E t)
    (mj:j∈t.children) (L:Doors b pc out prog)
    (location:Lines b start (atGate recipe.tab start pc) prog) (atPc:σ.pc.val=start)
    (finish:Small b out.found) (absent:Small b out.absent)
    (pre:Start prog job.u (pack ctrl X (pc+2)) n)
    (shown:Shown C ctrl recipe.tab job.N (arena recipe.tab job) X σ n)
    (buffer:Buffer recipe.tab S job.N W (arena recipe.tab job) X)
    (bank:LowBank sc (grand job.u) z.book buf) (pin:Pinned z x name top)
    (orig:Ready sc job.u z) (topOK:WordOrbit.Address.Room job.u D top)
    (park:SafeAt recipe.tab job σ)
    (dir:Pane.Directory b B (arena recipe.tab job) job.N X x.line name)
    (live:OnHeader σ X (arena recipe.tab job) job.N)
    (count:index σ 24=(axes x).length)
    (sm:Small b (n+perCost job.u))
    (parent:index σ 14=g) (scale:index σ 15=grand job.u)
    (resident:∀k δ,t.key=some (k,δ)→
      Resident sc job.u z x buf k j H name mapping c g top 3 1 ∧
      index σ 16=name (Notify.entry x k))
    (tail:∀k δ,t.key=some (k,δ)→∀ (υ : State b f) (Y : File b),Watch.kept H Y→
      υ.pc.val=dest out (response job.u x j k t name)→
      (∀ i,response job.u x j k t name=some i→index υ 20=i)→
      Shelf σ υ (arena recipe.tab job) job.N→
      SafeAt recipe.tab job υ→
      OnHeader υ X (arena recipe.tab job) job.N→
      Shown C ctrl recipe.tab job.N (arena recipe.tab job) X υ (n+perCost job.u)→
      Driver recipe C job.u weights prog post S es bills ⟨υ,Y⟩ reads host) :
    Driver recipe C job.u weights prog post S es bills ⟨σ,H⟩ reads (perCost job.u+host) := by
  have venueOK:=current metaEq placed
  have low:=venueOK.lo
  have right:=venueOK.highEnd
  unfold cursorAt at right
  have head:Small b (header recipe.tab+5):=sm.down (by
    have le:X.ix (header recipe.tab+5)≤n:=pre.moves.2 (header recipe.tab+5)
    have:=buffer.live.rptr
    omega)
  unfold atGate at location
  obtain ⟨args,call⟩:=Notify.segments location
  rw [span] at call
  have pinVal:pinCost job.u=addressPrice job.N+8:=rfl
  obtain ⟨v,fee,path,pay,ok,v10,v25,v26,state,off⟩:=
    wiredArgs (I:=env C job.u weights) (H:=H) shown buffer (by omega) true args atPc
      (sm.down (by unfold perCost;omega)) head
  have ht:(axes x).length≤6*grand job.u:=by
    obtain ⟨_,active⟩:=track
    exact (a0.state.bounded active).2
  have scaleB:=(scale_ok job).2.2
  have below:∀i∈axes x,name i<job.N:=by
    intro i h
    exact Nat.lt_of_lt_of_le (pin.ok.lt i h) (Nat.le_trans (topOK.bound track) (by omega))
  have earlier:=venueOK.deckEnd
  have enough:Small b (saveAt (arena recipe.tab job) job.N+8):=by
    obtain ⟨ρ,t,_⟩:=park.2.2.2.2
    exact t.shape.prepare.hi.down (by omega)
  have saved:SafeAt recipe.tab job v:=by
    refine Vault.keep park enough ?_
    intro i si hi _ _
    exact off _ si (by omega) (by omega) (by omega) (by omega)
  have keep (i:Nat) (hi:i≤26) (lo:14≤i) (lt:i≤24):index v i=index σ i:=
    off i (L.low.down hi) (by omega) (by omega) (by omega) (by omega)
  have on:OnHeader v X (arena recipe.tab job) job.N:=by
    intro i lo hi
    have ge:=dir.lo
    exact (off i (dir.cap.down (by have:=dir.hi;omega)) (by omega) (by omega) (by omega) (by omega)).trans (live i lo hi)
  have pre':Start prog job.u (pack ctrl X (pc+2)) (n+(addressPrice job.N+8)):=
    ⟨⟨Nat.le_trans pre.moves.1 (by omega),fun i=>Nat.le_trans (pre.moves.2 i)
      (by omega)⟩,Nat.le_trans pre.prog (by omega),
      Nat.le_trans pre.rows (by omega),Nat.le_trans pre.pairs (by omega),
      Nat.le_trans pre.columns (by omega)⟩
  have credit:addressPrice job.N+8+15+deckCost (axes x).length+due (grand job.u) 3 1≤perCost job.u:=by
    unfold deckCost perCost
    omega
  have floor:arena recipe.tab job+16*job.N≤index v 25:=v25.symm ▸ venueOK.decks
  refine Driver.pad (Nat.le_refl reads) (show fee+(15+(deckCost (axes x).length+
    (due (grand job.u) 3 1+host)))≤perCost job.u+host by omega) (.host path
      (vaultCarry track paid issue mj L call ok finish absent pre' state buffer venueOK.field
      bank pin orig saved dir on below (by omega) floor (by omega)
      v10 v26 ((keep 24 (by decide) (by decide) (by decide)).trans count)
      (sm.down (by omega))
      ((keep 14 (by decide) (by decide) (by decide)).trans parent)
      ((keep 15 (by decide) (by decide) (by decide)).trans scale)
      (mapping:=mapping) (c:=c) ?_ ?_))
  · intro k δ key
    obtain ⟨resident',entry⟩:=resident k δ key
    exact ⟨resident',(keep 16 (by decide) (by decide) (by decide)).trans entry⟩
  intro k δ key r Y file pcDone answer conserved stable hdr result
  have complete:Shelf σ r (arena recipe.tab job) job.N:=by
    intro i si hi lt rest
    unfold deckSlot at v25
    exact (conserved i si hi (by unfold saveAt;omega) (by omega)).trans
      (off i si (by omega) (by omega) (by omega) (by omega))
  exact tail k δ key r Y file pcDone answer complete stable hdr ⟨result.keep,result.data,result.out,
    fun i hi=>Nat.le_trans (result.low i hi) (by omega)⟩

#print axioms requestCarry
end Foreign.Weave
end WordAudit
