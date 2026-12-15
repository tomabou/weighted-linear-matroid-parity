import WordAuditHook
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
open WordRAM.FieldCPU.Portal.Loop (Armed enter complete Doors)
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
theorem retainedDriver {bill:Bill} {t:WordAudit.Tick F P}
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
    (tail:∀k δ,t.key=some (k,δ)→∀ (υ : State b f) (Y : File b),
      υ.pc.val=dest out (response u x j k t name)→
      (∀ i,response u x j k t name=some i→index υ 20=i)→
      (∀i,Small b i→26<i→i<p→i<q→index υ i=index σ i)→
      Shown C ctrl recipe.tab N ptr X υ (n+due (grand u) r w)→
      Driver recipe C u weights prog post S es bills ⟨υ,Y⟩ reads host) :
    Driver recipe C u weights prog post S es bills ⟨σ,H⟩ reads (due (grand u) r w+host) := by
  obtain ⟨ρ,push,pos,saved⟩:=enter (C:=C) (I:=env C u weights) (H:=H) L atPc
  have shape:=park.wake saved
  have axesDeck:=deck.opened saved
  obtain ⟨k,δ,key,execute⟩:=Template.release (C:=C) (I:=env C u weights) (H:=H)
    (mapping:=mapping) (c:=c) (r:=r) (w:=w) track paid issue mj L.process pos
    (L.hit.cap.down (Nat.le_add_right _ _)) (L.miss.cap.down (Nat.le_add_right _ _))
    axesDeck bank pin orig
    ((saved.keep 14 (L.low.down (by decide)) (by decide) (by decide) (by decide) (by decide)).trans parent)
    ((saved.keep 15 (L.low.down (by decide)) (by decide) (by decide) (by decide) (by decide)).trans scale) shape
  obtain ⟨loaded,entry⟩:=resident k δ key
  obtain ⟨τ,Y,cost,run,ans,frame,valid,le⟩:=execute loaded
    ((saved.keep 16 (L.low.down (by decide)) (by decide) (by decide) (by decide) (by decide)).trans entry)
  obtain ⟨υ,path,pc',result,ok,back⟩:=complete L finish absent pre shown buffer holes push saved run ans frame
  have credit : 6+cost+5≤due (grand u) r w := by unfold due;omega
  refine Driver.pad (Nat.le_refl reads) (Nat.add_le_add_right credit host)
    (.host path (tail k δ key υ Y pc' result ?_ ?_))
  · intro i si hi lt rt
    exact (back i si (by omega)).trans ((frame.keep i si (by omega) (.inl lt) (.inl rt)).trans
      (saved.keep i si (by omega) (by omega) (by omega) (by omega)))
  exact ⟨ok.keep,ok.data,ok.out,fun i h=>Nat.le_trans (ok.low i h) (Nat.add_le_add_left credit n)⟩

open WordRAM.FieldCPU.Arena (Low bound pinned)
open StencilPort (header)

theorem stableDriver {bill:Bill} {t:WordAudit.Tick F P}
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
    (tail:∀k δ,t.key=some (k,δ)→∀ (υ : State b f) (Y : File b),
      υ.pc.val=dest out (response u x j k t name)→
      (∀ i,response u x j k t name=some i→index υ 20=i)→
      (∀i,Small b i→26<i→i<p→i<q→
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
    (.host route (retainedDriver track paid issue mj L (idx_eq (L.push.cap.down (Nat.le_add_right _ _)))
      finish absent pre' next buffer holes bank pin orig retain deck'
      ((retained 14 (by decide) (by decide)).trans parent)
      ((retained 15 (by decide) (by decide)).trans scale)
      (mapping:=mapping) (c:=c) ?_ ?_))
  · intro k δ key
    obtain ⟨ok,entry⟩:=resident k δ key
    exact ⟨ok,(retained 16 (by decide) (by decide)).trans entry⟩
  intro k δ key z Y pcDone answer stable done
  refine tail k δ key z Y pcDone answer ?_ done
  intro i si hi l r off
  exact (stable i si hi l r).trans (keep i si (by unfold Safe Quiet;omega) off)

#print axioms stableDriver
end Foreign.Weave
end WordAudit
