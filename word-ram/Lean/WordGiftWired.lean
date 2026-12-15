import WordGiftRecollect
import WordGaugeEntry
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


open Cross (FrameIn)
open Ingest (dir bit)
open WordBootWeightAbs (compAt)
open WordBootGate (ownEnv)
variable {I₀ J₀ : Nat} {v : A₀.LiveState sc} {r₀ : List Nat}
set_option maxHeartbeats 600000

variable {B₁ : Reg} {E : Expr}

open Cross (forkAt Verdict)
private theorem classifyG (r : FrameIn T inp sc s name S X H n top Q V M D₀ m K)
    (buf : Buffer T S (physical inp.n) (width inp.n) (directory T inp.n) X)
    (d : Display C x X σ n) (pins : Roots H s name X n s.line.desk.meet)
    (hit : s.line.desk.meet=some (i,j))
    (jump : Lines b ret [.ordinary (.jump p)] prog)
    (loc : Lines b p (forkAt T q) prog)
    (pos : σ.pc.val=ret) (small : Small b q)
    (head : Small b (header T)) (space : Small b (physical inp.n+1)) (room : Small b 66) :
    ∃G τ t, Run C I prog ⟨σ,H⟩ (.step ⟨τ,G⟩) t ∧ t≤180*physical inp.n+44 ∧
      FrameIn T inp sc s name S X G n top Q V M D₀ m K ∧
      Display C x X τ n ∧ Roots G s name X n s.line.desk.meet ∧ Keeps H G ∧ Verdict s τ p q:=by
  have cap : Small b (p+4):=loc.cap
  have ok : Small b (ret+1):=jump.cap
  have low:=StencilQuiet.low T
  have dim : index σ (header T)=physical inp.n:=
    (d.fixed _ head (.inr (.inr low))).trans buf.live.dim
  have start : atPC σ H ret=⟨σ,H⟩:=by
    rw [←pos]
    simp only [atPC,Ordinary.go,show idx b σ.pc.val=σ.pc from Fin.ext (idx_eq σ.pc.isLt)]
  have move:=jumpAt (C:=C) (I:=I) (σ:=σ) (H:=H) (dest:=p)
    (ok.down (show ret≤ret+1 by omega)) (jump.line 0 (by change 0<1;decide))
  rw [start] at move
  obtain ⟨G,t,z,le,fr,k⟩:=fork (C:=C) (I:=I) (σ:=Ordinary.go σ p)
    r.en r.rows r.live pins hit loc (idx_eq (cap.down (by omega))) dim space room
  let dest:=if s.line.desk.ancestorAt i=s.line.desk.ancestorAt j then q else p+4
  refine ⟨G,Ordinary.go (Ordinary.go σ p) dest,_,.more move z,by omega,r.restore fr,
    ⟨d.fixed,d.data,d.out,d.low⟩,k,fr,?_⟩
  have atDest : (Ordinary.go (Ordinary.go σ p) dest).pc.val=dest:=by
    apply idx_eq;unfold dest;split <;> assumption
  unfold Verdict
  rw [atDest]
  by_cases h : s.line.desk.ancestorAt i=s.line.desk.ancestorAt j
  · exact .inr ⟨ite_eq_left h,i,j,hit,h,by rw [Frontline.next,hit];simp [h]⟩
  exact .inl ⟨ite_eq_right h,by rw [Frontline.next,hit];simp [h],i,j,hit⟩

private theorem dispatchG (r : FrameIn T inp sc s name S X H n top Q V M D₀ m K)
    (weights : Ix b → Word b) (L : Sequence a b (gatePc+5) pc hit emptyPc ret exit prog)
    (beginLoop : Lines b gatePc save prog)
    (jump : Lines b (ret+1) [.ordinary (.jump p)] prog)
    (entry : Lines b p (forkAt T q) prog)
    (tab : a.tab=T) (size : xs.length < 2^d)
    (mem : LoadedTree X b f base m (grow d 0 xs))
    (headers : ∀ z∈xs, AliasHeader b n X s.line name (owner z) z.1)
    (entries : ListOK (Listing r.en X .plus o xs owner dec (highRows inp) (highWidth inp) M V name b n m)
      X n l (s.line.desk.domain .plus))
    (cur : X.ix 27=l) (pos : σ.pc.val=gatePc)
    (bank : Banks H m (highRows inp) (highWidth inp) K 16 M V)
    (saved : Display C x X σ n)
    (start : Start prog inp (pack x X (hit+26)) n)
    (space : Small b (goalBound a s inp n p q))
    (buf : Buffer T S (physical inp.n) (width inp.n) (directory T inp.n) X)
    (head : Small b (header T)) (room : Small b 66)
    (cap : Small b (Seal.slot (directory T inp.n) (physical inp.n)+1)) :
    let u₀:=goalBound a s inp n p q
    ∃ τ J Z t, Run C (env C inp weights) prog ⟨σ,H⟩ (.step ⟨τ,J⟩) t ∧
      t ≤ spent a s inp d ∧ FrameIn T inp sc s name S Z J u₀ top Q V M D₀ m K ∧
      Buffer T S (physical inp.n) (width inp.n) (directory T inp.n) Z ∧ Same X Z ∧ J.main .gram=H.main .gram ∧
      Choices T C inp sc s name S x Z τ J u₀ Q V M D₀ m K prog exit p q:=by
  intro u₀
  have g : Buffer a.tab S (physical inp.n) (width inp.n) (directory T inp.n) X:=by rw [tab];exact buf
  obtain ⟨τ,J,Z,t,z,run,le,le₀,banks,ve,same,_,pre,done,gram,pins⟩:=
    probe r.en weights L beginLoop size mem headers r.model r.small entries cur pos bank saved start
      (space.down (by unfold goalBound;omega)) g
  rw [tab] at ve
  have up : z≤u₀:=by unfold u₀ goalBound;omega
  have h:=r.transfer same space (by unfold goalBound;omega) banks gram
  change Stops C x Z s.line.desk.meet z ret exit τ at done
  cases act : s.line.desk.meet with
  | none=>
    rw [act] at done
    obtain ⟨end_,safe⟩:=done
    exact ⟨τ,J,Z,t,run,by unfold spent;omega,h,ve,same,gram,.inl ⟨end_,act,
      safe.fixed,safe.data,safe.out,fun i hi ht=>(safe.low _ hi ht).trans up,safe.saved⟩⟩
  | some ij=>
    obtain ⟨i,j⟩:=ij
    rw [act] at done
    obtain ⟨last,dsp⟩:=done
    have lo:=r.dir.lo
    have sp : Small b (physical inp.n+1):=cap.down (by unfold Seal.slot;omega)
    obtain ⟨G,σ',c,branch,fee,v,d',pin,fr,choice⟩:=classifyG (I:=env C inp weights) h ve
      (displayAt dsp up) (pins.grow up) act jump entry last (space.down (by unfold goalBound;omega)) head sp room
    refine ⟨σ',G,Z,_,run.append branch,by unfold spent;omega,v,ve,same,by rw [fr.main];exact gram,.inr ?_⟩
    rcases choice with ⟨pc₀,pair⟩|⟨pc₀,args⟩
    · have st:=startAt (p:=p+4) pre up (by unfold u₀ goalBound;omega)
      exact .inr ⟨pc₀,d',v.open d' st ve pair cap,st⟩
    exact .inl ⟨pc₀,d',pin,startAt pre up (by unfold u₀ goalBound;omega),args⟩

theorem imageGram (r : FrameIn a.tab inp sc s name S X H n top Q V M D₀ m K)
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
    (cap : Small b (Seal.slot (directory a.tab inp.n) (physical inp.n)+1)) :
    let u₀:=goalBound a s inp n front.length q
    ∃ τ J Z t, Run C (env C inp weights) prog ⟨σ,H⟩ (.step ⟨τ,J⟩) t ∧
      t ≤ spent a s inp d ∧ FrameIn a.tab inp sc s name S Z J u₀ top Q V M D₀ m K ∧
      Buffer a.tab S (physical inp.n) (width inp.n) (directory a.tab inp.n) Z ∧ Same X Z ∧ J.main .gram=H.main .gram ∧
      Choices a.tab C inp sc s name S x Z τ J u₀ Q V M D₀ m K prog exit front.length q:=
  dispatchG r weights site.scan site.stash site.route site.arms rfl size mem headers entries cur pos
    bank saved start space buf head room cap


namespace Sweep
def Preserved (H G : File b) :=
  ∀u,Small b u→∀v,Small b v→u≠8∨v<12∨(14<v∧v≠18)→∀i,get G.main .gram u v i=get H.main .gram u v i

theorem connected (h : Preserved H G) (v : Entry.Wired H.main s.line.desk.s) (room : Small b 66) :
    Entry.Wired G.main s.line.desk.s:=by
  intro i m
  unfold Entry.view;rw [h 8 (room.down (by decide)) 19 (room.down (by decide)) (by decide)]
  exact v i m
theorem held (r : FrameIn T inp sc s name S X H n top Q V M D₀ m K)
    (d : Display C x X σ n)
    (buf : Buffer T S (physical inp.n) (width inp.n) (directory T inp.n) X)
    (pin : Roots H s name X n s.line.desk.meet)
    (meet : s.line.desk.meet=some (i,j)) (same : s.line.desk.ancestorAt i=s.line.desk.ancestorAt j)
    (site : Bound T b p prog) (pos : σ.pc.val=p) (room : Small b 66) (head : Small b (header T+5)) :
    ∃τ G t,Run C I prog ⟨σ,H⟩ (.step (atPC τ G (p+43))) t ∧
      t≤548+309*physical inp.n+409*s.book.cs.length ∧
      FrameIn T inp sc s name S X G n top Q V M D₀ m K ∧
      Display C x X τ n ∧ Names G s X name n i j ∧ Marker.Stored G.main s.line ∧
      (∀i∈s.line.desk.shelf.axes,Decode.Data G.main s.line name i) ∧ G.aux=H.aux ∧ Preserved H G:=by
  obtain ⟨L,a,z,mark,u,roots,mk,_,c⟩:=signed (I:=I) r d buf pin site.first pos room (head.down (by omega))
  obtain ⟨η,y,d',st⟩:=ready (I:=I) (H:=L) site.cursor (room.down (by decide)) r.dir.hi r.dir.cap head buf d
  obtain ⟨τ,A,k,v,cost,w,t⟩:=Prescan.scan (I:=I) site.scan r.dir d' r.model.toIndexed st z.rows c
  obtain ⟨fr,h,b₁,b₂⟩:=sustain z roots mk w room
  obtain ⟨G,q,last,le,g,kv,names⟩:=unpacked (I:=I) (C:=C) (σ:=Ordinary.go τ (p+38))
    fr meet same h b₁ b₂ site.last (idx_eq site.scan.room) room
  have sameGo : atPC (Ordinary.go τ (p+38)) G (p+38+5)=atPC τ G (p+43):=rfl
  rw [sameGo] at last
  refine ⟨τ,G,_,a.append (y.append (v.append last)),by omega,g,t,names,
    by rw [kv.main];exact b₁,by rw [kv.main];exact b₂,kv.aux.trans (w.aux.trans u),?_⟩
  intro e se f sf ne x
  rw [kv.main,w.same.gr _ se _ sf (by omega),mark.gr _ se _ sf (by omega)]


#print axioms held
#print axioms imageGram
end Sweep
end WordRAM.Native.Consult.Track
