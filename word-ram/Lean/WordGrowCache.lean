import WordGrowWard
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


open Cross (Weak Light)
open Ingest (dir bit)
open WordBootWeightAbs (compAt)
open WordBootGate (ownEnv)
variable {I₀ J₀ : Nat} {v : A₀.LiveState sc} {r₀ : List Nat}
set_option maxHeartbeats 600000

variable {B₁ : Reg} {E : Expr}

namespace Flow
open ForestLine (Touch)
open WordField (Plan live)
open WordField.Gate (Spec spec)
open WordField.Painter (Job)
variable {L : File b} {E₀ E₁ E₂ E₃ : Expr} {B₂ : Reg}
set_option maxRecDepth 7200

variable {e : Feed} {r c : Nat} {rev : Bool} {a₀ a₁ : Nat} {υ : State b f}

open WordAudit.Foreign.Weave (Mounted aside emit installRig chargeRig)
open Arena (liftTape pinned)
open WordField.Painter (Rig)
variable {δ : WordAudit.Foreign.Weave.Slots} {J₀' : Spec} {Ω : Nat→Nat}

variable {src dst : Frontline F P} {U : FiveStore.Store F}
open WordField (Change Agree Indexed Counted Model)
open WordField.Gate (Safe)
open FiveStoreBudget (tick)

variable {A₁ : Nat}
open Portal.Track (fullProgram maskPC headPC)
open FieldCPU (producer quoteEdit prep)
open Portal (maskCharge)
open FiveStore (Op)
set_option maxHeartbeats 1300000


open Portal.Track (stationed anchor program)
open Bridge (mid)
variable {alt : Nat} {more : List Code}

open WordOrbit.Parent (Matches Used)
open WordOrbit.Stamp.Color (read)
variable {Y₀ Y₁ Y₂ : Mem b}

variable {resume : Nat}


variable {L₀ R₀ : Nat→Nat}

open WordOrbit.Address (axes)
open PortChart.Exit (Books)
open FieldCPU.Gift.Restore (Registers)
variable {s' : Sheet F P} {Q' : Slots} {γ : Nat}

variable {B : File b} {limit : Nat} 

variable {suffix : List Code}


namespace Fuse
open PortChart.Exit (latch)
open PortChart.Exit.Sweeper
open PortChart.Exit.Chronicle (reward Priced)
open WordField (birth detach)
open WordOrbit.Address (fresh advance)
open PortController (grand)
open WordOrbit.Stamp (Birth)
variable {D₁ E₅ : PortLedger.Record} {cut : Cutout} {g : Birth F P}
set_option maxHeartbeats 900000

variable {S₀ : Shelf F}

namespace Stage

open Salary.Roster.Journal (Placed Keyed)
open WordRAM.FieldCPU.ContactSeed.CopyMap (History)
variable {R₀' L₀':Nat}

/-- The transient window is disjoint from the gate, marks, role pages, and journal. -/
def cache : Cmd := .both (Double.putAt 21 (lit 0) (.reg .ti))
    (.both (Double.putAt 21 (lit 1) (.reg .seen))
      (.both (Double.putAt 21 (lit 2) (.reg .dig)) (Double.putAt 21 (lit 3) (.reg .tj))))

structure Cache (h:Mem b) (g:Birth F P): Prop where
  key:get h .gram 8 21 0=↑(g.desk.s.tipKey g.fork+1:Nat)
  gate:get h .gram 8 21 1=↑(g.desk.s.mouth g.fork)
  prev:get h .gram 8 21 2=↑g.root
  tip:get h .gram 8 21 3=↑g.tip

theorem Cache.copy (a:Cache Y g) (v:∀t,get Y₀ .gram 8 21 t=get Y .gram 8 21 t): Cache Y₀ g :=
  ⟨(v _).trans a.key,(v _).trans a.gate,(v _).trans a.prev,(v _).trans a.tip⟩

theorem cacheAt (Y:Mem b) (c:Const ρ)
    (key:atReg ρ .ti (g.desk.s.tipKey g.fork+1:Nat))
    (gate:atReg ρ .seen (g.desk.s.mouth g.fork))
    (prev:atReg ρ .dig g.root) (vac:atReg ρ .tj g.tip):
    ∃Y₀,Exec Y ρ cache Y₀ 264 ∧ Chrono.Frame Y Y₀ 8 21 ∧ Cache Y₀ g:=by
  have s:Small b 8:=c.space.down (by decide)
  have t:Small b 21:=c.space.down (by decide)
  have a:Small b 1:=s.down (by decide)
  have d:Small b 2:=s.down (by decide)
  refine ⟨_,.both (.store (c.literal _ (by decide)) (c.literal _ (by decide)) (c.literal _ (by decide)) (var_read key))
    (.both (.store (c.literal _ (by decide)) (c.literal _ (by decide)) (c.literal _ (by decide)) (var_read gate))
      (.both (.store (c.literal _ (by decide)) (c.literal _ (by decide)) (c.literal _ (by decide)) (var_read prev))
        (.store (c.literal _ (by decide)) (c.literal _ (by decide)) (c.literal _ (by decide)) (var_read vac)))),
    (((Chrono.Frame.id.put _ _).put _ _).put _ _).put _ _,?_,?_,?_,
      written s t (s.down (by decide)) vac.fit⟩
  · rw [read_put _ _ _ s t small_zero _ _ _ vac.fit,ite_eq_right (by simp),
      read_put _ _ _ s t small_zero _ _ _ prev.fit,ite_eq_right (by simp),
      read_put _ _ _ s t small_zero _ _ _ gate.fit,ite_eq_right (by simp)]
    exact written s t small_zero key.fit
  · rw [read_put _ _ _ s t a _ _ _ vac.fit,ite_eq_right (by simp),
      read_put _ _ _ s t a _ _ _ prev.fit,ite_eq_right (by simp)]
    exact written s t a gate.fit
  rw [read_put _ _ _ s t d _ _ _ vac.fit,ite_eq_right (by simp)]
  exact written s t d prev.fit

theorem Cargo.stash (src:Cargo Y N s name top)
    (c:Const ρ) (v:Chrono.Frame Y Y₀ 8 21): Cargo Y₀ N s name top:=by
  apply src.move
  intro p sp j ne z
  have sj:Small b (WordRAM.idx b j).val:=(WordRAM.idx b j).isLt
  have eq:=v.gr p (c.space.down (by omega)) _ sj (by
    rcases ne with l|⟨l,_⟩
    · exact .inl l
    rw [idx_eq (c.space.down (show j≤66 by omega))];omega) z
  unfold get at eq ⊢
  rw [show WordRAM.idx b (WordRAM.idx b j).val=WordRAM.idx b j from Fin.ext (idx_eq sj)] at eq
  exact eq
#print axioms cacheAt
theorem postWard (C:Codec F f) (I:InputROM b f)
    (en : Enabled T sc inp s) (ch : Charge s i j r name top (physical inp.n) D₁ E₅)
    (meet : s.line.desk.meet=some (i,j)) (same : s.line.desk.ancestorAt i=s.line.desk.ancestorAt j)
    (arcF : arc s.line i j=.fuse)
    (tr : Tracked inp s D₁) (step : Debit en.reached.authorized.1 D₁ (target s i j) E₅ .edit)
    (c:Const H.env) (left:atReg H.env .blk i) (right:atReg H.env .hit j)
    (prev:atReg H.env .dig r) (vac:atReg H.env .tj s.line.desk.vacant)
    (bl : atReg H.env .blocks R₀') (wi : atReg H.env .width L₀')
    (src:Cargo H.main (physical inp.n) s name top)
    (rows:tracks H.main 0 (physical inp.n) (number s.line.desk))
    (live:Relay.Live H.main (physical inp.n) s.line.desk.s)
    (sn:Small b (physical inp.n+1)) (dim:index σ 19=physical inp.n)
    (front tail:List Code) (room:Small b (front.length+18)) :
    ∃J t,Run C I (front++journal++tail) (atPC σ H front.length) (.step (atPC σ J (front.length+19))) t ∧
      t≤774*physical inp.n+470 ∧ Relay.Ward H.main J.main (physical inp.n) (event s.line i j r) ∧
        SealAfter H J (physical inp.n) s i j top R₀' L₀' :=by
  have adv:s.line.next=some (s.line.joining i j):=by simp only [Frontline.next,meet,ite_eq_left same]
  have post:Enabled T sc inp (target s i j):=(changed en adv).1
  let pre:=front++[Code.execute false Counter.advanceAt]
  let g:File b:={H with main:=Counter.nextAt H.main (top+2)}
  have ready:=en.reached.authorized.1
  have env:Const g.env:=c
  have go:(front++journal++tail).getD front.length (.ordinary .abort)=.execute false Counter.advanceAt:=by
    simpa only [journal,List.append_assoc,Nat.add_zero,List.getD,List.getElem?_cons_zero,Option.getD_some] using
      (WordBootCell.embedded front [Code.execute false Counter.advanceAt] (Relay.Wing.arm false++tail) 0
       (by decide))
  obtain ⟨r₀,a,fr⟩:=Counter.increment (C:=C) (I:=I) (σ:=σ) (H:=H) ready ready c
    (sn.down (by have:=ch.space;omega)) src.nums (room.down (by omega)) go
  obtain ⟨cargo,h⟩:=src.bump c fr a
  have row : tracks g.main 0 (physical inp.n) (number s.line.desk):=
    fun z m=>(h ..).trans (rows z m)
  have rel : Relay.Live g.main (physical inp.n) s.line.desk.s:=by
    refine ⟨fun i m=>?_,?_,live.room⟩
    · change 0≤get (Counter.nextAt H.main (top+2)) .gram 8 4 i;rw [h];exact live.toTable i m
    intro i m
    unfold Relay.parent Relay.key
    rw [h];exact live.valid i m
  obtain ⟨patch,source,valid,tree,base⟩:=Relay.Wing.egress (H:=g) ready en.legal en.reached post.reached
    meet same arcF ch.stem left right prev vac env bl wi (fun k m=>by
      have q: get g.main .gram 8 14 k=Decode.side s.line k:=(cargo.data _ m).row
      rw [q];unfold Decode.side;split <;> simp)
    sn row rel cargo.idx cargo.hist cargo.cur
  have size:pre.length=front.length+1:=by unfold pre;rw [List.length_append];rfl
  have key:Keyed σ (physical inp.n) none false:=⟨dim,rfl,fun _ h=>nomatch h⟩
  obtain ⟨J,t,r₁,b₁,p₁,i₁,c₁,l₁,h₁,aux,sl,blocks,w,ward,ot,gr⟩:=Relay.Wing.loadedWard (codec:=C) (I:=I)
    pre tail (room.down (by omega)) step tr en.legal en.reached post.reached cargo.placed patch sn key
    source valid tree base
  rw [size] at r₁
  simp only [pre,journal,List.append_assoc] at r₀ r₁ ⊢
  have h₀:=gr 13 (c.space.down (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨J,_,r₀.append r₁,by omega,⟨ward.forest,?_⟩,p₁,i₁,c₁,l₁,h₁,aux,sl,blocks,w,
    Counter.stable ready post.reached.authorized.1 a (fun _ _ _=>h₀ _ _) ((h₀ _ _).trans a.topAt),
    fun z hz=>(ot _ hz).trans (fr.other z hz),?_⟩
  · intro j sj n₀ n₂ n₃ n₄ n₅ n₆ k
    exact (ward.keep j sj n₀ n₂ n₃ n₄ n₅ n₆ k).trans (h _ _)
  intro p sp f₂ f₅ f₇ f₈ f₁₄ j k e
  exact (gr p sp f₂ f₅ f₇ f₈ f₁₄ j k).trans (fr.same p j k (by rw [idx_eq sp];exact e))

structure Stay (h out:Mem b) (N:Nat) (g:Birth F P):Prop where
  forest:Double.Forest out N g
  keep:∀j,15≤j→j≤19→∀k,get out .gram 8 j k=get h .gram 8 j k

def warmJournal:List Code := [Code.execute false cache]++journal
theorem warm (C:Codec F f) (I:InputROM b f)
    (en : Enabled T sc inp s) (ch : Charge s i j r name top (physical inp.n) D₁ E₅)
    (meet : s.line.desk.meet=some (i,j)) (same : s.line.desk.ancestorAt i=s.line.desk.ancestorAt j)
    (arcF : arc s.line i j=.fuse)
    (tr : Tracked inp s D₁) (step : Debit en.reached.authorized.1 D₁ (target s i j) E₅ .edit)
    (c:Const H.env) (left:atReg H.env .blk i) (right:atReg H.env .hit j)
    (prev:atReg H.env .dig r) (vac:atReg H.env .tj s.line.desk.vacant)
    (key:atReg H.env .ti (s.line.desk.s.tipKey (cell s.line i j)+1:Nat))
    (gate:atReg H.env .seen (s.line.desk.s.mouth (cell s.line i j)))
    (bl : atReg H.env .blocks R₀') (wi : atReg H.env .width L₀')
    (src:Cargo H.main (physical inp.n) s name top)
    (rows:tracks H.main 0 (physical inp.n) (number s.line.desk))
    (live:Relay.Live H.main (physical inp.n) s.line.desk.s)
    (sn:Small b (physical inp.n+1)) (dim:index σ 19=physical inp.n)
    (front tail:List Code) (room:Small b (front.length+19)) :
    ∃J t,Run C I (front++warmJournal++tail) (atPC σ H front.length) (.step (atPC σ J (front.length+20))) t ∧
      t≤774*physical inp.n+470+265 ∧ Cache J.main (event s.line i j r) ∧
        Stay H.main J.main (physical inp.n) (event s.line i j r) ∧ SealAfter H J (physical inp.n) s i j top R₀' L₀' :=by
  have ss:Small b 8:=c.space.down (by decide)
  obtain ⟨o,run,f,a⟩:=cacheAt (g:=event s.line i j r) H.main c key gate prev vac
  let P₀:File b:={H with main:=o}
  let h:=front++[Code.execute false cache]
  have l:h.length=front.length+1:=by rw [show h=front++[Code.execute false cache] by rfl,List.length_append];rfl
  have k:=Salary.Gather.putMem (C:=C) (I:=I) (σ:=σ) (file:=H) (cmd:=cache)
      (room.down (show front.length+0≤front.length+19 by omega))
      (WordBootCell.embedded front [Code.execute false cache] (journal++tail) 0 (by decide)) run
  have fresh:tracks o 0 (physical inp.n) (number s.line.desk):=by
    intro k m;rw [f.gr 8 ss 0 small_zero (.inr (by decide))];exact rows _ m
  obtain ⟨J,t,y,p,g,v⟩:=postWard (H:=P₀) C I en ch meet same arcF tr step c left right prev vac bl wi
    (src.stash c f) fresh (Relay.maintained live ss f (by decide)) sn dim h tail (room.down (by omega))
  rw [l] at y
  simp only [h,warmJournal,List.append_assoc] at k y ⊢
  have hold (j:Nat) (p:15≤j) (q:j≤21):=
    g.keep j (c.space.down (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨J,_,.more k y,by omega,a.copy (hold 21 (by decide) (by decide)),⟨g.forest,?_⟩,
    v.placed,v.index,v.present,v.live,v.hist,v.aux,v.slot,v.blocks,v.width,v.counter,
    fun _ n=>(v.other _ n).trans (f.other _ n),?_⟩
  · intro j p q z
    exact (hold j p (by omega) z).trans (f.gr 8 ss j (c.space.down (by omega)) (.inr (by omega)) z)
  intro x sx n₂ n₅ n₇ n₈ n₁₄ j k e
  refine (v.kept _ sx n₂ n₅ n₇ n₈ n₁₄ j k e).trans ?_
  have sj:Small b (WordRAM.idx b j).val:=(WordRAM.idx b j).isLt
  have eq:=f.gr x sx _ sj (.inl n₈) k
  unfold get at eq
  rw [show WordRAM.idx b (WordRAM.idx b j).val=WordRAM.idx b j from Fin.ext (idx_eq sj)] at eq
  exact eq
#print axioms warm
end Stage
end Fuse
end Flow
end WordRAM.Native.Consult.Track
