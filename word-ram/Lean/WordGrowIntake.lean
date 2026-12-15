import WordGiftAim
import WordFieldReturnJoined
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

structure Cargo (h : Mem b) (N : Nat) (s:Sheet F P) (name:Nat→Nat) (top:Nat) : Prop where
  nums : Counter.Numbers h s top
  placed : Placed h s
  marker : Marker.Stored h s.line
  data : ∀y∈axes s,Decode.Data h s.line name y
  idx : Chrono.Index h N s.book
  hist : History h s.book N
  cur : Present h N (axes s)

theorem Cargo.move (src:Cargo Y N s name top)
    (same : ∀p,p≤14→∀j, p≠8 ∨ (j≤18 ∧ j≠0 ∧ j≠2 ∧ j≠4 ∧ j≠5 ∧ j≠6)→∀z,
      get Y₀ .gram p j z=get Y .gram p j z) :
    Cargo Y₀ N s name top:=by
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,?_,?_,⟨?_,?_,?_⟩,⟨?_,?_,src.hist.bound⟩,?_⟩
  · rw [same _ (by decide) _ (by decide)];exact src.nums.topAt
  · rw [same _ (by decide) _ (by decide)];exact src.nums.basis
  · rw [same _ (by decide) _ (by decide)];exact src.nums.reals
  · intro i m;rw [same _ (by decide) _ (by decide)];exact src.placed.left _ m
  · intro i m;rw [same _ (by decide) _ (by decide)];exact src.placed.right _ m
  · intro i m;rw [same _ (by decide) _ (by decide)];exact src.placed.keys _ m
  · rw [same _ (by decide) _ (by decide)];exact src.placed.count
  · intro i m;rw [same _ (by decide) _ (by decide)];exact src.marker _ m
  · intro i m
    have d:=src.data _ m
    exact ⟨(same _ (by decide) _ (by decide) _).trans d.inv,
      (same _ (by decide) _ (by decide) _).trans d.fwd,(same _ (by decide) _ (by decide) _).trans d.row⟩
  · intro c m;rw [same _ (by decide) _ (.inl (by decide))];exact src.idx.first _ m
  · intro c m;rw [same _ (by decide) _ (.inl (by decide))];exact src.idx.last _ m
  · intro c m i l;rw [same _ (by decide) _ (.inl (by decide))];exact src.idx.bits _ m _ l
  · intro i m;rw [same _ (by decide) _ (.inl (by decide))];exact src.hist.left _ m
  · intro i m;rw [same _ (by decide) _ (.inl (by decide))];exact src.hist.right _ m
  intro i m;rw [same _ (by decide) _ (by decide)];exact src.cur _ m

theorem Cargo.prepared (src:Cargo Y N s name top)
    (c : Const ρ) (v:Chamber.Prepared Y Y₀ N g):
    Cargo Y₀ N s name top:=by
  apply src.move
  intro p sp j ne z
  have sj : Small b (WordRAM.idx b j).val := (WordRAM.idx b j).isLt
  have h:=v.same p (c.space.down (by omega)) _ sj (by
    rcases ne with h|⟨l,h⟩
    · exact .inl h
    rw [idx_eq (c.space.down (show j≤66 by omega))]
    exact .inr h) z
  unfold get at h ⊢
  rw [show WordRAM.idx b (WordRAM.idx b j).val=WordRAM.idx b j from Fin.ext (idx_eq sj)] at h
  exact h

theorem valid (en : Enabled T sc inp s) (i j r:Nat):
    Double.Valid (physical inp.n) (event s.line i j r)
      en.reached.authorized.1.state.mounted.st.armed.ready.live.family :=
  ⟨rfl,fun _ m=>en.reached.authorized.1.state.mounted.st.armed.ready.live.live m,
    (WordOrbit.Packed.high en.legal en.reached).2⟩

structure Armed (H G:File b) (N:Nat) (s:Sheet F P) (name:Nat→Nat) (top i j r:Nat):Prop where
  cargo : Cargo G.main N s name top
  arm : Chamber.Prepared H.main G.main N (event s.line i j r)
  nm : Neck.Names G N (event s.line i j r) i j r
  aux : G.aux=H.aux
  blocks : G.env .blocks=H.env .blocks
  width : G.env .width=H.env .width

theorem intake (en : Enabled T sc inp s)
    (meet : s.line.desk.meet=some (i,j)) (same : s.line.desk.ancestorAt i=s.line.desk.ancestorAt j)
    (stem : s.line.desk.s.before (cell s.line i j)=some r)
    (c:Const H.env) (left:atReg H.env .blk i) (right:atReg H.env .hit j)
    (src:Cargo H.main (physical inp.n) s name top)
    (flags : Flags H.main (physical inp.n) s.line.desk)
    (len : index σ 1=physical inp.n) (room : Small b (physical inp.n+1))
    (start : Lines b p Neck.setup prog) (next : Lines b (p+8) Neck.obtainNames prog) :
    ∃G t,Run C I prog (atPC σ H p) (.step (atPC σ G (p+13))) t ∧
      t≤448+1034*physical inp.n ∧ Armed H G (physical inp.n) s name top i j r := by
  have v:=valid en i j r
  have f:=en.reached.authorized.1.state.mounted.st.armed.ready.live.forkRead meet same
  obtain ⟨B,u,r₀,c₀,a⟩:=Neck.mount (C:=C) (I:=I) v f flags c len room left right start
  obtain ⟨G,t,r₁,c₁,n,me,au,bl,wi⟩:=Neck.capture (C:=C) (I:=I) (σ:=σ) v f stem a next
  have h:Chamber.Prepared H.main G.main (physical inp.n) (event s.line i j r):=by
    rw [me];exact a.data
  exact ⟨G,_,r₀.append r₁,by omega,src.prepared c h,h,n,au.trans a.aux,bl.trans a.blocks,wi.trans a.width⟩
#print axioms intake


theorem Cargo.bump (src:Cargo Y N s name top)
    (c:Const ρ) (f:Counter.Frame Y Y₀) (a:Counter.Numbers Y₀ s (top+2)):
    Cargo Y₀ N s name (top+2) ∧ (∀i j,get Y₀ .gram 8 i j=get Y .gram 8 i j):=by
  have same (p:Nat) (sp:p≤14) (ne:p≠13) (j z:Nat):get Y₀ .gram p j z=get Y .gram p j z:=
    f.same p j z (.inl (by rw [idx_eq (c.space.down (show p≤66 by omega))];exact ne))
  refine ⟨⟨a,⟨?_,?_,?_,?_⟩,?_,?_,⟨?_,?_,?_⟩,⟨?_,?_,src.hist.bound⟩,?_⟩,same 8 (by decide) (by decide)⟩
  · intro i m;rw [same _ (by decide) (by decide) _];exact src.placed.left _ m
  · intro i m;rw [same _ (by decide) (by decide) _];exact src.placed.right _ m
  · intro i m;rw [same _ (by decide) (by decide) _];exact src.placed.keys _ m
  · rw [same _ (by decide) (by decide) _];exact src.placed.count
  · intro i m;rw [same _ (by decide) (by decide) _];exact src.marker _ m
  · intro i m
    have d:=src.data _ m
    exact ⟨(same _ (by decide) (by decide) _ _).trans d.inv,
      (same _ (by decide) (by decide) _ _).trans d.fwd,(same _ (by decide) (by decide) _ _).trans d.row⟩
  · intro c m;rw [same _ (by decide) (by decide) _ ];exact src.idx.first _ m
  · intro c m;rw [same _ (by decide) (by decide) _ ];exact src.idx.last _ m
  · intro c m i l;rw [same _ (by decide) (by decide) _ ];exact src.idx.bits _ m _ l
  · intro i m;rw [same _ (by decide) (by decide) _ ];exact src.hist.left _ m
  · intro i m;rw [same _ (by decide) (by decide) _ ];exact src.hist.right _ m
  intro i m;rw [same _ (by decide) (by decide) _];exact src.cur _ m

structure SealAfter (H G:File b) (N:Nat) (s:Sheet F P) (i j top R L:Nat) : Prop where
  placed : Placed G.main (target s i j)
  index : Chrono.Index G.main N (target s i j).book
  present : Present G.main N (axes (target s i j))
  live : Relay.Live G.main N s.line.desk.s
  hist : History G.main (target s i j).book N
  aux : G.aux=H.aux
  slot : atReg G.env .ti (Chrono.slot s.book none)
  blocks : atReg G.env .blocks R
  width : atReg G.env .width L
  counter : Counter.Numbers G.main (target s i j) (top+2)
  other : ∀a,a≠.gram→G.main a=H.main a
  kept : ∀p,Small b p→p≠2→p≠5→p≠7→p≠8→p≠14→∀j k, p≠13 ∨ (WordRAM.idx b j).val≠0 ∨
    (WordRAM.idx b k).val<6 ∨ 8<(WordRAM.idx b k).val→get G.main .gram p j k=get H.main .gram p j k

def journal : List Code := [Code.execute false Counter.advanceAt] ++ Relay.Wing.arm false
theorem post (C:Codec F f) (I:InputROM b f)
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
      t≤774*physical inp.n+470 ∧ SealAfter H J (physical inp.n) s i j top R₀' L₀' :=by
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
  obtain ⟨J,t,r₁,b₁,p₁,i₁,c₁,l₁,h₁,aux,sl,blocks,w,ot,gr⟩:=Relay.Wing.loaded (codec:=C) (I:=I)
    pre tail (room.down (by omega)) step tr en.legal en.reached post.reached cargo.placed patch sn key
    source valid tree base
  rw [size] at r₁
  simp only [pre,journal,List.append_assoc] at r₀ r₁ ⊢
  have h₀:=gr 13 (c.space.down (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨J,_,r₀.append r₁,by omega,p₁,i₁,c₁,l₁,h₁,aux,sl,blocks,w,
    Counter.stable ready post.reached.authorized.1 a (fun _ _ _=>h₀ _ _) ((h₀ _ _).trans a.topAt),
    fun z hz=>(ot _ hz).trans (fr.other z hz),?_⟩
  intro p sp f₂ f₅ f₇ f₈ f₁₄ j k e
  exact (gr p sp f₂ f₅ f₇ f₈ f₁₄ j k).trans (fr.same p j k (by rw [idx_eq sp];exact e))
#print axioms post
end Stage
end Fuse
end Flow
end WordRAM.Native.Consult.Track
