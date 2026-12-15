import WordGiftLiteProbe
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

set_option maxHeartbeats 230000


theorem gateAtWeak (r : Weak T inp sc s name S X H n top Q V M D₀ m K)
    (w : Entry.Wired H.main s.line.desk.s) (c : Const H.env)
    (a : atReg H.env B₀ (s.line.desk.s.g.block i)) (ntr : B₀≠.terms)
    (send : s.line.desk.s.g.role i=.plus) :
    Ask H (fetch8 19 (moreE B₀)) (s.line.desk.s.entry i):=by
  exact fetchKey c (fun _ e=>shifted (e.keep c) (takeReg e a ntr) (r.live.room i send))
    (by decide) (w i send)


theorem projectValuesWeak (r : Weak T inp sc s name S X H n top Q V M D₀ m K)
    (data : ∀i∈s.line.desk.shelf.axes, Decode.Data H.main s.line name i)
    (c : Const H.env) (hd : Ask H E₀ i) (hr : Ask H E₁ (name j)) (he : Ask H E₂ t)
    (a : live s.line i) (g : live s.line t) :
    let rev:=s.line.desk.s.g.pos i
    let J:=spec (.project rev i j t)
    Values H (name J.row) (name J.col) (name t) rev (projectFeed E₀ E₁ E₂):=by
  have row:=fetchKey c hd (by decide) (data i a).row
  have pitch:=fetchKey c hd (by decide) (data i a).fwd
  have last:=fetchKey c he (by decide) (data t g).fwd
  have o:=r.en.reached.authorized.1.state.mounted.st.armed.ready.side
  have sign : Decode.side s.line i=(if s.line.desk.s.g.pos i then 0 else 1):=by
    unfold Decode.side
    split
    next m=>rw [o.1 i m];rfl
    next m=>rw [o.2 i ((List.mem_append.mp a).resolve_left m)];rfl
  rw [sign] at row
  have l:=askSwap _ row pitch hr
  have u:=askSwap _ row hr pitch
  dsimp only
  cases h : s.line.desk.s.g.pos i <;> rw [h] at row l u <;> exact ⟨l,u,last,row⟩


theorem directValuesWeak (r : Weak T inp sc s name S X H n top Q V M D₀ m K)
    (data : ∀i∈s.line.desk.shelf.axes, Decode.Data H.main s.line name i)
    (w : Entry.Wired H.main s.line.desk.s) (c : Const H.env)
    (child : atReg H.env B₀ (s.line.desk.s.g.block i)) (self : atReg H.env B₁ i)
    (other : atReg H.env B₂ (name j)) (clear : B₀≠.terms ∧ B₁≠.terms ∧ B₂≠.terms)
    (send : s.line.desk.s.g.role i=.plus)
    (prev : s.line.desk.s.prev (s.line.desk.s.g.block i)=some j)
    (swing : Bool) :
    let d:=if swing then i else s.line.desk.s.entry i
    let t:=if swing then s.line.desk.s.entry i else i
    let rev:=s.line.desk.s.g.pos d
    let J:=spec (.project rev d j t)
    Values H (name J.row) (name J.col) (name t) rev (packet B₀ B₁ B₂ swing):=by
  have g:=r.en.reached.authorized.1.state.mounted.st.armed.ready.live
  have d:=g.live send
  have t:=g.bound _ (g.book.entrance send prev).1
  have e:=gateAtWeak r w c child clear.1 send
  have a:=askReg self clear.2.1
  have b:=askReg other clear.2.2
  cases swing
  · exact projectValuesWeak r data c e b a t d
  exact projectValuesWeak r data c a b e d t


theorem motionWeak (r : Weak T inp sc s name S X H n top Q V M D₀ m K)
    (meet : s.line.desk.meet=some (i,j)) (same : s.line.desk.ancestorAt i=s.line.desk.ancestorAt j)
    (act : arc s.line i j=response rev l c) :
    let a:=s.line.desk.s
    let d:=if rev then l else a.entry l
    let t:=if rev then a.entry l else l
    a.g.role l=.plus ∧ a.prev (a.g.block l)=some c ∧
    Motion s.line (direct s.line l c rev) (a.g.pos d) d c t:=by
  have st:=r.en.reached.authorized.1.state.mounted.st
  have g:=st.armed.ready.live
  have f:=g.routed st.armed.ready.active meet (g.forkRead meet same)
  unfold arc at act;rw [act] at f
  cases rev
  · cases f with
    | scrub d _ =>
      refine ⟨d.plus,d.parent,⟨rfl,rfl,rfl⟩,WordField.scrub _ _ _,?_,g.live d.plus⟩
      exact ((WordField.Gate.projection g st.armed.ready.side (i:=l)
        (z:=direct s.line l c false) (g.links _ _ d.plus d.parent)).resolve_left (by intro h;contradiction)).1
  cases f with
  | swing u d _ =>
    refine ⟨u.sends,u.parent,⟨rfl,rfl,rfl⟩,WordField.swing _ _ _,?_,g.bound _ u.marked.1⟩
    exact ((WordField.Gate.projection g st.armed.ready.side (i:=s.line.desk.s.entry l)
      (z:=direct s.line l c true) d).resolve_left (by intro h;contradiction)).1


theorem executeWeak (r₀ : Weak a.tab inp sc s name S X H n top Q V M D₀ m K)
    (d : Display C x X σ n) (fixed : Const H.env)
    (wts : Ix b→Word b) (buf : Buffer a.tab S (physical inp.n) (width inp.n) (directory a.tab inp.n) X)
    (high : directory a.tab inp.n+16*physical inp.n≤X.ix (header a.tab+1))
    (head : Small b (header a.tab+5))
    (loc : Lines b p (lane a front ex exit p e) prog) (pos : σ.pc.val=p)
    (eq : prog=fullProgram a front ex exit back) (inside : Inside a front ex exit n)
    (pre : Start prog inp (pack x X pc) n)
    (mtn : Motion s.line dst rev i j l)
    (v : Values H (name (proj rev i j l).row) (name (proj rev i j l).col) (name l) rev e)
    (room : Small b (n+bound a e inp.n 1)) :
    ∃Z G U t cost,
      Run C (env C inp wts) prog ⟨σ,H⟩ (.step (state C G (pack x Z (ex.edit .rank)))) cost ∧
      cost≤bound a e inp.n t ∧ t*(width inp.n)+FiveStore.width U≤FiveStore.width S+1 ∧
      Hold H G ∧ Start prog inp (pack x Z (ex.edit .rank)) (n+cost) ∧
      Buffer a.tab U (physical inp.n) (width inp.n) (directory a.tab inp.n) Z ∧
      Model dst name top U ∧
      Directory b (n+cost) (directory a.tab inp.n) (physical inp.n) Z dst name ∧
      X.ix (header a.tab+1)≤Z.ix (header a.tab+1) ∧
      (∀u,directory a.tab inp.n+11*physical inp.n≤u→u<X.ix (header a.tab+1)→Z.ix u=X.ix u):=by
  let J:=proj rev i j l
  let N:=physical inp.n
  let D:=directory a.tab inp.n
  have live:=r₀.en.reached.authorized.1.state.mounted.st.armed.ready.live
  have sp:=live.sparse
  have agree:=mtn.toStill.agree r₀.model.toIndexed
  have f:=mtn.fits r₀.model.toIndexed r₀.small
  have flag : J.border=false:=f.signed
  have rc:=sp.2 _ _ mtn.ok.pivot
  have sm (u : Nat) (mu : u∈s.line.desk.shelf.axes) : name u<N:=
    Nat.lt_of_lt_of_le (r₀.model.lt u mu) r₀.small
  have lo : 30<D+9*N:=by have:=StencilQuiet.low a.tab;unfold D directory;omega
  have fit : Small b (n+chargeRig N):=by
    unfold bound price at room; exact room.down (by unfold N;omega)
  have ad : (if rev then branch a front ex exit true else branch a front ex exit false)≤n:=by
    split <;> exact inside.mask _
  obtain ⟨Y,G,q,path,len,h,pre₀,b₀,rig,mr,mc,save,_⟩:=writeRig (I:=env C inp wts)
    d fixed buf high lo pre head loc pos v
    (sm _ (List.mem_append_left _ rc.1)) (sm _ (List.mem_append_right _ rc.2))
    (sm _ mtn.item) flag name ad fit
  have dest : (if rev then branch a front ex exit true else branch a front ex exit false)=
      maskPC a front ex exit (.project rev):=by cases rev <;>rfl
  rw [dest] at path pre₀
  obtain ⟨U,t,out,_,model,step,lt⟩:=mtn.outcome r₀.model sp buf.small
  obtain ⟨ready,_,_,_,_,act⟩:=r₀.en.reached.authorized
  have count : s.line.desk.shelf.axes.length≤N:=by
    have dims:=WordAudit.sizes r₀.en.legal
    have w : s.line.desk.shelf.axes.length≤6*PortController.grand inp:=(ready.state.bounded act).2
    unfold N;omega
  have axes:=(WordOrbit.Packed.high r₀.en.legal r₀.en.reached).2
  have dirY:=mtn.toStill.direct (WordContactView.directory (Y:=Y) r₀.dir sm axes count
    (fun i hi _=>save i (by have:=r₀.dir.lo;omega)))
  have p₁ : producer a (headPC front ex exit) J.rev J.border≤n:=by rw [flag];exact inside.first _
  have enough : Small b (n+bound a e inp.n t):=by
    unfold bound rankBill at *
    exact room.down (by have q:=Nat.mul_le_mul_right (StencilRepeat.fee a (physical inp.n)+256*(physical inp.n)^2) lt;omega)
  obtain ⟨put,site,rank⟩:=Portal.Track.three (s:=s.line) (a:=a) (front:=front) (out:=ex)
    (exit:=exit) (back:=back) f
  rw [←eq] at put site rank
  obtain ⟨Z,g,run,fee,bf,st,grow,kept⟩:=Portal.Track.commit sc C G wts put site rank sp r₀.model
    agree mtn.ok f dirY rig b₀ r₀.small mr mc pre₀ p₁ inside.rank out inside.done
    (by rw [bill];unfold bound at enough;exact enough.down (by omega))
  rw [bill] at fee
  have le : q+g≤bound a e inp.n t:=by unfold bound;omega
  have ar : (header a.tab+1)≤31 ∨ 31≤header a.tab+1:=by omega
  have guarded:=save (header a.tab+1) (by unfold header RollRowRoute.fence RollRowRoute.bank;omega)
  have trail (u : Nat) (lo : D+11*N≤u) (hi : u<X.ix (header a.tab+1)) : Z.ix u=X.ix u:=
    (kept _ lo (by rw [guarded];exact hi)).trans (save _ (by have h:=r₀.dir.lo;unfold D N at lo;omega))
  have dirZ:=WordContactView.directory (Y:=Z) r₀.dir sm axes count
    (fun i low hi=>trail i low (by omega))
  exact ⟨Z,G,U,t,q+g,path.append run,le,step,h,Track.startAt st (by omega)
    (inside.done.trans (by omega)),bf,model,mtn.toStill.direct (raiseDir (s:=s) dirZ (by omega)
      (enough.down (by omega))),by rw [guarded] at grow;exact grow,trail⟩


theorem directAtWeak (r : Weak a.tab inp sc s name S X H n top Q V M D₀ m K)
    (meet : s.line.desk.meet=some (i,j)) (same : s.line.desk.ancestorAt i=s.line.desk.ancestorAt j)
    (data : ∀i∈s.line.desk.shelf.axes, Decode.Data H.main s.line name i)
    (w : Entry.Wired H.main s.line.desk.s) (c₀ : Const H.env)
    (child : atReg H.env B₀ (s.line.desk.s.g.block l)) (self : atReg H.env B₁ l)
    (other : atReg H.env B₂ (name c)) (clear : B₀≠.terms ∧ B₁≠.terms ∧ B₂≠.terms)
    (act : arc s.line i j=response rev l c)
    (sel : packet B₀ B₁ B₂ rev∈menu)
    (loc : Lines b p (lane a front ex exit p (packet B₀ B₁ B₂ rev)) prog) :
    Directed s i j name H a front ex exit p prog:=by
  obtain ⟨send,prev,h⟩:=motionWeak r meet same act
  have v:=directValuesWeak r data w c₀ child self other clear send prev rev
  rw [←acting act] at h
  exact ⟨_,sel,_,_,_,_,h,v,loc⟩


theorem routedWeak (r : Weak a.tab inp sc s name S X H n top Q V M D₀ m K)
    (meet : s.line.desk.meet=some (i,j)) (same : s.line.desk.ancestorAt i=s.line.desk.ancestorAt j)
    (data : ∀i∈s.line.desk.shelf.axes, Decode.Data H.main s.line name i)
    (w : Entry.Wired H.main s.line.desk.s) (pins : Names H s X name n i j)
    (loc : Lines b p (block a front ex exit p alt) prog) :
    ∃u t,Run C I prog (atPC σ H p) (.step (atPC σ H u)) t ∧ t≤45 ∧
      ((u=alt ∧ arc s.line i j=.fuse) ∨ Directed s i j name H a front ex exit u prog):=by
  have act:=code r.en.reached.authorized.1.state.mounted.st.armed.ready.live meet same
  dsimp only at act
  have size : decideAt s.line i j≤4:=by
    rcases act with a|a|a|a|a <;> rw [a.1] <;> decide
  obtain ⟨u,t,go,bill,site⟩:=choose (I:=I) (C:=C) (σ:=σ) loc pins.route size pins.const
  obtain ⟨key₁,key₂,_,a₁,a₂⟩:=pins.roots i j meet
  refine ⟨u,t,go,bill,?_⟩
  rcases act with h|h|h|h|h <;> rw [h.1] at site
  · exact .inl ⟨site,h.2⟩
  · exact .inr (directAtWeak (rev:=true) r meet same data w pins.const key₁ pins.left a₂ (by decide)
      h.2 (.head _) site)
  · exact .inr (directAtWeak (rev:=false) r meet same data w pins.const key₁ pins.left a₂ (by decide)
      h.2 (.tail _ (.head _)) site)
  · exact .inr (directAtWeak (rev:=true) r meet same data w pins.const key₂ pins.right a₁ (by decide)
      h.2 (.tail _ (.tail _ (.head _))) site)
  exact .inr (directAtWeak (rev:=false) r meet same data w pins.const key₂ pins.right a₁ (by decide)
      h.2 (.tail _ (.tail _ (.tail _ (.head _)))) site)



theorem projectionWeak (r₀ : Weak a.tab inp sc s name S X H n top Q V M D₀ m K)
    (d : Display C x X σ n) (fixed : Const H.env)
    (wts : Ix b→Word b) (buf : Buffer a.tab S (physical inp.n) (width inp.n) (directory a.tab inp.n) X)
    (high : directory a.tab inp.n+64*physical inp.n+2≤X.ix (header a.tab+1))
    (head : Small b (header a.tab+5))
    (eq : prog=fullProgram a front ex exit back) (inside : Inside a front ex exit n)
    (pre : Start prog inp (pack x X pc) n)
    (job : Directed s i j name H a front ex exit p prog)
    (room : ∀e∈menu,Small b (n+bound a e inp.n 1)) :
    ∃Z G U t cost,
      Run C (env C inp wts) prog (atPC σ H p) (.step (state C G (pack x Z (ex.edit .rank)))) cost ∧
      (∃e∈menu,cost≤bound a e inp.n t) ∧
      Rank a ex prog inp (s.line.joining i j) name x X Z S U H G top (n+cost) t:=by
  obtain ⟨e,me,_,_,_,_,act,vals,loc⟩:=job
  have cap:=loc.cap
  have ok : Small b p:=cap.down (Nat.le_add_right ..)
  have disp : Display C x X (Ordinary.go σ p) n:=⟨d.fixed,d.data,d.out,d.low⟩
  obtain ⟨Z,G,U,t,cost,run,fee,net,held,st,bf,model,dr,hi,save⟩:=executeWeak r₀ disp fixed wts buf
    (by omega) head loc (idx_eq ok) eq inside pre act vals (room e me)
  exact ⟨_,_,_,_,_,run,⟨_,me,fee⟩,net,held,st,bf,model,dr,
    ⟨(save _ (by unfold Seal.slot;omega) (by unfold Seal.slot;omega)).trans r₀.archive.1,
    (save _ (by unfold Seal.slot;omega) (by unfold Seal.slot;omega)).trans r₀.archive.2⟩,hi,save⟩


structure PreparedWeak (T : TensorBlocks.Table) (inp : Input F P) (sc : Scalars P) (s : Sheet F P)
    (name : Nat→Nat) (S : FiveStore.Store F) (X : Tape F) (H G : File b)
    (n top : Nat) (Q : Slots) (V : Store) (M : Nat→Int) (D₀ : Nat→Nat) (m K i j : Nat) : Prop where
  live : Weak T inp sc s name S X G n top Q V M D₀ m K
  act : Names G s X name n i j
  mark : Marker.Stored G.main s.line
  data : ∀i∈s.line.desk.shelf.axes,Decode.Data G.main s.line name i
  wire : Entry.Wired G.main s.line.desk.s
  aux : G.aux=H.aux
  pages : Sweep.Preserved H G

variable {ex' : Exits}


theorem PreparedWeak.flags (z : PreparedWeak T inp sc s name S X H G n top Q V M D₀ m K i j)
    (m : Tint.Model H.main (physical inp.n) s.line.desk) (size : Small b 66) :
    Flags G.main (physical inp.n) s.line.desk:=by
  refine ⟨z.live.rows,z.live.live,z.wire,liftRole m ?_⟩
  intro p l u
  exact z.pages 8 (size.down (by decide)) p (size.down (by omega)) (by omega)


theorem refreshWeak (z : PreparedWeak T inp sc s name S X H G n top Q V M D₀ m K i j)
    (role : Tint.Model H.main (physical inp.n) s.line.desk)
    (meet : s.line.desk.meet=some (i,j)) (same : s.line.desk.ancestorAt i=s.line.desk.ancestorAt j)
    (direct : arc s.line i j ≠ .fuse)
    (carry : Hold G J) (sz : Small b (physical inp.n))
    (loc : Lines b p (renew p resume) prog)
    (len : index σ 1=physical inp.n) :
    ∃L t,Run C I prog (atPC σ J p) (.step (atPC σ L resume)) t ∧ t≤45+rotateFee (physical inp.n) ∧
      Persist J L ∧ Flags L.main (physical inp.n) (target s i j).line.desk:=by
  have live:=z.live.en.reached.authorized.1.state.mounted.st.armed.ready.live
  have act:=code live meet same
  dsimp only at act
  obtain ⟨loc₀,m⟩:=Sweep.split loc
  obtain ⟨left,right⟩:=Sweep.split m
  have c:=carry.keep z.act.const
  have g : Flags J.main (physical inp.n) s.line.desk:=by
    rw [carry.main];exact z.flags role c.space
  have small : ∀x,s.line.desk.s.g.role x=.plus→x∈s.line.desk.shelf.axes ∧ x<physical inp.n:=
    fun x m=>⟨live.live m,(WordOrbit.Packed.high z.live.en.legal z.live.en.reached).2 _ (live.live m)⟩
  obtain ⟨t,go,fee⟩:=splitAt (C:=C) (I:=I) (σ:=σ) loc₀
    (takeReg carry z.act.route (by decide)) c
  simp only [target,Sheet.next]
  rcases act with h|h|h|h|h <;> rw [h.1] at go
  · exact False.elim (direct h.2)
  · have a : arc s.line i j=response true i j:=h.2
    obtain ⟨send,_,_⟩:=motionWeak z.live meet same a
    obtain ⟨L,u,op,bill,pr,flags⟩:=rotated (C:=C) (I:=I) (p:=p+5) left g c len sz
      (takeReg carry z.act.left (by decide)) (by decide) send small j
    rw [acting a]
    exact ⟨L,_,go.append op,by omega,pr,flags⟩
  · have a : arc s.line i j=response false i j:=h.2
    rw [acting a]
    exact ⟨J,t,go,by omega,.refl,g.rows,g.active,g.gate,g.role⟩
  · have a : arc s.line i j=response true j i:=h.2
    obtain ⟨send,_,_⟩:=motionWeak z.live meet same a
    obtain ⟨L,u,op,bill,pr,flags⟩:=rotated (C:=C) (I:=I) (p:=p+15) right g c len sz
      (takeReg carry z.act.right (by decide)) (by decide) send small i
    rw [acting a]
    exact ⟨L,_,go.append op,by omega,pr,flags⟩
  have a : arc s.line i j=response false j i:=h.2
  rw [acting a]
  exact ⟨J,t,go,by omega,.refl,g.rows,g.active,g.gate,g.role⟩


open Sweep
theorem preparedWeak (r : Weak T inp sc s name S X H n top Q V M D₀ m K)
    (d : Display C x X σ n)
    (buf : Buffer T S (physical inp.n) (width inp.n) (directory T inp.n) X)
    (pin : Roots H s name X n s.line.desk.meet)
    (meet : s.line.desk.meet=some (i,j)) (same : s.line.desk.ancestorAt i=s.line.desk.ancestorAt j)
    (wire : Entry.Wired H.main s.line.desk.s)
    (tags : Virtual.StateOf H V M m (highRows inp) (highWidth inp) K L₀ R₀ N)
    (site : Sweep.Bound T b p prog) (pos : σ.pc.val=p) (room : Small b 66) (head : Small b (header T+5)) :
    ∃τ G t,Run C I prog ⟨σ,H⟩ (.step (atPC τ G (p+43))) t ∧
      t≤548+309*physical inp.n+409*s.book.cs.length ∧
      PreparedWeak T inp sc s name S X H G n top Q V M D₀ m K i j ∧ Display C x X τ n ∧
      Virtual.StateOf G V M m (highRows inp) (highWidth inp) K L₀ R₀ N:=by
  obtain ⟨L,a,z,mark,u,roots,mk,_,c⟩:=signedWeak (I:=I) r d buf pin site.first pos room (head.down (by omega))
  obtain ⟨η,y,d',st⟩:=Sweep.ready (I:=I) (H:=L) site.cursor (room.down (by decide)) r.dir.hi r.dir.cap head buf d
  obtain ⟨τ,A,k,v,cost,w,t⟩:=Prescan.scan (I:=I) site.scan r.dir d' r.model.toIndexed st z.rows c
  obtain ⟨fr,h,b₁,b₂⟩:=sustainWeak z roots mk w room
  obtain ⟨G,q,last,le,g,kv,names⟩:=unpackedWeak (I:=I) (C:=C) (σ:=Ordinary.go τ (p+38))
    fr meet same h b₁ b₂ site.last (idx_eq site.scan.room) room
  have sameGo : atPC (Ordinary.go τ (p+38)) G (p+38+5)=atPC τ G (p+43):=rfl
  rw [sameGo] at last
  have pages : Sweep.Preserved H G:=by
    intro e se f sf ne x
    rw [kv.main,w.same.gr _ se _ sf (by omega),mark.gr _ se _ sf (by omega)]
  have aux : G.aux=H.aux:=kv.aux.trans (w.aux.trans u)
  have other (k : Bank) (ne : k ≠ .gram) : G.main k=H.main k:=by
    rw [kv.main,w.same.other k ne,mark.other k ne]
  refine ⟨τ,G,_,a.append (y.append (v.append last)),by omega,
    ⟨g,names,by rw [kv.main];exact b₁,by rw [kv.main];exact b₂,
      Sweep.connected pages wire room,aux,pages⟩,t,g.bank.store,?_,by rw [aux];exact tags.aux⟩
  exact registry tags.tags (other _ (by decide)) (other _ (by decide))


#print axioms preparedWeak
end Flow
end WordRAM.Native.Consult.Track
