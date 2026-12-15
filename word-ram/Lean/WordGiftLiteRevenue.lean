import WordGiftLiteDispatch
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

open Bias.Account (Ledger)
open Bias.Account.Seeds (Kept)
open Low32.Salary.Gather (desc)
open PortController (grand)
variable {V' : Store} {M' : Nat→Int} {E₄ : File b}


theorem resumeRankWeak (z : PreparedWeak a.tab inp sc s name S X H G n top Q V M D₀ m K i j)
    (tags : Virtual.StateOf G V M m (highRows inp) (highWidth inp) K L₀ R₀ N)
    (role : Tint.Model H.main (physical inp.n) s.line.desk)
    (meet : s.line.desk.meet=some (i,j)) (same : s.line.desk.ancestorAt i=s.line.desk.ancestorAt j)
    (direct : arc s.line i j ≠ .fuse)
    (rank : Rank a ex prog inp (s.line.joining i j) name x X Z S U G J top limit t)
    (loc : Lines b (ex.edit .rank) (renew (ex.edit .rank) resume) prog)
    (fit : Small b limit) (low : resume≤limit) (C : Codec F f) (I : InputROM b f) :
    ∃B cost,Run C I prog (state C J (pack x Z (ex.edit .rank)))
      (.step (state C B (pack x Z resume))) cost ∧ cost≤45+rotateFee (physical inp.n) ∧
      Persist J B ∧
      NextOn a.tab inp sc (target s i j) name U Z B limit top V M m K C x prog resume L₀ R₀ N:=by
  have room:=z.act.const.space
  have d:=restored rank.start fit room C resume
  have len : index (lower b C (pack x Z resume)) 1=physical inp.n:=
    (d.fixed _ (room.down (by decide)) (.inl (by decide))).trans rank.buf.live.factors.dim
  have cap : Small b (physical inp.n):=by rw [←rank.buf.live.factors.dim];exact fit.down (rank.start.moves.2 1)
  obtain ⟨B,cost,run,fee,st,flags⟩:=refreshWeak (C:=C) (I:=I) z role meet same direct rank.hold cap loc len
  have keep:=stableTags tags rank.hold st
  have nxt : s.line.next=some (s.line.joining i j):=by
    simp only [Frontline.next,meet,ite_eq_left same]
  have fresh:=(changed z.live.en nxt).1
  refine ⟨B,cost,run,fee,st,⟨fresh,rank.archive,z.live.narrow.trans rank.high,z.live.small,rank.model,rank.dir,rank.buf,keep,flags,
    Track.startAt rank.start (Nat.le_refl _) low,d⟩⟩


theorem senderRowsWeak (p : Light H sc inp s V M m R (highWidth inp) K Q D₀)
    (u : Stayed s s') (up : m≤γ) (extension : ∀t<m,V' t=V t ∧ M' t=M t)
    (ledger : Ledger E₄ sc inp s' V' M' (desc (highWidth inp) (grand inp)) γ []) :
    Registers sc inp s' V' M' (realSlots Q E₄) γ (highWidth inp):=by
  refine ⟨?_,?_⟩
  · rw [u.wallet];exact shiftedEntry p.keys.orig up extension
  intro i
  obtain ⟨q,eq,h⟩:=(ledger.send i i.property (by simp)).1
  simp only [realSlots,eq,Int.natAbs_natCast]
  exact h.toResident


theorem gainedWeak (z : PreparedWeak T inp sc s name S X H G n top Q V M D₀ m K i j)
    (h : Hold G J) (d : Persist J B)
    (u : Stayed s s') (up : m≤γ) (extension : ∀t<m,V' t=V t ∧ M' t=M t)
    (ledger : Ledger E₄ sc inp s' V' M' (desc (highWidth inp) (grand inp)) γ [])
    (q : Kept B E₄)
    (tab : TripleTable E₄ V' M' γ (highRows inp) (highWidth inp) K) :
    Light E₄ sc inp s' V' M' γ (highRows inp) (highWidth inp) K (realSlots Q E₄) D₀:=by
  have p:=z.live.bank
  have pg (k : Nat) (sz : k≤66) (ne : k≠8) (e : k≠13) (a b : Nat) :
      get E₄.main .gram k a b=get G.main .gram k a b:=untouched h d q z.act.const.space k sz ne a b (.inl e)
  refine ⟨tab,senderRowsWeak p u up extension ledger,?_,?_,?_⟩
  · rw [untouched h d q z.act.const.space 13 (by decide) (by decide) 0 1 (by decide)];exact p.saved
  · unfold Salary.Roster.Journal.Placed
    rw [u.book,u.left,u.right]
    exact ⟨fun j mj=>(pg _ (by decide) (by decide) (by decide) _ _).trans (p.ordered.left j mj),
      fun j mj=>(pg _ (by decide) (by decide) (by decide) _ _).trans (p.ordered.right j mj),
      fun j mj=>(pg _ (by decide) (by decide) (by decide) _ _).trans (p.ordered.keys j mj),
      (pg _ (by decide) (by decide) (by decide) _ _).trans p.ordered.count⟩
  rw [u.book]
  exact ⟨fun k mk=>(pg _ (by decide) (by decide) (by decide) _ _).trans (p.mask.first k mk),
    fun k mk=>(pg _ (by decide) (by decide) (by decide) _ _).trans (p.mask.last k mk),
    fun k mk i mi=>(pg _ (by decide) (by decide) (by decide) _ _).trans (p.mask.bits k mk i mi)⟩





structure ReceiveWeak (T : TensorBlocks.Table) (inp : Input F P) (sc : Scalars P) (s : Sheet F P)
    (name : Nat→Nat) (U : FiveStore.Store F) (Z : Tape F) (H B : File b)
    (limit top : Nat) (Q : Slots) (V : Store) (M : Nat→Int) (D₀ : Nat→Nat) (m K : Nat) : Prop where
  mark : Marker.Stored B.main s.line
  high : ∀j, Small b j → j≠8 → ∀x y,get B.main .gram j x y=get H.main .gram j x y
  next : ∀(E : File b) (V' : Store) (M' : Nat→Int) (γ : Nat),
    m≤γ → (∀t<m,V' t=V t ∧ M' t=M t) →
    Ledger E sc inp s V' M' (desc (highWidth inp) (grand inp)) γ [] → Kept B E →
    TripleTable E V' M' γ (highRows inp) (highWidth inp) K →
    Weak T inp sc s name U Z E limit top (realSlots Q E) V' M' D₀ γ K


theorem acceptWeak (z : PreparedWeak T inp sc s name S X H G n top Q V M D₀ m K i j)
    (h : Hold G J) (d : Persist J B) (meet : s.line.desk.meet=some (i,j))
    (no : arc s.line i j ≠ .fuse)
    (r : NextOn T inp sc (target s i j) name U Z B limit top V M m K C x prog resume L₀ R₀ N) :
    ReceiveWeak T inp sc (target s i j) name U Z H B limit top Q V M D₀ m K:=by
  have sm:=z.act.const.space
  refine ⟨?_,?_,?_⟩
  · have a : Marker.Stored B.main s.line:=by
      intro i mi
      rw [d.pages 8 (sm.down (by decide)) 18 (sm.down (by decide)) (by decide),h.main]
      exact z.mark _ mi
    simp only [target,Sheet.next,←Frontline.sameFuse,Frontline.fuseAt]
    change Marker.Stored _ ⟨(arc s.line i j).apply _ _ _ _,(arc s.line i j).next _ _ _ _,_⟩
    cases eq:arc s.line i j with
    | fuse=>contradiction
    | swing | scrub=>exact fun i mi=>a i mi
  · intro j sj ne x y
    have u : Small b (idx b x).val:=(idx b x).isLt
    have eq : idx b (idx b x).val=idx b x:=Fin.ext (idx_eq u)
    have t:=d.pages j sj _ u (.inl ne) y
    rw [h.main,z.pages j sj _ u (.inl ne)] at t
    simpa only [get,eq] using t
  intro E V' M' γ le ext led kept tab
  have f:=keptFlags r.roles kept sm
  exact ⟨r.fresh,r.pane,r.field,r.small,r.archive,r.narrow,
    gainedWeak z h d (stays meet no) le ext led kept tab,f.rows,f.active⟩


theorem issueDirectWeak (r : Weak a.tab inp sc s name S X H n top Q V M D₀ m K)
    (d : Display C x X σ n) (wts : Ix b→Word b)
    (buf : Buffer a.tab S (physical inp.n) (width inp.n) (directory a.tab inp.n) X)
    (pin : Roots H s name X n s.line.desk.meet)
    (meet : s.line.desk.meet=some (i,j)) (same : s.line.desk.ancestorAt i=s.line.desk.ancestorAt j)
    (direct : arc s.line i j≠.fuse)
    (w : Entry.Wired H.main s.line.desk.s)
    (tags : Virtual.StateOf H V M m (highRows inp) (highWidth inp) K L₀ R₀ N)
    (colors : Tint.Model H.main (physical inp.n) s.line.desk)
    (high : directory a.tab inp.n+64*physical inp.n+2≤X.ix (header a.tab+1))
    (pos : σ.pc.val=q)
    (word : Small b 66) (head : Small b (header a.tab+5))
    (site : Sweep.Bound a.tab b q prog)
    (loc : Lines b (q+43) (block a front ex exit (q+43) alt) prog)
    (reload : Lines b (ex.edit .rank) (renew (ex.edit .rank) resume) prog)
    (eq : prog=fullProgram a front ex exit back) (inside : Inside a front ex exit n)
    (pre : Start prog inp (pack x X pc) n) (low : resume≤n)
    (room : ∀e∈menu,Small b (n+bound a e inp.n 1)) :
    ∃Z B U l cost limit,Run C (env C inp wts) prog ⟨σ,H⟩ (.step (state C B (pack x Z resume))) cost ∧
      (∃e∈menu,cost≤scanBill (physical inp.n) s.book.cs.length+bound a e inp.n l+
        (45+rotateFee (physical inp.n))) ∧
      l*width inp.n+FiveStore.width U≤FiveStore.width S+1 ∧
      n≤limit ∧ limit≤n+cost ∧ X.ix (header a.tab+1)≤Z.ix (header a.tab+1) ∧
      (∀u,directory a.tab inp.n+11*physical inp.n≤u→u<X.ix (header a.tab+1)→Z.ix u=X.ix u) ∧
      NextOn a.tab inp sc (target s i j) name U Z B limit top V M m K C x prog resume L₀ R₀ N ∧
      ReceiveWeak a.tab inp sc (target s i j) name U Z H B limit top Q V M D₀ m K:=by
  obtain ⟨τ,G,n₀,ready,m₀,pr,display,kept⟩:=preparedWeak (I:=env C inp wts) r d buf pin meet same w tags site pos word head
  obtain ⟨_,n₁,dispatch,m₁,route⟩:=routedWeak (C:=C) (I:=env C inp wts) (σ:=τ)
    pr.live meet same pr.data pr.wire pr.act loc
  have job:=route.resolve_left (fun h=>direct h.2)
  obtain ⟨Z,J,U,l,n₂,compute,⟨e,me,m₂⟩,rank⟩:=projectionWeak pr.live display pr.act.const wts buf high head
    eq inside pre job room
  have fit : Small b (n+n₂):=rank.dir.cap
  obtain ⟨B,n₃,endAt,m₃,st,post⟩:=resumeRankWeak pr kept colors meet same direct rank reload
    fit (by omega) C (env C inp wts)
  exact ⟨Z,B,U,l,_,n+n₂,ready.append (dispatch.append (compute.append endAt)),⟨e,me,by unfold scanBill;omega⟩,
    rank.fee,by omega,by omega,rank.high,rank.same,post,acceptWeak pr rank.hold st meet direct post⟩



theorem paidDirectWeak (r : Weak a.tab inp sc s name S X H n top Q V M D₀ m K)
    (d : Display C x X σ n) (wts : Ix b→Word b)
    (buf : Buffer a.tab S (physical inp.n) (width inp.n) (directory a.tab inp.n) X)
    (pin : Roots H s name X n s.line.desk.meet)
    (meet : s.line.desk.meet=some (i,j)) (same : s.line.desk.ancestorAt i=s.line.desk.ancestorAt j)
    (direct : arc s.line i j≠.fuse)
    (w : Entry.Wired H.main s.line.desk.s)
    (tags : Virtual.StateOf H V M m (highRows inp) (highWidth inp) K L₀ R₀ N)
    (colors : Tint.Model H.main (physical inp.n) s.line.desk)
    (high : directory a.tab inp.n+64*physical inp.n+2≤X.ix (header a.tab+1))
    (pos : σ.pc.val=Bridge.startAt a.tab front rest)
    (word : Small b 66) (head : Small b (header a.tab+5))
    (eq : prog=atlas a front rest ex exit alt resume suffix back)
    (cap : Small b ((deck a front rest (adjust a.tab front rest ex) exit alt
      (returnTo a.tab front rest resume suffix)).length+140)) (stop : Small b exit)
    (size : prog.length≤n)
    (pre : Start prog inp (pack x X pc) n) (low : resume≤n)
    (room : ∀e∈menu,Small b (n+bound a e inp.n 1)) :
    ∃Z B U l cost limit,Run C (env C inp wts) prog ⟨σ,H⟩ (.step (state C B (pack x Z resume))) cost ∧
      (∃e∈menu,cost≤scanBill (physical inp.n) s.book.cs.length+bound a e inp.n l+
        (45+rotateFee (physical inp.n))) ∧
      l*width inp.n+FiveStore.width U≤FiveStore.width S+1 ∧
      n≤limit ∧ limit≤n+cost ∧ X.ix (header a.tab+1)≤Z.ix (header a.tab+1) ∧
      (∀u,directory a.tab inp.n+11*physical inp.n≤u→u<X.ix (header a.tab+1)→Z.ix u=X.ix u) ∧
      NextOn a.tab inp sc (target s i j) name U Z B limit top V M m K C x prog resume L₀ R₀ N ∧
      ReceiveWeak a.tab inp sc (target s i j) name U Z H B limit top Q V M D₀ m K:=by
  let e:=adjust a.tab front rest ex
  let m:=returnTo a.tab front rest resume suffix
  let f:=deck a front rest e exit alt m
  let o:={e with appeal:=front.length}
  have hit:=seatRenew (back:=back) cap
  have loc:=positioned (back:=back) cap
  have site:=(Bridge.installed a e exit front rest (extend a front rest e exit alt m) back cap stop).2
  have expr : prog=image a front rest (adjust a.tab front rest ex) exit alt
      (returnTo a.tab front rest resume suffix) back:=eq
  change Sweep.Bound _ _ _ (image a front rest (adjust a.tab front rest ex) exit alt
      (returnTo a.tab front rest resume suffix) back) at site
  rw [←expr] at hit loc site
  have stop₀ : o.edit .rank≤n:=by
    exact (Nat.le_of_lt (noVacant hit)).trans size
  have ins : Inside a f o exit n:=interior a f back o exit
    (show (atlas a front rest ex exit alt resume suffix back).length≤n by rw [←eq];exact size) stop₀
  exact issueDirectWeak r d wts buf pin meet same direct w tags colors high pos word head site loc hit
    (back:=back) eq ins pre low room


#print axioms paidDirectWeak
end Flow
end WordRAM.Native.Consult.Track
