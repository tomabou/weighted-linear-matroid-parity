import WordGiftGrow
import WordGiftBundle
import WordHighWeak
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


theorem evaluateWeak (r : Weak T inp sc s name S X H n top Q V M D₀ m K)
    (meet : s.line.desk.meet=some (i,j))
    (mark : Marker.Stored H.main s.line) (c : Const ρ)
    (a : atReg ρ .inner (s.line.desk.s.g.block i)) (l : atReg ρ .blk i)
    (b₀ : atReg ρ .outer (s.line.desk.s.g.block j)) (t : atReg ρ .hit j) :
    ∃p,Eval H.main ρ which (decideAt s.line i j) p ∧ p≤400:=by
  have v:=r.en.reached.authorized.1.state.mounted.st.armed.ready.live
  obtain ⟨_,x₀,y₀⟩:=(v.found meet).1
  have room:=(WordOrbit.Packed.high r.en.legal r.en.reached).2
  have si:=room i (v.live x₀)
  have sj:=room j (v.live y₀)
  have hi:=r.dir.hi
  have jn : Reads H.main ρ which (decideAt s.line i j):=by
    unfold which decideAt
    apply (equality r.live x₀ c a t sj).ite
    · intro yes; rw [ite_eq_left (_root_.of_decide_eq_true yes)]
      exact picked mark c (v.live x₀) a l (r.live.room _ x₀) (r.dir.cap.down (by omega)) (by decide) (by decide)
    intro no;rw [ite_eq_right (_root_.of_decide_eq_false no)]
    apply (equality r.live y₀ c b₀ l si).ite
    · intro yes;rw [ite_eq_left (_root_.of_decide_eq_true yes)]
      exact picked mark c (v.live y₀) b₀ t (r.live.room _ y₀) (r.dir.cap.down (by omega)) (by decide) (by decide)
    intro no';rw [ite_eq_right (_root_.of_decide_eq_false no')]
    exact .zero
  obtain ⟨p,e,fee⟩:=jn
  exact ⟨p,e,fee.trans (by decide)⟩


theorem unpackedWeak (r : Weak T inp sc s name S X H n top Q V M D₀ m K)
    (meet : s.line.desk.meet=some (i,j))
    (same : s.line.desk.ancestorAt i=s.line.desk.ancestorAt j)
    (pinned : Roots H s name X n s.line.desk.meet)
    (mark : Marker.Stored H.main s.line)
    (data : ∀i∈s.line.desk.shelf.axes,Decode.Data H.main s.line name i)
    (site : Lines b p unpack prog) (pos : σ.pc.val=p) (room : Small b 66) :
    ∃G t, Run C I prog ⟨σ,H⟩ (.step (atPC σ G (p+5))) t ∧ t≤496 ∧
      Weak T inp sc s name S X G n top Q V M D₀ m K ∧ Keeps H G ∧
      Names G s X name n i j:=by
  let A:=WordBootGate.save H .labels 1
  let B:=WordBootGate.save A .scale (-1)
  let D:=WordBootGate.save B .blk i
  let E:=WordBootGate.save D .hit j
  let J:=WordBootGate.save E .old (decideAt s.line i j)
  have a : Fits b 1:=room.down (show (1:Int).natAbs≤66 by decide)
  have d : Fits b (-1):=room.down (show (-1:Int).natAbs≤66 by decide)
  have cap : Small b (p+5):=site.cap
  have t₀:=litAt (C:=C) (I:=I) (σ:=σ) (H:=H) (dst:=.labels)
    (cap.down (show p≤p+5 by omega)) (site.line 0 (by decide)) a
  have t₁:=litAt (C:=C) (I:=I) (σ:=σ) (H:=A) (dst:=.scale)
    (cap.down (show p+1≤p+5 by omega)) (site.line 1 (by decide)) d
  have c : Const B.env:=⟨ownEnv H .labels a,ownEnv A .scale d,room⟩
  have v:=r.en.reached.authorized.1.state.mounted.st.armed.ready.live
  obtain ⟨_,hp,hq⟩:=(v.found meet).1
  obtain ⟨l,w,_,u₁,u₂⟩:=pinned i j meet
  have ai:= (data i (v.live hp)).inv
  have aj:= (data j (v.live hq)).inv
  have fi : Fits b i:=by rw [←ai];exact Subtype.property _
  have fj : Fits b j:=by rw [←aj];exact Subtype.property _
  have readI : Eval B.main B.env (fetch8 12 (.reg .ti)) i 44:=by
    rw [←ai]
    exact .load (c.literal _ (by decide)) (c.literal _ (by decide)) (var_read (show atReg B.env .ti (name i) from u₁))
  have readJ : Eval D.main D.env (fetch8 12 (.reg .tj)) j 44:=by
    rw [←aj];have c' : Const D.env:=⟨c.one,c.neg,room⟩
    exact .load (c'.literal _ (by decide)) (c'.literal _ (by decide)) (var_read (show atReg D.env .tj (name j) from u₂))
  have t₂:=compAt (C:=C) (I:=I) (σ:=σ) (H:=B) (r:=.blk)
    (cap.down (show p+2≤p+5 by omega)) (site.line 2 (by decide)) readI fi
  have t₃:=compAt (C:=C) (I:=I) (σ:=σ) (H:=D) (r:=.hit)
    (cap.down (show p+3≤p+5 by omega)) (site.line 3 (by decide)) readJ fj
  have ce : Const E.env:=⟨c.one,c.neg,room⟩
  have left : atReg E.env .blk i:=ownEnv B .blk fi
  have right : atReg E.env .hit j:=ownEnv D .hit fj
  obtain ⟨k,e,le⟩:=evaluateWeak r meet mark ce l left w right
  have fit : Fits b (decideAt s.line i j):=by
    apply room.down
    rcases code v meet same with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩ <;> rw [h] <;> decide
  have t₄:=compAt (C:=C) (I:=I) (σ:=σ) (H:=E) (r:=.old)
    (cap.down (show p+4≤p+5 by omega)) (site.line 4 (by decide)) e fit
  have start : atPC σ H p=⟨σ,H⟩:=by
    rw [←pos];simp only [atPC,Ordinary.go,show idx b σ.pc.val=σ.pc from Fin.ext (idx_eq σ.pc.isLt)]
  have fr : Keeps H J:=⟨rfl,rfl,rfl,rfl⟩
  rw [start] at t₀
  exact ⟨J,_,.more t₀ (.more t₁ (.more t₂ (.more t₃ (.one t₄)))),by omega,r.restore fr,fr,
    pinned,left,right,ownEnv E .old fit,c.one,c.neg,room⟩


theorem markFrameWeak (r : Weak T inp sc s name S X H n top Q V M D₀ m K)
    (y : Mem b) (a : Chrono.Frame H.main y 8 18) (room : Small b 66) :
    Weak T inp sc s name S X {H with main:=y} n top Q V M D₀ m K:=by
  have z:=r.bank.store
  have k:=r.bank.ordered
  have h:=r.bank.mask
  have g:=far (G:={H with main:=y}) a room
  have e (i j : Nat) (le : i≤14) :
      get y .gram 8 i j=get H.main .gram 8 i j:=
    a.gr _ (room.down (by decide)) _ (room.down (by omega)) (.inr (by omega)) j
  refine ⟨r.en,r.dir,r.model,r.small,r.archive,r.narrow,
    ⟨⟨z.br,z.bw,z.aux,?_,z.norm,z.size⟩,r.bank.keys,
      (g 13 (by decide) (by decide) _ _).trans r.bank.saved,
      ⟨fun _ mi=>(g 14 (by decide) (by decide) _ _).trans (k.left _ mi),
       fun _ mi=>(g 14 (by decide) (by decide) _ _).trans (k.right _ mi),
       fun _ mi=>(g 14 (by decide) (by decide) _ _).trans (k.keys _ mi),
       (g 5 (by decide) (by decide) _ _).trans k.count⟩,
      ⟨fun _ mi=>(g 2 (by decide) (by decide) _ _).trans (h.first _ mi),
       fun _ mi=>(g 2 (by decide) (by decide) _ _).trans (h.last _ mi),
       fun _ mi _ mj=>(g 7 (by decide) (by decide) _ _).trans (h.bits _ mi _ mj)⟩⟩,
    fun _ hi=>(e 0 _ (by decide)).trans (r.rows _ hi),⟨?_,?_,r.live.room⟩⟩
  · intro i mi
    change get y .digit _ _ _=_
    unfold get;rw [a.other .digit (by decide)];exact z.main _ mi
  · intro i mi
    change 0≤get y .gram 8 4 i
    rw [e 4 i (by decide)]
    exact r.live.toTable i mi
  intro i mi
  change Relay.parent y _=_
  unfold Relay.parent Relay.key;rw [e 4 _ (by decide)];exact r.live.valid _ mi


theorem signedWeak (r : Weak T inp sc s name S X H n top Q V M D₀ m K)
    (d : Display C x X σ n)
    (buf : Buffer T S (physical inp.n) (width inp.n) (directory T inp.n) X)
    (pin : Roots H s name X n s.line.desk.meet)
    (site : Lines b p (startMark T) prog) (pos : σ.pc.val=p) (room : Small b 66) (head : Small b (header T)) :
    ∃G,Run C I prog ⟨σ,H⟩ (.step (atPC σ G (p+4))) (45+79*physical inp.n+409*s.book.cs.length) ∧
      Weak T inp sc s name S X G n top Q V M D₀ m K ∧
      Chrono.Frame H.main G.main 8 18 ∧ G.aux=H.aux ∧
      Roots G s name X n s.line.desk.meet ∧ Marker.Stored G.main s.line ∧ atReg G.env .terms (physical inp.n) ∧ Const G.env:=by
  let A:=WordBootGate.save H .labels 1
  let B:=WordBootGate.save A .scale (-1)
  let G:=WordBootGate.save B .terms (physical inp.n)
  have dim : labelAt σ (.reg (header T))=physical inp.n:=
    (d.fixed _ head (.inr (.inr (StencilQuiet.low T)))).trans buf.live.dim
  have a : Fits b 1:=room.down (show (1:Int).natAbs≤66 by decide)
  have e : Fits b (-1):=room.down (show (-1:Int).natAbs≤66 by decide)
  have cap : Small b (p+4):=site.cap
  have t₀:=litAt (C:=C) (I:=I) (σ:=σ) (H:=H) (dst:=.labels)
    (cap.down (show p≤p+4 by omega)) (site.line 0 (by change 0<4;decide)) a
  have t₁:=litAt (C:=C) (I:=I) (σ:=σ) (H:=A) (dst:=.scale)
    (cap.down (show p+1≤p+4 by omega)) (site.line 1 (by change 1<4;decide)) e
  have t₂:=captureAt (C:=C) (I:=I) (σ:=σ) (H:=B) (dst:=.terms) (a:=.reg (header T))
    (cap.down (show p+2≤p+4 by omega)) (site.line 2 (by change 2<4;decide))
  rw [dim] at t₂
  have c : Const G.env:=⟨ownEnv H .labels a,ownEnv A .scale e,room⟩
  have sn:=r.dir.cap.down (show physical inp.n≤n by have:=r.dir.hi;omega)
  have len : atReg G.env .terms (physical inp.n):=ownEnv B .terms (nat_fits sn)
  have keys : Marker.Keys G.main s.book.cs:=⟨r.bank.ordered.count,r.bank.ordered.keys⟩
  have sp:=cap.down (show p+3≤p+4 by omega)
  have fetch : Native.fetch prog (Ordinary.go σ (p+3))=.execute false Marker.mark:=by
    unfold Native.fetch;change prog.getD (idx b (p+3)).val _=_
    rw [idx_eq sp,site.line 3 (by change 3<4;decide)];rfl
  obtain ⟨y,run,fr,mk⟩:=Marker.native (codec:=C) (I:=I) (file:=G)
    c len r.rows r.bank.mask keys (WordOrbit.Packed.high r.en.legal r.en.reached).2
    r.en.reached.authorized.1 fetch
  have h₀ : atPC σ H p=⟨σ,H⟩:=by
    rw [←pos];simp only [atPC,Ordinary.go,show idx b σ.pc.val=σ.pc from Fin.ext (idx_eq σ.pc.isLt)]
  have h₃ : Ordinary.next (Ordinary.go σ (p+3))=Ordinary.go σ (p+4):=by
    simp only [Ordinary.next,Ordinary.go,idx_eq sp]
  rw [h₀] at t₀
  rw [h₃] at run
  have v : Keeps H G:=⟨rfl,rfl,rfl,rfl⟩
  rw [show 45+79*physical inp.n+409*s.book.cs.length=
    1+(1+(3+(40+79*physical inp.n+409*s.book.cs.length))) by omega]
  exact ⟨_,.more t₀ (.more t₁ (.more t₂ run)),markFrameWeak (r.restore v) y fr room,fr,rfl,pin,mk,len,c⟩


namespace Sweep
theorem scanFrameWeak (r : Weak T inp sc s name S X H n top Q V M D₀ m K)
    (y : Mem b) (a : Decode.Pad H.main y) (room : Small b 66) :
    Weak T inp sc s name S X {H with main:=y} n top Q V M D₀ m K:=by
  have z:=r.bank.store
  have k:=r.bank.ordered
  have h:=r.bank.mask
  have g:=far (G:={H with main:=y}) a room
  have e (i j : Nat) (le : i≤4) :
      get y .gram 8 i j=get H.main .gram 8 i j:=
    a.gr _ (room.down (by decide)) _ (room.down (by omega)) (.inr (.inl (by omega))) j
  refine ⟨r.en,r.dir,r.model,r.small,r.archive,r.narrow,
    ⟨⟨z.br,z.bw,z.aux,?_,z.norm,z.size⟩,r.bank.keys,
      (g 13 (by decide) (by decide) _ _).trans r.bank.saved,
      ⟨fun _ mi=>(g 14 (by decide) (by decide) _ _).trans (k.left _ mi),
       fun _ mi=>(g 14 (by decide) (by decide) _ _).trans (k.right _ mi),
       fun _ mi=>(g 14 (by decide) (by decide) _ _).trans (k.keys _ mi),
       (g 5 (by decide) (by decide) _ _).trans k.count⟩,
      ⟨fun _ mi=>(g 2 (by decide) (by decide) _ _).trans (h.first _ mi),
       fun _ mi=>(g 2 (by decide) (by decide) _ _).trans (h.last _ mi),
       fun _ mi _ mj=>(g 7 (by decide) (by decide) _ _).trans (h.bits _ mi _ mj)⟩⟩,
    fun _ hi=>(e 0 _ (by decide)).trans (r.rows _ hi),⟨?_,?_,r.live.room⟩⟩
  · intro i mi
    change get y .digit _ _ _=_
    unfold get;rw [a.other .digit (by decide)];exact z.main _ mi
  · intro i mi
    change 0≤get y .gram 8 4 i
    rw [e 4 i (by decide)]
    exact r.live.toTable i mi
  intro i mi
  change Relay.parent y _=_
  unfold Relay.parent Relay.key;rw [e 4 _ (by decide)];exact r.live.valid _ mi



theorem sustainWeak (r : Weak T inp sc s name S X H n top Q V M D₀ m K)
    (pin : Roots H s name X n s.line.desk.meet) (mk : Marker.Stored H.main s.line)
    (h : Prescan.Progress H G (physical inp.n) (physical inp.n) s.line name)
    (room : Small b 66) :
    Weak T inp sc s name S X G n top Q V M D₀ m K ∧ Roots G s name X n s.line.desk.meet ∧
      Marker.Stored G.main s.line ∧ ∀i∈s.line.desk.shelf.axes,Decode.Data G.main s.line name i:=by
  have k:=h.fresh
  refine ⟨(scanFrameWeak r G.main h.same room).restore
    ⟨rfl,h.aux,k _ (by decide) (by decide) (by decide),k _ (by decide) (by decide) (by decide)⟩,?_,?_,?_⟩
  · intro i j a
    unfold Pointers at *
    simp only [atReg, k .inner (by decide) (by decide) (by decide), k .outer (by decide) (by decide) (by decide),
      k .seen (by decide) (by decide) (by decide), k .dig (by decide) (by decide) (by decide),
      k .ti (by decide) (by decide) (by decide), k .tj (by decide) (by decide) (by decide)]
    exact pin i j a
  · exact fun i mi => (h.same.gr 8 (room.down (by decide)) 18 (room.down (by decide))
      (.inr (.inr (by decide))) _).trans (mk i mi)
  exact fun i mi=>h.partials _ ((WordOrbit.Packed.high r.en.legal r.en.reached).2 _ mi) mi


#print axioms sustainWeak
end Sweep
end WordRAM.Native.Consult.Track
