import WordGrowWarm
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

variable {R₀' L₀':Nat}


namespace Warm
open WordAudit.Clock.Agenda.Send (Remaining)
open WordRAM.FieldCPU.ContactSeed.CopyMap (History)
variable {e:Exits} {out:Nat} {extra:List Code}
structure Proof (h:Mem b) (N:Nat) (s:Sheet F P) (i j r:Nat):Prop where
  cache:Cache h (event s.line i j r)
  forest:Double.Forest h N (event s.line i j r)
  gate:Entry.Wired h s.line.desk.s
  role:Tint.Model h N s.line.desk
theorem execute (C : Codec F f) (weights : Ix b→Word b)
    (en : Enabled a.tab sc inp s) (ch : Charge s i j r name top (physical inp.n) D₁ E₅)
    (meet : s.line.desk.meet=some (i,j)) (same : s.line.desk.ancestorAt i=s.line.desk.ancestorAt j)
    (arcF : arc s.line i j=.fuse)
    (tr : Tracked inp s D₁) (step : Debit en.reached.authorized.1 D₁ (target s i j) E₅ .edit)
    (c:Const H.env) (left:atReg H.env .blk i) (right:atReg H.env .hit j)
    (bl : atReg H.env .blocks R₀') (wi : atReg H.env .width L₀')
    (src:Cargo H.main (physical inp.n) s name top)
    (flags : Flags H.main (physical inp.n) s.line.desk)
    (model : Model s.line name top S)
    (dir : Directory b n D (physical inp.n) X s.line name)
    (st : Start prog inp (pack x X p) n) (disp : Display C x X σ n)
    (buf : Buffer a.tab S (physical inp.n) (width inp.n) D X)
    (head : header a.tab+5≤D) (sp : D+16*physical inp.n≤X.ix (header a.tab+1))
    (rom : ROM a b n pc (physical inp.n) prog)
    (room : ∀z,z*width inp.n≤FiveStore.width S+1+reward E₅ →
      Small b (n+price a inp.n (marks (physical inp.n) s.line i j).length z)) :
    ∃Z B U t cost,
      let z:=n+price a inp.n (marks (physical inp.n) s.line i j).length t
      Run C (env C inp weights) prog (atPC σ H pc) (.step (state C B (pack x Z (rom.front.length+20)))) cost ∧
      cost≤price a inp.n (marks (physical inp.n) s.line i j).length t+265 ∧
      t*width inp.n+FiveStore.width U+reward D₁≤FiveStore.width S+1+reward E₅ ∧
      Z.ix 19=physical inp.n ∧ Proof B.main (physical inp.n) s i j r ∧
      SealAfter H B (physical inp.n) s i j top R₀' L₀' ∧ Start prog inp (pack x Z (rom.front.length+20)) z ∧
      Buffer a.tab U (physical inp.n) (width inp.n) D Z ∧
      Model (s.line.joining i j) (next s i j name top) (top+2) U ∧
      Directory b z D (physical inp.n) Z (s.line.joining i j) (next s i j name top) ∧
      X.ix (header a.tab+1)≤Z.ix (header a.tab+1) ∧
      ∀u,D+16*physical inp.n≤u→u<X.ix (header a.tab+1)→Z.ix u=X.ix u:=by
  have sn:=dir.cap
  have hd:=dir.hi
  have dim:index σ 1=physical inp.n:=
    (disp.fixed _ (c.space.down (by decide)) (.inl (by decide))).trans buf.live.factors.dim
  have size:Small b (physical inp.n+1):=sn.down (by have:=ch.space;omega)
  obtain ⟨G,g,r₀,k₀,armed⟩:=intake (C:=C) (I:=env C inp weights) en meet same ch.stem c left right src flags dim
    size rom.arm rom.names
  obtain ⟨sock⟩:=seatsAt rom.control sn ch
  have view:Display C x X (Ordinary.go σ (pc+13)) n:=⟨disp.fixed,disp.data,disp.out,disp.low⟩
  have pos:Small b (pc+13):=rom.names.cap
  have cargo:=armed.cargo
  obtain ⟨Z,J,U,t,u,r₁,k₁,pay,h,start,bf,mdl,d₁,n₁,grow,free⟩:=
    chain C weights en ch meet same arcF (valid en i j r) armed.arm.forest cargo.data armed.nm
      cargo.nums cargo.placed.count cargo.marker model dir st view buf head sp rom.control.rail (idx_eq pos)
      sock (fun l f=>(room l f).down (by unfold price;omega))
  have after:=room t (by omega)
  have cap:Small b (n+editPrice a inp.n (marks (physical inp.n) s.line i j).length t):=
    after.down (by unfold price;omega)
  have eq: index (lower b C (pack x Z rom.front.length)) 19=physical inp.n:=
    ((clean C start cap (c.space.down (by decide))).2 _ (c.space.down (by decide))).trans n₁
  have r:tracks J.main 0 (physical inp.n) (number s.line.desk):=by
    rw [h.main]
    exact fun k m=>armed.arm.links.rows k (by omega)
  have bh : atReg J.env .blocks R₀':=by
    unfold atReg;rw [h.same _ (by decide) (by decide) (by decide),armed.blocks];exact bl
  have wh : atReg J.env .width L₀':=by
    unfold atReg;rw [h.same _ (by decide) (by decide) (by decide),armed.width];exact wi
  have nm:=armed.nm
  obtain ⟨B,f,r₂,k₂,cache,stay,z⟩:=warm C (env C inp weights) en ch meet same arcF tr step
    (h.const nm.const) (h.reg nm.left (by decide) (by decide) (by decide))
    (h.reg nm.right (by decide) (by decide) (by decide))
    (h.reg nm.prev (by decide) (by decide) (by decide)) (h.reg nm.fresh (by decide) (by decide) (by decide))
    (h.reg nm.key (by decide) (by decide) (by decide)) (h.reg nm.gate (by decide) (by decide) (by decide))
    bh wh (by rw [h.main];exact cargo) r (by rw [h.main];exact armed.arm.live) size eq rom.front rom.tail
    (sn.down (by have:=rom.endAt;omega))
  rw [←rom.layout] at r₂
  have frames (l:Nat) (p:15≤l) (q:l≤19) (u:Nat):
      get B.main .gram 8 l u=get H.main .gram 8 l u:=by
    rw [stay.keep l p q u,h.main]
    exact armed.arm.same 8 (c.space.down (by decide)) _ (c.space.down (by omega)) (by omega) u
  have gate' : Entry.Wired B.main s.line.desk.s:=by
    intro j sj;unfold Entry.view;rw [frames 19 (by decide) (by decide)];exact flags.gate _ sj
  exact ⟨Z,B,U,t,_,(r₀.append r₁).append r₂,by unfold price;omega,pay,n₁,
    ⟨cache,stay.forest,gate',liftRole flags.role (fun p l u=>frames p l (by omega))⟩,
    z.old armed h,Track.startAt start (by unfold price;omega) (rom.endAt.trans (Nat.le_add_right _ _)),bf,mdl,
    up d₁ (fun _ _=>rfl) (by unfold price;omega) after,grow,free⟩
#print axioms execute
theorem fuse (C : Codec F f) (weights : Ix b→Word b)
    (en : Enabled a.tab sc inp s)
    (meet : s.line.desk.meet=some (i,j)) (same : s.line.desk.ancestorAt i=s.line.desk.ancestorAt j)
    (arcF : arc s.line i j=.fuse)
    (tr : Tracked inp s D₁) (allocated:WordOrbit.Address.Room inp D₁ top)
    (c:Const H.env) (left:atReg H.env .blk i) (right:atReg H.env .hit j)
    (bl : atReg H.env .blocks R₀') (wi : atReg H.env .width L₀')
    (src:Cargo H.main (physical inp.n) s name top)
    (flags : Flags H.main (physical inp.n) s.line.desk)
    (model : Model s.line name top S)
    (dir : Directory b n D (physical inp.n) X s.line name)
    (st : Start prog inp (pack x X p) n) (disp : Display C x X σ n)
    (buf : Buffer a.tab S (physical inp.n) (width inp.n) D X)
    (head : header a.tab+5≤D) (sp : D+16*physical inp.n≤X.ix (header a.tab+1))
    (image:prog=programAt a front rest back ex exit) (cap:prog.length≤n)
    (room:Small b (n+roomPrice a inp (FiveStore.width S))) :
    ∃r E Z B U cost,
      let z:=n+roomPrice a inp (FiveStore.width S)
      Debit en.reached.authorized.1 D₁ (target s i j) E .edit ∧
      WordOrbit.Address.Room inp E (top+2) ∧ Enabled a.tab sc inp (target s i j) ∧
      Run C (env C inp weights) prog (atPC σ H front.length)
        (.step (state C B (pack x Z (finishAt a front.length)))) cost ∧
      cost+FiveStore.width U*flushUnit a inp.n+reward D₁*guardPrice a inp.n≤
        flatPrice a inp.n +265+FiveStore.width S*flushUnit a inp.n+reward E*guardPrice a inp.n ∧
      s.line.desk.s.before (cell s.line i j)=some r ∧
      Z.ix 19=physical inp.n ∧ Proof B.main (physical inp.n) s i j r ∧
      SealAfter H B (physical inp.n) s i j top R₀' L₀' ∧
      Start prog inp (pack x Z (finishAt a front.length)) z ∧
      Buffer a.tab U (physical inp.n) (width inp.n) D Z ∧
      Model (s.line.joining i j) (next s i j name top) (top+2) U ∧
      Directory b z D (physical inp.n) Z (s.line.joining i j) (next s i j name top) ∧
      X.ix (header a.tab+1)≤Z.ix (header a.tab+1) ∧
      ∀u,D+16*physical inp.n≤u→u<X.ix (header a.tab+1)→Z.ix u=X.ix u:=by
  obtain ⟨r,E,step,fit,post,ch⟩:=charged en tr allocated model.toIndexed meet same arcF
  have limit:reward E≤12*grand inp:=by obtain ⟨_,v⟩:=step.next;exact v.rewardBound
  have loss:= (detachments ch (WordOrbit.Packed.high en.legal en.reached).2).2
  have hn:0<inp.n:=by have h:=ch.space;unfold physical at h;omega
  have bound (t:Nat) (ht:t*width inp.n≤FiveStore.width S+1+reward E):
      price a inp.n (marks (physical inp.n) s.line i j).length t≤roomPrice a inp (FiveStore.width S):=
    roomAt a hn _ _ _ _ _ (by omega) limit ht
  have placed : ∃z:ROM a b n front.length (physical inp.n) prog,z.front.length+20=finishAt a front.length:=by
    subst prog
    exact located a front rest back ex exit _ dir.cap cap
  obtain ⟨rom,pos⟩:=placed
  obtain ⟨Z,B,U,t,cost,path,bill,paid,n₁,proof,se,pre,bf,u,dr,high,keep⟩:=
    execute C weights en ch meet same arcF tr step c left right bl wi src flags model dir st disp buf head sp rom
      (fun t h=>room.down (Nat.add_le_add_left (bound _ h) _))
  rw [pos] at path pre
  have le:=Nat.add_le_add_left (bound t (by omega)) n
  have full:=earned a en ch paid (show price a inp.n (marks (physical inp.n) s.line i j).length t≤_ from Nat.le_refl _)
  exact ⟨r,E,Z,B,U,cost,step,fit,post,path,by omega,ch.stem,n₁,proof,se,
    Track.startAt pre le ((show finishAt a front.length≤n by rw [←pos];exact rom.endAt).trans
      (Nat.le_add_right _ _)),bf,u,up dr (fun _ _=>rfl) le room,high,keep⟩
#print axioms fuse
theorem route (C : Codec F f) (weights : Ix b→Word b)
    (res:Remaining a.tab inp sc s name S X H n top Q V M D₀ m K L₀ R₀)
    (names:Names H s X name n i j)
    (nums:Counter.Numbers H.main s top)
    (hist:History H.main s.book (physical inp.n))
    (routes:Chrono.Record.Data H.main (physical inp.n) s)
    (start:Start prog inp (pack x X p) n)
    (buf:Buffer a.tab S (physical inp.n) (width inp.n) (directory a.tab inp.n) X)
    (space:directory a.tab inp.n+physical inp.n*physical inp.n≤X.ix (header a.tab+1))
    (fits:prog.length≤n)
    (image:prog=programAt a front rest back ex exit)
    (room:Small b (n+roomPrice a inp (FiveStore.width S)))
    (meet : s.line.desk.meet=some (i,j)) (same : s.line.desk.ancestorAt i=s.line.desk.ancestorAt j)
    (arcF : arc s.line i j=.fuse)
    (tr : Tracked inp s D₁) (allocated:WordOrbit.Address.Room inp D₁ top) :
    ∃r E Z B U cost,
      let z:=n+roomPrice a inp (FiveStore.width S)
      let D:=directory a.tab inp.n
      Debit res.post.en.reached.authorized.1 D₁ (target s i j) E .edit ∧
      WordOrbit.Address.Room inp E (top+2) ∧ Enabled a.tab sc inp (target s i j) ∧
      Run C (env C inp weights) prog (atPC (lower b C (pack x X p)) H front.length)
        (.step (state C B (pack x Z (finishAt a front.length)))) cost ∧
      cost+FiveStore.width U*flushUnit a inp.n+reward D₁*guardPrice a inp.n≤
        flatPrice a inp.n +265+FiveStore.width S*flushUnit a inp.n+reward E*guardPrice a inp.n ∧
      s.line.desk.s.before (cell s.line i j)=some r ∧
      Z.ix 19=physical inp.n ∧ Proof B.main (physical inp.n) s i j r ∧
      Recovery H B inp s i j top V M m K ∧
      Start prog inp (pack x Z (finishAt a front.length)) z ∧
      Buffer a.tab U (physical inp.n) (width inp.n) D Z ∧
      Model (s.line.joining i j) (next s i j name top) (top+2) U ∧
      Directory b z D (physical inp.n) Z (s.line.joining i j) (next s i j name top) ∧
      X.ix (header a.tab+1)≤Z.ix (header a.tab+1) ∧
      ∀u,D+16*physical inp.n≤u→u<X.ix (header a.tab+1)→Z.ix u=X.ix u:=by
  have a₀:=res.post
  have v:=a₀.bank.store
  have src:Cargo H.main (physical inp.n) s name top:=
    ⟨nums,a₀.bank.ordered,res.mark,res.decoded,a₀.bank.mask,hist,res.active⟩
  have head:header a.tab+5≤directory a.tab inp.n:=by
    have ht:49≤header a.tab:=by unfold header RollRowRoute.fence RollRowRoute.bank RollRoute.base;omega
    unfold directory;omega
  have sp:directory a.tab inp.n+16*physical inp.n≤X.ix (header a.tab+1):=by
    have h:=WordAudit.sizes a₀.en.legal
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _).trans space
  obtain ⟨r,E,Z,B,U,cost,step,fit,post,path,bill,stem,n₁,proof,se,pre,bf,u,dr,high,keep⟩:=
    fuse C weights a₀.en meet same arcF tr allocated names.const names.left names.right
      v.br v.bw src res.flags a₀.model a₀.dir start (Spot.lowered C start a₀.dir.cap p)
      buf head sp image fits room
  exact ⟨r,E,Z,B,U,cost,step,fit,post,path,bill,stem,n₁,proof,recover se names.const.space routes v,pre,bf,u,dr,high,keep⟩
#print axioms route
theorem joint (C : Codec F f) (weights : Ix b→Word b)
    (res:Remaining a.tab inp sc s name S X H n top Q V M D₀ m K L₀ R₀)
    (names:Names H s X name n i j)
    (nums:Counter.Numbers H.main s top)
    (hist:History H.main s.book (physical inp.n))
    (routes:Chrono.Record.Data H.main (physical inp.n) s)
    (start:Start prog inp (pack x X p) n)
    (buf:Buffer a.tab S (physical inp.n) (width inp.n) (directory a.tab inp.n) X)
    (space:directory a.tab inp.n+physical inp.n*physical inp.n≤X.ix (header a.tab+1))
    (fits:prog.length≤n) (image:prog=Joint.code a front rest extra back ex e exit out resume)
    (room:Small b (n+wordCap a inp.n))
    (meet : s.line.desk.meet=some (i,j)) (same : s.line.desk.ancestorAt i=s.line.desk.ancestorAt j)
    (arcF : arc s.line i j=.fuse)
    (tr : Tracked inp s D₁) (allocated:WordOrbit.Address.Room inp D₁ top) :
    ∃r E Z B U cost,
      let z:=n+roomPrice a inp (FiveStore.width S)
      let D:=directory a.tab inp.n
      z≤n+wordCap a inp.n ∧ res.post.en.reached.authorized.1.step=some (target s i j) ∧
      Debit res.post.en.reached.authorized.1 D₁ (target s i j) E .edit ∧
      WordOrbit.Address.Room inp E (top+2) ∧ Enabled a.tab sc inp (target s i j) ∧
      Run C (env C inp weights) prog (atPC (lower b C (pack x X p)) H front.length)
        (.step (state C B (pack x Z (finishAt a front.length)))) cost ∧
      cost+FiveStore.width U*flushUnit a inp.n+reward D₁*guardPrice a inp.n≤
        flatPrice a inp.n +265+FiveStore.width S*flushUnit a inp.n+reward E*guardPrice a inp.n ∧
      s.line.desk.s.before (cell s.line i j)=some r ∧
      Z.ix 19=physical inp.n ∧ Proof B.main (physical inp.n) s i j r ∧
      Stable a.tab sc H B inp s i j top V M m K Q.origin L₀ R₀ ∧
      Start prog inp (pack x Z (finishAt a front.length)) z ∧
      Buffer a.tab U (physical inp.n) (width inp.n) D Z ∧
      Model (s.line.joining i j) (next s i j name top) (top+2) U ∧
      Directory b z D (physical inp.n) Z (s.line.joining i j) (next s i j name top) ∧
      X.ix (header a.tab+1)≤Z.ix (header a.tab+1) ∧
      ∀u,D+16*physical inp.n≤u→u<X.ix (header a.tab+1)→Z.ix u=X.ix u:=by
  have fixed:∃tail,prog=programAt a front rest tail ex exit:=by
    subst prog
    exact (Joint.place a front rest extra back ex e exit out resume res.post.dir.cap fits).fuse
  obtain ⟨_,im⟩:=fixed
  have hi:=Nat.add_le_add_left (roomBound a res.post.en.legal buf) n
  obtain ⟨stemAt,E,Z,B,U,cost,step,fit,post,path,bill,stem,n₁,proof,r,pre,bf,u,dr,high,keep⟩:=
    route C weights res names nums hist routes start buf space fits im (room.down hi) meet same arcF tr allocated
  obtain ⟨ledger,rooted,panel,key⟩:=r.prices names.const.space res
  have ⟨p₀,p₁⟩:=alarm meet same arcF step ledger.focus
  have ⟨g₀,g₁⟩:=birthAt res.post.en meet same arcF
  exact ⟨stemAt,E,Z,B,U,cost,hi,p₀,step,fit,post,path,bill,stem,n₁,proof,⟨r,ledger,rooted,panel,key,p₁,g₀,g₁⟩,
    pre,bf,u,dr,high,keep⟩
#print axioms joint

end Warm
end Stage
end Fuse
end Flow
end WordRAM.Native.Consult.Track
