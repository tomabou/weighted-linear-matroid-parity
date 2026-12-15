import WordGiftLiteRevenue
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


namespace Grow
open Bias (Focused)
open Bias.Account (Ledger Seen)
open Bias.Account.Seeds (Kept)
open Bias.Account.Rise (Layout Provider)
open Tint.Photo (Taken Archive)
open PortController (grand)

open Low32.Salary.Gather (desc)
open WordClockMin (role)
variable {u₀ : Sheet F P} {buf : Nat→Nat→Int} {tag ctr : Nat→Nat}
  {V' : Store} {M' : Nat→Int} {E₄ : File b}
  {D₁ E₅ : PortLedger.Record} {rd : Ready sc inp s}
  {W billMax maxRows : Nat}
set_option maxHeartbeats 650000
set_option maxRecDepth 5300

open Reentry (ReadyFile)

open WordBootCursor (write_read)
variable {tail : List Code}


structure RearmedWeak (T : TensorBlocks.Table) (inp : Input F P) (sc : Scalars P) (s : Sheet F P)
    (name : Nat→Nat) (U : FiveStore.Store F) (Z : Tape F) (B : File b)
    (limit top : Nat) (Q : Slots) (V : Store) (M : Nat→Int) (D₀ : Nat→Nat) (m K : Nat)
    (C : Codec F f) (x : Ctrl F P) (prog : List Code) (resume : Nat)
    (τ : State b f) : Prop where
  post : Weak T inp sc s name U Z B limit top Q V M D₀ m K
  display : Display C x Z τ limit
  ready : ReadyFile B m
  flags : Flags B.main (physical inp.n) s.line.desk
  mark : Marker.Stored B.main s.line
  labels : Standing B sc inp s V M m Q.origin
  field : Buffer T U (physical inp.n) (width inp.n) (directory T inp.n) Z
  start : Start prog inp (pack x Z resume) limit


theorem progressWeak (site : SiteAt b resume prog) (low : resume+106≤limit)
    (en : Enabled T sc inp s) (meet : s.line.desk.meet=some (i,j)) (same : s.line.desk.ancestorAt i=s.line.desk.ancestorAt j)
    (no : arc s.line i j≠.fuse)
    (input : WordSize.Axis.Integers sc inp W)
    (cover : WordRoll.Covers (digits inp) (grand inp))
    (big : 2*WordSize.maxPrice inp W≤K)
    (sizes : Bias.Account.Rise.Room b (highWidth inp) K (highRows inp) maxRows billMax)
    (enough : total m s (target s i j)≤maxRows)
    (sm : Small b 66) (track : Tracked inp s D₁)
    (old : History H sc inp s V M m Q.origin)
    (fresh : NextOn T inp sc (target s i j) name U Z B limit top V M m K C x prog resume L₀ R₀ N)
    (recv : ReceiveWeak T inp sc (target s i j) name U Z H B limit top Q V M D₀ m K) :
    ∃D τ t V' M' E,Run C I prog (state C B (pack x Z resume)) (.step ⟨τ,D⟩) t ∧
      t≤spend inp s (target s i j) billMax ∧ τ.pc.val=resume+106 ∧
      Debit en.reached.authorized.1 D₁ (target s i j) E .edit ∧
      Centers.Intact V M m V' M' ∧
      (∀k,k≤4→(k=0∨2<k)→∀i,get D.main .gram 13 i k=get H.main .gram 13 i k) ∧
      RearmedWeak T inp sc (target s i j) name U Z D limit top (realSlots Q D) V' M' D₀
        (total m s (target s i j)) K C x prog (resume+106) τ:=by
  have nxt : s.line.next=some (s.line.joining i j):=by
    simp only [Frontline.next,meet,ite_eq_left same]
  obtain ⟨E,_,tr⟩:=(changed en nxt).2 en.reached.authorized.1 D₁ track
  have data:=old.move sm recv.high
  let σ:=lower b C (pack x Z resume)
  have len : index σ 1=physical inp.n:=
    (fresh.display.fixed _ (sm.down (by decide)) (.inl (by decide))).trans fresh.headerGood.live.factors.dim
  have size:Small b (physical inp.n):=len ▸ (σ.ix (idx b 1)).isLt
  obtain ⟨D,u,V',M',go,rate,cfg,tab,ledger,ext,shield⟩:=produced (C:=C) (I:=I) site en tr fresh.fresh
    (stays meet no) input cover big sizes enough sm len data fresh.roles fresh.tags.store
  have up : m≤total m s (target s i j):=Nat.le_add_right _ _
  let τ:=Ordinary.go (WordBootCursor.write σ 19 (physical inp.n)) (resume+106)
  have stay : Standing D sc inp (target s i j) V' M' (total m s (target s i j)) Q.origin:=
    resumeData data en meet no tr size sm up ext ledger shield
  have disp:=copied fresh.display len sm
  have pos : τ.pc.val=resume+106:=idx_eq (fresh.pane.cap.down low)
  have kept (k : Nat) (z : k≤4) (safe : k=0∨2<k) (i : Nat) :
      get D.main .gram 13 i k=get H.main .gram 13 i k:=by
    have it : Small b (idx b i).val:=(idx b i).isLt
    have ix : idx b (idx b i).val=idx b i:=Fin.ext (idx_eq it)
    have e:=shield.kept 13 (sm.down (by decide)) _ it k (sm.down (by omega)) (by omega)
    exact (show get D.main .gram 13 i k=get B.main .gram 13 i k by simpa only [get,ix] using e).trans
      (recv.high 13 (sm.down (by decide)) (by decide) _ _)
  exact ⟨D,τ,u,V',M',E,go,rate,pos,tr,ext,kept,
    recv.next D _ _ _ up ext ledger shield.kept tab,
    ⟨disp.fixed,disp.data,disp.out,disp.low⟩,cfg,keptFlags fresh.roles shield.kept sm,
    fun i mi=>(only8 shield.kept sm 18 (sm.down (by decide)) _).trans (recv.mark i mi),
    stay,fresh.headerGood,Track.startAt fresh.start (Nat.le_refl _) low⟩


theorem executeWeak (r : Weak a.tab inp sc s name S X H n top Q V M D₀ m K)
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

    (eq : prog=fixed a front rest ex exit alt suffix back)
    (cap : Small b (limitPC a front rest ex exit alt suffix)) (stop : Small b exit)
    (size : prog.length≤n)
    (pre : Start prog inp (pack x X pc) n)
    (room : ∀e∈menu,Small b (n+bound a e inp.n 1))
    (input : WordSize.Axis.Integers sc inp W)
    (cover : WordRoll.Covers (digits inp) (grand inp))
    (big : 2*WordSize.maxPrice inp W≤K)
    (sizes : Bias.Account.Rise.Room b (highWidth inp) K (highRows inp) maxRows billMax)
    (enough : total m s (target s i j)≤maxRows)
    (track : Tracked inp s D₁)
    (old : History H sc inp s V M m Q.origin) :
    let pc':=destination a.tab front rest+106
    ∃Z D τ U l cost limit V' M' E,Run C (env C inp wts) prog ⟨σ,H⟩ (.step ⟨τ,D⟩) cost ∧
      (∃e∈menu,cost≤scanBill (physical inp.n) s.book.cs.length+bound a e inp.n l+
        (45+rotateFee (physical inp.n))+spend inp s (target s i j) billMax) ∧
      l*width inp.n+FiveStore.width U≤FiveStore.width S+1 ∧
      n≤limit ∧ limit≤n+cost ∧ X.ix (header a.tab+1)≤Z.ix (header a.tab+1) ∧
      (∀u,directory a.tab inp.n+11*physical inp.n≤u→u<X.ix (header a.tab+1)→Z.ix u=X.ix u) ∧
      τ.pc.val=pc' ∧ Debit r.en.reached.authorized.1 D₁ (target s i j) E .edit ∧
      Centers.Intact V M m V' M' ∧
      (∀k,k≤4→(k=0∨2<k)→∀i,get D.main .gram 13 i k=get H.main .gram 13 i k) ∧
      RearmedWeak a.tab inp sc (target s i j) name U Z D limit top (realSlots Q D) V' M' D₀
        (total m s (target s i j)) K C x prog pc' τ:=by
  have site : SiteAt b (destination a.tab front rest) prog:=by rw [eq];exact location cap
  have endPC : destination a.tab front rest+106≤n:=by
    obtain ⟨f,e,h,code⟩:=site.scan
    rw [code,List.length_append,List.length_append,Bias.Account.Rise.slots] at size
    omega
  have q : prog=atlas a front rest ex exit alt (destination a.tab front rest)
      (extension a.tab front rest suffix) back:=eq
  obtain ⟨Z,B,U,l,t,limit,run,⟨e,mem,fee⟩,rank,lo,hi,addr,hold,curr,recv⟩:=
    paidDirectWeak r d wts buf pin meet same direct w tags colors high pos word head q cap stop
      size pre (by omega) room
  obtain ⟨D,τ,k,V',M',E,go,charge,pc',tr,intact,kept,live⟩:=
    progressWeak (I:=env C inp wts) site (endPC.trans lo) r.en meet same direct input cover big
      sizes enough word track old curr recv
  exact ⟨Z,D,τ,U,l,_,limit,V',M',E,run.append go,⟨e,mem,Nat.add_le_add fee charge⟩,
    rank,lo,by omega,addr,hold,pc',tr,intact,kept,live⟩


#print axioms executeWeak
end Grow
end Flow
end WordRAM.Native.Consult.Track
