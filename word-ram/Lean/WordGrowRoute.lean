import FiveBoundKernels
import WordGrowNative
import WordSpotSource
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
open WordAudit.Clock.Agenda.Send (Remaining)
open WordRAM.FieldCPU.ContactSeed.CopyMap (History)

structure Recovery (H B:File b) (inp:Input F P) (s:Sheet F P) (i j top:Nat)
    (V:Store) (M:Nat→Int) (m K:Nat) : Prop where
  signed:SealAfter H B (physical inp.n) s i j top (highRows inp) (highWidth inp)
  routes:Chrono.Record.Data B.main (physical inp.n) s
  registers:TripleTable B V M m (highRows inp) (highWidth inp) K

theorem recover (se:SealAfter H B (physical inp.n) s i j top (highRows inp) (highWidth inp))
    (sm:Small b 66) (routes:Chrono.Record.Data H.main (physical inp.n) s)
    (v:TripleTable H V M m (highRows inp) (highWidth inp) K):
    Recovery H B inp s i j top V M m K:=by
  refine ⟨se,?_,se.blocks,se.width,?_,?_,v.norm,v.size⟩
  · intro k l a z
    exact (se.kept 15 (sm.down (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
      _ _ (.inl (by decide))).trans (routes k l a z)
  · rw [se.aux];exact v.aux
  intro l lt
  unfold get
  rw [se.other _ (by decide)]
  exact v.main l lt

/-- Adapter for the actual sender's same-root alternative. The field machine
uses the current probe position, rather than being reinitialized. -/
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
    (image:prog=Layout.programAt a front rest back ex exit)
    (room:Small b (n+roomPrice a inp (FiveStore.width S)))
    (meet : s.line.desk.meet=some (i,j)) (same : s.line.desk.ancestorAt i=s.line.desk.ancestorAt j)
    (arcF : arc s.line i j=.fuse)
    (tr : Tracked inp s D₁) (allocated:WordOrbit.Address.Room inp D₁ top) :
    ∃E Z B U cost,
      let z:=n+roomPrice a inp (FiveStore.width S)
      let D:=directory a.tab inp.n
      Debit res.post.en.reached.authorized.1 D₁ (target s i j) E .edit ∧
      WordOrbit.Address.Room inp E (top+2) ∧ Enabled a.tab sc inp (target s i j) ∧
      Run C (env C inp weights) prog (atPC (lower b C (pack x X p)) H front.length)
        (.step (state C B (pack x Z (Layout.finishAt a front.length)))) cost ∧
      cost+FiveStore.width U*flushUnit a inp.n+reward D₁*guardPrice a inp.n≤
        flatPrice a inp.n +FiveStore.width S*flushUnit a inp.n+reward E*guardPrice a inp.n ∧
      Recovery H B inp s i j top V M m K ∧
      Start prog inp (pack x Z (Layout.finishAt a front.length)) z ∧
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
  obtain ⟨E,Z,B,U,cost,step,fit,post,path,bill,se,pre,bf,u,dr,high,keep⟩:=
    fuse C weights a₀.en meet same arcF tr allocated names.const names.left names.right
      v.br v.bw src res.flags a₀.model a₀.dir start (Spot.lowered C start a₀.dir.cap p)
      buf head sp image fits room
  exact ⟨E,Z,B,U,cost,step,fit,post,path,bill,recover se names.const.space routes v,pre,bf,u,dr,high,keep⟩
#print axioms route
/-- A purely numeric divisor. The constants depend only on the chosen rectangular
recipe. There is no external assumption on how fast its actual machine runs. -/
def divisor (a:Recipe .rect (2*k) (4*k+1)) (n:Nat) :=
  StencilRepeat.fee a (physical n)/n^2+1

def multiplier (a:Recipe .rect (2*k) (4*k+1)) :=
   max 1 (2*StencilRepeat.coeff a 64)

theorem divisorPower (a:Recipe .rect (2*k) (4*k+1)) (hn:0<n):
    divisor a n^(2*k)≤multiplier a^(2*k)*n:=
  FiveBoundKernels.quotient hn (Nat.pow_pos hn)
    (FiveBoundKernels.rectangular (StencilRepeat.rate a (by decide:0<64) hn))

def unitCap (a:Recipe .rect (2*k) (4*k+1)) (n:Nat):=
  coefficient a 1 * divisor a n * (n*width n)

theorem fees (a:Recipe .rect (2*k) (4*k+1)) (hn:0<n):
    flatPrice a n≤unitCap a n ∧ guardPrice a n≤unitCap a n ∧ flushUnit a n≤unitCap a n:=by
  have rect:StencilRepeat.fee a (physical n)≤divisor a n*(n*n):=by
    rw [Nat.mul_comm (divisor a n),←Nat.pow_two n]
    exact FiveBoundKernels.fit (Nat.pow_pos hn)
  obtain ⟨e,f⟩:=flatBound a hn rect
  have u:coefficient a (divisor a n)≤coefficient a 1 * divisor a n:=by
    have b:=Nat.le_mul_of_pos_right (coefficient a 0)
      (show 0<divisor a n from Nat.succ_pos _)
    calc
      _ = coefficient a 0 + divisor a n:=by unfold coefficient;omega
      _ ≤ coefficient a 0 * divisor a n + divisor a n:=Nat.add_le_add_right b _
      _ = _ :=by rw [show coefficient a 1=coefficient a 0+1 by unfold coefficient;omega,
        Nat.add_mul,Nat.one_mul]
  have t:=Nat.mul_le_mul_right (n*width n) u
  exact ⟨e.trans t,f.trans t,(Nat.le_add_left _ _).trans (f.trans t)⟩

def wordCap (a:Recipe .rect (2*k) (4*k+1)) (n:Nat) := 26*n*unitCap a n

theorem roomBound (a:Recipe .rect (2*k) (4*k+1))
    (legal:inp.Legal) (buf:Buffer a.tab S (physical inp.n) (width inp.n) D X):
    roomPrice a inp (FiveStore.width S)≤wordCap a inp.n:=by
  obtain ⟨p,h,_⟩:=WordAudit.sizes legal
  unfold physical at h
  have hn:0<inp.n:=by omega
  have sw:FiveStore.width S≤inp.n:=by
    have q:=buf.small
    have hw:width inp.n≤inp.n:=FiveBound.width_iff.mpr (by
      rw [Nat.pow_two];exact Nat.le_mul_of_pos_left _ hn)
    omega
  obtain ⟨u,v,w⟩:=fees a hn
  unfold roomPrice wordCap
  have r:=Nat.mul_le_mul sw w
  have t:=Nat.mul_le_mul (show 12*grand inp≤24*inp.n by omega) v
  have z:=Nat.le_mul_of_pos_left (unitCap a inp.n) hn
  rw [Nat.mul_assoc 24] at t
  rw [Nat.mul_assoc 26]
  omega

def constant (a:Recipe .rect (2*k) (4*k+1)) := 26 * coefficient a 1 * 2 * multiplier a

theorem wordPower (a:Recipe .rect (2*k) (4*k+1)) (hn:0<n):
    wordCap a n^(2*k)≤constant a^(2*k)*n^(5*k+1):=by
  have b:=FiveBound.base_power hn k
  have h:=Nat.mul_le_mul_left ((26*coefficient a 1)^(2*k)) (Nat.mul_le_mul b (divisorPower a hn))
  rw [show wordCap a n=(26*coefficient a 1)*((n^2*width n)*divisor a n) by
      unfold wordCap unitCap;ring,Nat.mul_pow,Nat.mul_pow (n^2*width n)]
  apply Nat.le_trans h
  rw [Nat.pow_succ n (5*k)]
  simp only [constant,Nat.mul_pow]
  exact Nat.le_of_eq (by ring)

theorem localPower (a:Recipe .rect (2*k) (4*k+1)) (hn:0<n):
    (n*flatPrice a n)^(2*k)≤constant a^(2*k)*n^(5*k+1) ∧
    (n*guardPrice a n)^(2*k)≤constant a^(2*k)*n^(5*k+1):=by
  obtain ⟨e,f,_⟩:=fees a hn
  have h:=wordPower a hn
  have le:n≤26*n:=by omega
  exact ⟨(Nat.pow_le_pow_left (Nat.mul_le_mul le e) _).trans h,
    (Nat.pow_le_pow_left (Nat.mul_le_mul le f) _).trans h⟩
#print axioms roomBound
#print axioms localPower
/-! Shared same-root subroutine. Two copies of the rank primitive have
distinct, fixed return sites. Assembling this way avoids a data-dependent
return address (and any requirement on untouched discriminant registers). -/
namespace Joint
open _root_.WordRAM.Native.Consult.Track.Flow.Fuse.Stage.Layout (Region programAt)
variable {e:Exits} {out:Nat} {extra:List Code}

def switch (T:TensorBlocks.Table) (q:Nat) := q+5+(5+4*gap T)

def exits (T:TensorBlocks.Table) (q:Nat) (e:Exits) : Exits:=
  {e with edit:=fun | .rank=>switch T q | t=>e.edit t}

def dummy (T:TensorBlocks.Table) (q:Nat) (extra:List Code) :=
  List.replicate (switch T q + (25 + extra.length)) (Code.ordinary .abort)

def book (a:Recipe .rect (2*k) (4*k+1)) (f extra:List Code) (o:Exits) (out alt resume:Nat):=
  f ++ (unpack ++ (Flow.block a (dummy a.tab f.length extra) o out (f.length+5) alt ++
    (renew (switch a.tab f.length) resume ++ extra)))

theorem assembled (a:Recipe .rect (2*k) (4*k+1)) (f extra:List Code) (o:Exits) (out alt resume:Nat):
    book a f extra o out alt resume=
    f ++ (unpack ++ (Flow.block a (book a f extra o out alt resume) o out (f.length+5) alt ++
      (renew (switch a.tab f.length) resume ++ extra))):=by
  have h:(book a f extra o out alt resume).length=(dummy a.tab f.length extra).length:=by
    simp only [book,List.length_append,show unpack.length=5 from rfl,lengthBlock,
      renewLength,dummy,List.length_replicate,switch];omega
  rw [dependBlock h];rfl

def code (a:Recipe .rect (2*k) (4*k+1)) (front rest extra back:List Code)
    (ex e:Exits) (exit out resume:Nat):=
  let f:=programAt a front rest [] ex exit
  let o:=exits a.tab f.length e
  fullProgram a (book a f extra o out front.length resume) o out back

structure Placed (a:Recipe .rect (2*k) (4*k+1)) (b n:Nat) (prog front rest back:List Code)
    (ex:Exits) (exit out resume q:Nat) (d:List Code) (o:Exits) :Prop where
  fuse:∃tail,prog=programAt a front rest tail ex exit
  direct:prog=fullProgram a d o out back
  names:Lines b q unpack prog
  select:Lines b (q+5) (Flow.block a d o out (q+5) front.length) prog
  afterRank:Lines b (o.edit .rank) (renew (o.edit .rank) resume) prog
  inside:Inside a d o out n
  before:front <+: prog
  landing:Region prog (Layout.finishAt a front.length) rest

theorem append (a:Recipe .rect (2*k) (4*k+1)) (front rest tail:List Code) (ex:Exits) (exit:Nat):
    programAt a front rest [] ex exit ++ tail = programAt a front rest tail ex exit:=by
  unfold programAt fullProgram stationed program executable library anchor
  simp only [List.append_assoc,List.append_nil]

theorem place (a:Recipe .rect (2*k) (4*k+1)) (front rest extra back:List Code)
    (ex e:Exits) (exit out resume:Nat) (sn:Small b n)
    (cap:(code a front rest extra back ex e exit out resume).length≤n):
    let f:=programAt a front rest [] ex exit
    let o:=exits a.tab f.length e
    let d:=book a f extra o out front.length resume
    Placed a b n (code a front rest extra back ex e exit out resume)
      front rest back ex exit out resume f.length d o:=by
  intro f o d
  let z:=code a front rest extra back ex e exit out resume
  have u:d <+: z:=by
    change d <+: fullProgram a d o out back
    unfold fullProgram stationed program executable library anchor
    simp only [List.append_assoc];exact List.prefix_append _ _
  obtain ⟨t,ht⟩:=u
  let h:=unpack ++ (Flow.block a d o out (f.length+5) front.length ++
    (renew (switch a.tab f.length) resume ++ extra))
  have parts:z=f++h++t:=ht.symm.trans (congrArg (fun x=>x++t) (assembled a f extra o out front.length resume))
  have region:Region z f.length h:=⟨f,t,parts,rfl⟩
  unfold h at region
  obtain ⟨names,region⟩:=region.part (q:=f.length+5) rfl
  obtain ⟨select,r⟩:=region.part (q:=o.edit .rank) (by rw [lengthBlock];rfl)
  obtain ⟨renewed,_⟩:=r.part (q:=o.edit .rank+25) rfl
  have sm:Small b z.length:=sn.down cap
  have eq:z=programAt a front rest (h++t) ex exit:=
    parts.trans ((List.append_assoc _ _ _).trans (append a front rest (h++t) ex exit))
  have splice:Layout.splice a front rest ex exit <+: z:=by
    rw [eq]
    unfold programAt fullProgram stationed program executable library anchor
    simp only [List.append_assoc];exact List.prefix_append _ _
  obtain ⟨u,hp⟩:=splice
  refine ⟨⟨_,eq⟩,rfl,names.line sm,select.line sm,renewed.line sm,
    interior a d back o out cap (renewed.low cap),?_,?_⟩
  · change front <+: z
    rw [←hp];unfold Layout.splice
    simp only [List.append_assoc];exact List.prefix_append _ _
  exact ⟨front++Layout.line a front.length
      (Layout.mask a (Layout.dummy a front.length rest) (Layout.wire a front.length ex) exit),
    u,hp.symm,by rw [List.length_append,Layout.lineSize]⟩
#print axioms place
end Joint
end Stage
end Fuse
end Flow
end WordRAM.Native.Consult.Track
