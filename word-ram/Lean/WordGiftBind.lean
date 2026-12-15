import WordGiftForfeit
import WordGiftBank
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

namespace Bind
def packSlots (a:Feed) (h:Expr) : List Bank.Cmd :=
  [⟨14,false,h⟩,⟨28,false,h⟩,⟨29,false,.add h (.reg .labels)⟩,
   ⟨22,false,a.row⟩,⟨23,false,a.col⟩,⟨15,false,a.item⟩]
def target (r c l top:Nat) : Nat→Nat
  | 29=>top+1
  | 22=>r
  | 23=>c
  | 15=>l
  | _=>top

theorem plan (a : Values H r c l rev e) (fixed : Const H.env) (read : Ask H E top)
    (sr : r<N) (sc:c<N) (sl:l≤N) (ht:top+2≤N)
    (sz : Small b n) (bound:N≤n):
    Bank.Plan H 0 N n (target r c l top) (packSlots e E):=by
  have next : Ask H (.add E (.reg .labels)) (top+1):=by
    intro K f
    rw [Int.natCast_add]
    exact (read K f).added (.reg (f.keep fixed).one) (nat_fits (sz.down (show top+1≤n by omega)))
  have e₀:=a.row;have e₁:=a.col;have e₂:=a.item
  constructor
  · simp [Bank.Safe,packSlots]
  intro d m
  simp only [packSlots,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals refine ⟨fixed.space.down (by dsimp;decide),by assumption,?_⟩
  all_goals
    simp only [Bank.source,target,Bool.false_eq_true,ite_false]
    omega

theorem shown (h : Bank.Filled σ τ (target r c l top) (packSlots e E))
    (v : Shown C x T N D X σ n) (sr : r≤n) (sc : c≤n) (sl : l≤n)
    (bound:top+1≤n) (narrow:30<X.ix (header T+1)) :
    Shown C x T N D X τ n:=by
  refine ⟨?_,h.data.trans v.data,h.out.trans v.out,?_⟩
  · intro i si pin
    have low : 30<header T:=by unfold header RollRowRoute.fence RollRowRoute.bank;omega
    refine (h.same i si ?_).trans (v.keep _ si pin)
    intro d m
    unfold pinned at pin
    simp only [packSlots,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp <;> omega
  intro i si
  by_cases u:∃d∈packSlots e E,i=d.dst
  · obtain ⟨d,m,rfl⟩:=u
    rw [h.val d m]
    simp only [packSlots,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [target] <;> omega
  rw [h.same _ si (fun d m e=>u ⟨d,m,e⟩)]
  exact v.low _ si

theorem ready (v : Display C x X σ n) (dim : X.ix 1=N)
    (high : D+16*N≤X.ix (header T+1)) (low : 30<D+9*N)
    (h : Mounted (index σ) δ D N)
    (eq : ∀i,Small b i→index τ i=δ i)
    (u : Bank.Filled τ υ (target r c l top) (packSlots e E))
    (ht : J₀'.tipSlot Ω=top) (hb : J₀'.budSlot Ω=top+1)
    (small : Small b (header T+5)) :
    Rig (liftTape X υ) T N D top l Ω J₀' ∧
      (liftTape X υ).ix 22=r ∧ (liftTape X υ).ix 23=c:=by
  have bound : 30<header T:=by unfold header RollRowRoute.fence RollRowRoute.bank;omega
  have atI (i : Nat) (si : i≤header T+5) : (liftTape X υ).ix i=index υ i:=
    ite_eq_left (small.down si)
  have q (i:Nat) (si:i≤header T+5) (nz:i<10 ∨ i=16 ∨ i=27 ∨ 30≤i):
      (liftTape X υ).ix i=δ i:=by
    refine (atI i si).trans ((u.same _ (small.down si) ?_).trans (eq i (small.down si)))
    intro d m
    simp only [packSlots,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp <;> omega
  have p : (liftTape X υ).ix (header T+1)=X.ix (header T+1):=
    (q _ (by omega) (by omega)).trans
      ((h.same _ (by unfold aside;omega)).trans (v.fixed _ (small.down (by omega)) (.inr (.inr (by omega)))))
  have cap : (liftTape X υ).ix 1=N:=
    (q _ (by omega) (by decide)).trans
      ((h.same _ (by unfold aside;decide)).trans ((v.fixed _ (small.down (by omega)) (.inl (by decide))).trans dim))
  have first : (liftTape X υ).ix 27=D+9*N:=(q _ (by omega) (by decide)).trans h.first
  have last : (liftTape X υ).ix 30=D+10*N:=(q _ (by omega) (by decide)).trans h.last
  have row : (liftTape X υ).ix 16=D+11*N:=(q _ (by omega) (by decide)).trans h.row
  have w:=u.val
  simp only [packSlots,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at w
  refine ⟨⟨⟨by omega,by omega,by omega⟩,by unfold WordField.Painter.base;omega,by omega,cap,
    (atI _ (by omega)).trans w.1,(atI _ (by omega)).trans w.2.2.2.2.2,?_,?_⟩,
    (atI _ (by omega)).trans w.2.2.2.1,(atI _ (by omega)).trans w.2.2.2.2.1⟩
  · rw [ht];exact (atI _ (by omega)).trans w.2.1
  rw [hb];exact (atI _ (by omega)).trans w.2.2.1
#print axioms ready

def afterHead (T:TensorBlocks.Table) (p:Nat) := p+WordAudit.Foreign.Weave.width (installRig (header T))
def body (T:TensorBlocks.Table) (p:Nat) (e:Feed) (E:Expr) (yes no:Nat) :=
  emit (installRig (header T)) p ++
    (Bank.series (packSlots e E) (afterHead T p) ++
      [.branch e.direction .zero yes,.ordinary (.jump no)])
def rate (e:Feed) (E:Expr) (N:Nat):=chargeRig N+Bank.price (packSlots e E) N+(Tint.load e.direction+6)

theorem span (a:List Bank.Cmd) (p:Nat):(Bank.series a p).length=7*a.length+1:=by
  induction a generalizing p with
  | nil=>rfl
  | cons a as ih=>
    rw [Bank.series,List.length_append,ih,List.length_cons]
    change 7+(7*as.length+1)=_
    omega

theorem bound (d : Display C x X σ n) (fixed : Const H.env)
    (buf : Buffer T S N w D X) (high : D+16*N≤X.ix (header T+1)) (low : 30<D+9*N)
    (a : Start prog inp (pack x X pc) n) (head : Small b (header T+5))
    (site : Lines b p (body T p e E a₀ a₁) prog) (pos : σ.pc.val=p)
    (read : Values H r c l rev e) (sr : r<N) (sc : c<N) (sl : l≤N)
    (water:Ask H E top) (space:top+2≤N)
    (ht : J₀'.tipSlot Ω=top) (hb : J₀'.budSlot Ω=top+1)
    (ret : (if rev then a₀ else a₁)≤n) (room : Small b (n+chargeRig N)) :
    let dest:=if rev then a₀ else a₁
    ∃Z G t,Run C I prog ⟨σ,H⟩ (.step (state C G (pack x Z dest))) t ∧
      t≤rate e E N ∧ Hold H G ∧ Start prog inp (pack x Z dest) n ∧
      Buffer T S N w D Z ∧ Rig Z T N D top l Ω J₀' ∧ Z.ix 22=r ∧ Z.ix 23=c ∧
      (∀i,31≤i→Z.ix i=X.ix i) ∧ Z.mem=X.mem ∧ Z.ix 24=index σ 24:=by
  intro dest
  obtain ⟨f,g⟩:=Sweep.split site
  rw [WordAudit.Foreign.Weave.span] at g
  change Lines b (afterHead T p) _ prog at g
  obtain ⟨ig,bg⟩:=Sweep.split g
  rw [span,← Nat.add_assoc] at bg
  obtain ⟨τ,t,path,le,q,⟨δ,h,eq⟩,view,left⟩:=Bridge.mounted (I:=I) (H:=H)
    d buf high a head f pos room
  have hi : D+16*N≤n:=high.trans (a.moves.2 _)
  have sn:=room.down (show n≤n+chargeRig N by omega)
  have hplan:=plan read fixed water sr sc sl space sn (by omega)
  obtain ⟨υ,G,m,part,fee,k,out⟩:=Bank.batch (C:=C) (I:=I) (σ:=τ) ig hplan fixed
    ⟨rfl,rfl,fun _ _=>rfl⟩ sn (by simp [packSlots])
  obtain ⟨w,branch,extra⟩:=face (C:=C) (I:=I) (σ:=υ) bg read.direction k
  have back : atPC τ H (afterHead T p)=⟨τ,H⟩:=by
    unfold afterHead;rw [←q];simp only [atPC,Ordinary.go,show idx b τ.pc.val=τ.pc from Fin.ext (idx_eq τ.pc.isLt)]
  have path' : Run C I prog ⟨τ,H⟩ (.step (atPC υ G dest)) (m+w):=by
    rw [←back];exact part.append branch
  obtain ⟨rig,z,y⟩:=ready d buf.live.factors.dim high low h eq out ht hb head
  have seen:=shown out view (by omega) (by omega) (by omega) (by omega) (by omega)
  have src : Shown C x T N D X (Ordinary.go υ dest) n:=⟨seen.keep,seen.data,seen.out,seen.low⟩
  have st:=Track.startAt (p:=dest) a (Nat.le_refl _) ret
  obtain ⟨post,start,table⟩:=Arena.unpack src (idx_eq (sn.down ret)) st buf
  let Z:=liftTape X υ
  have same : state C G (pack x Z dest)=atPC υ G dest:=by
    unfold state;rw [show lower b C (pack x Z dest)=Ordinary.go υ dest from post];rfl
  refine ⟨Z,G,_,by rw [same];exact path.append path',?_,k,start,table,rig,z,y,?_,rfl,?_⟩
  · unfold rate;omega
  swap
  · have h24 := fixed.space.down (show 24≤66 by decide)
    change (if 24<2^b then index υ 24 else X.ix 24)=_
    rw [ite_eq_left (show 24<2^b from h24)]
    exact (out.same 24 h24 (by simp [packSlots])).trans ((eq _ h24).trans (h.same _ (by unfold aside;decide)))
  intro i li
  change (if i<2^b then index υ i else X.ix i)=_
  split
  next si=>
    refine (out.same _ si ?_).trans (left i si li)
    intro z m
    simp only [packSlots,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp <;> omega
  rfl
#print axioms bound

end Bind

end Fuse
end Flow
end WordRAM.Native.Consult.Track

