import WordGiftForfeit
import WordGiftWatermark
import WordGiftNames
import WordGiftSpread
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

theorem up (dir:Directory b n D N X src name) (fix:∀j,31≤j→Z.ix j=X.ix j)
    (le:n≤t) (room:Small b t) : Directory b t D N Z src name:=by
  have low:=dir.lo
  refine ⟨dir.lo,dir.hi.trans le,room,?_,?_,?_,?_⟩
  · intro i h
    have u:=dir.hdr i h
    exact ⟨u.base,u.endAt.trans le,u.cap,(fix _ (by unfold Pane.address;omega)).trans u.block,
      by rw [fix _ (by unfold Pane.address;omega)];exact u.row,
      (fix _ (by unfold Pane.address;omega)).trans u.label,u.limit.trans le⟩
  · intro z hz e
    rw [fix _ (by unfold Pane.address;omega)];exact dir.absent _ hz e
  · intro i m
    rw [fix _ (by unfold Pane.key;omega)];exact dir.ptr _ m
  intro j i hit
  rw [fix _ (by unfold Pane.order;omega)];exact dir.list j i hit

theorem clean (C:Codec F f) (st : Start prog inp (pack x X p) n) (sn : Small b n) (reg:Small b 26):
    Display C x X (lower b C (pack x X p)) n ∧
      ∀i,Small b i→index (lower b C (pack x X p)) i=X.ix i:=by
  have eq (i : Nat) (si : Small b i) : index (lower b C (pack x X p)) i=X.ix i:=by
    change (idx b (X.ix (idx b i).val)).val=X.ix i
    rw [idx_eq si];exact idx_eq (sn.down (st.moves.2 i))
  refine ⟨⟨fun i si _=>eq i si,rfl,rfl,?_⟩,eq⟩
  intro i hi
  rw [eq _ (reg.down (by omega))];exact st.moves.2 _

def lane (T:TensorBlocks.Table) :=WordAudit.Foreign.Weave.width (installRig (header T))
def prep (T:TensorBlocks.Table) (p:Nat) :=emit (installRig (header T)) p ++
    [.capture .inner (.reg 16),.capture .outer (.reg 1)]
def prepared (H:File b) (D N:Nat):=
  WordBootGate.save (WordBootGate.save H .inner (D+11*N:Nat)) .outer N

theorem fetch (d : Display C x X σ n)
    (buf : Buffer T S N w D X) (high : D+16*N≤X.ix (header T+1))
    (a : Start prog inp (pack x X pc) n) (head : Small b (header T+5))
    (site : Lines b p (prep T p) prog) (pos : σ.pc.val=p)
    (room : Small b (n+chargeRig N)) (ret:p+lane T+2≤n):
    ∃Z t,Run C I prog ⟨σ,H⟩
      (.step (state C (prepared H D N) (pack x Z (p+lane T+2)))) t ∧
      t≤chargeRig N+6 ∧ Start prog inp (pack x Z (p+lane T+2)) n ∧
      Buffer T S N w D Z ∧ Z.ix 16=D+11*N ∧
      (∀i,31≤i→Z.ix i=X.ix i) ∧ Z.mem=X.mem:=by
  obtain ⟨f,g⟩:=Sweep.split site
  rw [WordAudit.Foreign.Weave.span] at g
  obtain ⟨τ,t,path,le,q,⟨δ,h,eq⟩,view,left⟩:=Bridge.mounted (I:=I) (H:=H)
    d buf high a head f pos room
  have sn:=room.down (show n≤n+chargeRig N by omega)
  have lo:=StencilQuiet.low T
  have r : labelAt τ (.reg 16)=D+11*N:=(eq _ (head.down (by omega))).trans h.row
  have y : labelAt τ (.reg 1)=N:=
    (eq _ (head.down (by omega))).trans ((h.same _ (by unfold aside;decide)).trans
      ((d.fixed _ (head.down (by omega)) (.inl (by decide))).trans buf.live.factors.dim))
  have f₀:=captureAt (σ:=τ) (C:=C) (I:=I) (H:=H) (dst:=.inner) (a:=.reg 16)
    (sn.down (by omega : p+lane T≤n)) (g.line 0 (by change 0<2;decide))
  rw [r] at f₀
  have f₁:=captureAt (σ:=τ) (C:=C) (I:=I)
    (H:=WordBootGate.save H .inner (D+11*N:Nat)) (dst:=.outer) (a:=.reg 1)
    (sn.down (by omega : p+lane T+1≤n)) (g.line 1 (by change 1<2;decide))
  rw [y] at f₁
  have back : atPC τ H (p+lane T)=⟨τ,H⟩:=by
    unfold lane;rw [←q];simp only [atPC,Ordinary.go,show idx b τ.pc.val=τ.pc from Fin.ext (idx_eq τ.pc.isLt)]
  rw [back] at f₀
  have seen : Shown C x T N D X (Ordinary.go τ (p+lane T+2)) n:=
    ⟨view.keep,view.data,view.out,view.low⟩
  have st:=Track.startAt (p:=p+lane T+2) a (Nat.le_refl _) ret
  obtain ⟨post,start,table⟩:=Arena.unpack seen (idx_eq (sn.down ret)) st buf
  let Z:=liftTape X τ
  have same : state C (prepared H D N) (pack x Z (p+lane T+2))=atPC τ (prepared H D N) (p+lane T+2):=by
    unfold state;rw [show lower b C (pack x Z _)=Ordinary.go τ _ from post];rfl
  refine ⟨Z,t+6,by rw [same];exact path.append (.more f₀ (.one f₁)),Nat.add_le_add_right le _,
    start,table,(ite_eq_left (head.down (show 16≤_ by omega))).trans r,?_,rfl⟩
  intro i li
  change (if i<2^b then index τ i else X.ix i)=_
  split
  next si=>exact left i si li
  rfl
#print axioms fetch

theorem ports (en : Enabled T sc inp s)
    (v : Double.Valid N (event s.line i j r) en.reached.authorized.1.state.mounted.st.armed.ready.live.family)
    (meet : s.line.desk.meet=some (i,j)) (same : s.line.desk.ancestorAt i=s.line.desk.ancestorAt j)
    (e : s.line.desk.s.before (cell s.line i j)=some r) :
    r∈axes s ∧ s.line.desk.s.mouth (cell s.line i j)∈axes s:=by
  let live:=en.reached.authorized.1.state.mounted.st.armed.ready.live
  have fork : Fork live.family i j (cell s.line i j):=live.forkRead meet same
  exact ⟨v.live _ (fork.incoming e).1,(live.receives fork.root.1 (live.oldStem rfl fork e).1).1.1⟩

structure Crossed (H G : File b):Prop where
  main : G.main=H.main
  aux : G.aux=H.aux
  same : ∀ r : Reg, r ≠ .inner → r ≠ .outer → r ≠ .terms → G.env r=H.env r

theorem Crossed.refl (H : File b):Crossed H H:=⟨rfl,rfl,fun _ _ _ _=>rfl⟩
theorem Crossed.chain (e:Crossed H G) (v:Crossed G J):Crossed H J:=
  ⟨v.main.trans e.main,v.aux.trans e.aux,fun i a b c=>(v.same i a b c).trans (e.same i a b c)⟩
theorem Crossed.hold (e:Hold H G):Crossed H G:=⟨e.main,e.aux,fun r _ _ m=>e.same r m⟩
theorem Crossed.paint (e:Burst.Protected H G):Crossed H G:=⟨e.main,e.aux,fun r m _ _=>e.regs r m⟩
theorem Crossed.reg (e:Crossed H G) {v:Int} (u:atReg H.env B₀ v)
    (a:B₀≠.inner) (b:B₀≠.outer) (c:B₀≠.terms):atReg G.env B₀ v:=by
  unfold atReg;rw [e.same _ a b c];exact u
theorem Crossed.const (e:Crossed H G) (u:Const H.env):Const G.env:=
  ⟨e.reg u.one (by decide) (by decide) (by decide),
   e.reg u.neg (by decide) (by decide) (by decide),u.space⟩
theorem moved : Crossed H (prepared H D N):=by
  refine ⟨rfl,rfl,?_⟩
  intro r a b _
  simp [prepared,WordBootGate.save,WordRAM.bind,a,b]

theorem register (nm:Neck.Names H N (event s.line i j r) i j r)
    (dec : Decode.Data H.main s.line name r)
    (nums : Counter.Numbers H.main s top) (tally:get H.main .gram 5 0 9=s.book.cs.length)
    (sm:Small b (D+16*N)):
    Staged (prepared H D N) s i j r top D N:=by
  have e:=moved (H:=H) (D:=D) (N:=N)
  refine ⟨e.const nm.const,?_,?_,tally,nums.topAt,nums.basis,nums.reals,
    e.reg nm.prev (by decide) (by decide) (by decide),
    e.reg nm.key (by decide) (by decide) (by decide),
    e.reg nm.fresh (by decide) (by decide) (by decide),dec.row⟩
  · exact WordBootGate.ownEnv _ _ nm.len.fit
  have own:=WordBootGate.ownEnv H .inner (nat_fits (sm.down (show D+11*N≤_ by omega)))
  unfold prepared atReg
  rw [WordBootGate.sameEnv _ (by decide : Reg.inner≠.outer)]
  exact own

def orderSense : Expr:=.test flag (.reg .labels) .zero
def ingress : Feed :=
  let x:=fetch8 13 (.reg .dig)
  let y:=fetch8 13 (.reg .seen)
  ⟨.test orderSense y x,.test orderSense x y,.zero,orderSense⟩

theorem inputs (nm:Neck.Names H N (event s.line i j r) i j r)
    (d:Decode.Data H.main s.line name r) (q:Decode.Data H.main s.line name (s.line.desk.s.mouth (cell s.line i j)))
    (v:Crossed H G):
    Values G (name (entryKey s i j r).row) (name (entryKey s i j r).col) 0 (revAt s.line r) ingress:=by
  have c:=v.const nm.const
  have st:=askReg (v.reg nm.prev (by decide) (by decide) (by decide)) (by decide)
  have left:=fetchKey c st (by decide : 13≤33) (v.main ▸ d.fwd)
  have right:=fetchKey c (askReg (v.reg nm.gate (by decide) (by decide) (by decide)) (by decide))
    (by decide : 13≤33) (v.main ▸ q.fwd)
  have yes : Ask G orderSense (if revAt s.line r then 0 else 1):=by
    intro J h
    have z : Reads J.main J.env flag (Decode.side s.line r):=by
      have p:=h.keep c
      rw [h.main,v.main,←d.row]
      exact .raw (.load (p.literal _ (by decide)) (p.literal _ (by decide))
        (var_read (takeReg h (v.reg nm.prev (by decide) (by decide) (by decide)) (by decide)))) (by decide)
    by_cases inR:r∈s.line.desk.shelf.rows
    · simp only [Decode.side,revAt,inR,ite_true,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false] at z ⊢
      exact z.yes (.reg (h.keep c).one)
    simp only [Decode.side,revAt,inR,ite_false,not_false_eq_true,decide_true,ite_true] at z ⊢
    exact z.no (by decide) .zero
  have ll:=askSwap _ yes right left
  have rr:=askSwap _ yes left right
  refine ⟨?_,?_,fun _ _=>.zero,yes⟩
  · unfold entryKey plan
    cases w:revAt s.line r <;>rw [w] at ll <;>exact ll
  unfold entryKey plan
  cases w:revAt s.line r <;>rw [w] at rr <;>exact rr
#print axioms inputs

end Stage

end Fuse
end Flow
end WordRAM.Native.Consult.Track

