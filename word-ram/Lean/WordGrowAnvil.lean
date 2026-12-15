import WordGiftAim
import WordGiftCriterion
import WordGiftBind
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

/-- The actual post-edit eligibility supplies space even for inactive cells. -/
theorem enough (en : Enabled T sc inp s)
    (meet : s.line.desk.meet=some (i,j)) (same : s.line.desk.ancestorAt i=s.line.desk.ancestorAt j) :
    (∀y∈(s.line.joining i j).desk.shelf.axes,y<physical inp.n) ∧
      (s.line.joining i j).desk.shelf.axes.length≤physical inp.n := by
  have step:s.line.next=some (s.line.joining i j):=by simp only [Frontline.next,meet,ite_eq_left same]
  have u := (changed en step).1
  obtain ⟨ready,_,_,_,_,act⟩:=u.reached.authorized
  refine ⟨(WordOrbit.Packed.high en.legal u.reached).2,?_⟩
  have sz : (s.line.joining i j).desk.shelf.axes.length≤6*grand inp:=(ready.state.bounded act).2
  have dims:=WordAudit.sizes en.legal
  omega

def loadPrice (N : Nat) := chargeRig N + 6 + (Bank.price byPointer (5*N)+3)

structure MountedAt (T : TensorBlocks.Table) (b n p q : Nat) (prog : List Code) : Prop where
  start : Lines b p (prep T p) prog
  bank : Lines b (p+lane T+2) (Bank.series byPointer (p+lane T+2)) prog
  copy : Site prog (StencilCode.block savePair) (p+lane T+2+71) q
  endBank : p+lane T+2+71≤n
  ret : q≤n

theorem load (C : Codec F f) (weights : Ix b→Word b)
    (en : Enabled a.tab sc inp s) (ch : Charge s i j r name top (physical inp.n) D₁ E₅)
    (meet : s.line.desk.meet=some (i,j)) (same : s.line.desk.ancestorAt i=s.line.desk.ancestorAt j)
    (arcF : arc s.line i j=.fuse)
    (v : Double.Valid (physical inp.n) (event s.line i j r) en.reached.authorized.1.state.mounted.st.armed.ready.live.family)
    (d : Double.Forest H.main (physical inp.n) (event s.line i j r))
    (data : ∀y∈axes s,Decode.Data H.main s.line name y)
    (nm : Neck.Names H (physical inp.n) (event s.line i j r) i j r)
    (nums : Counter.Numbers H.main s top) (tally : get H.main .gram 5 0 9=s.book.cs.length)
    (ix : Indexed s.line name top)
    (dir : Directory b n D (physical inp.n) X s.line name)
    (st : Start prog inp (pack x X pc) n) (disp : Display C x X σ n)
    (buf : Buffer a.tab S (physical inp.n) (width inp.n) D X)
    (head : header a.tab+5≤D) (sp : D+16*physical inp.n≤X.ix (header a.tab+1))
    (site : MountedAt a.tab b n p q prog) (pos : σ.pc.val=p)
    (room : Small b (n+chargeRig (physical inp.n)+2)):
    ∃Z J t,Run C (env C inp weights) prog ⟨σ,H⟩ (.step (state C J (pack x Z q))) t ∧
      t≤loadPrice (physical inp.n) ∧ Crossed H J ∧ Start prog inp (pack x Z q) (n+2) ∧
      Buffer a.tab S (physical inp.n) (width inp.n) D Z ∧ (∀u,31≤u→Z.ix u=X.ix u) ∧
      Press.Inputs s i j r D (physical inp.n) top Z ∧ Z.ix 24=aim s i j ∧ atReg J.env .outer (physical inp.n) := by
  obtain ⟨scope,size⟩:=enough en meet same
  obtain ⟨l,z,w,_⟩:=Press.reserve ch arcF scope size
  obtain ⟨hd,he⟩:=Counter.count en.reached.authorized.1
  have cap:=dir.hi
  have sn:=dir.cap
  have ht:top≤physical inp.n:=by have:=ch.space;omega
  have hi:=site.endBank
  obtain ⟨Y,u,r₀,c₀,s₀,b₀,o₀,k₀,_⟩:=fetch (H:=H) (I:=env C inp weights) disp buf sp st
    (sn.down (by omega)) site.start pos (room.down (by omega)) (by omega)
  have m:=register nm (data _ (ports en v meet same ch.stem).1) nums tally (sn.down cap)
  obtain ⟨y,mem,key,ptr⟩:=pointer (H:=prepared H D (physical inp.n)) en v d meet same m data ix nm.left nm.right nm.neck (sn.down cap) ht
  have plan:=mapped m sn cap w hd he ht l z ((ix.lt _ mem).trans_le ht) ptr
  obtain ⟨Z,J,t,r₁,c₁,h,s₁,b₁,_,k₁,i₁,a₁⟩:=take sc C weights plan key mem
    (up dir k₀ (Nat.le_refl n) sn) m.fixed site.bank site.copy o₀ s₀ b₀ hi site.ret
    (by rw [k₀ _ (by unfold header RollRowRoute.fence RollRowRoute.bank;omega)];exact sp) (room.down (by omega))
  exact ⟨Z,J,_,r₀.append r₁,Nat.add_le_add c₀ c₁,moved.chain (.hold h),s₁,b₁,
    fun u h=>(k₁ _ (by omega)).trans (k₀ _ h),i₁,a₁,takeReg h m.stride (by decide)⟩
#print axioms load


def sheetPrice (N:Nat) := loadPrice N + (37+N*(Tint.load Burst.matchArm+29))

theorem cover (N : Nat) : chargeRig N+2+(35+12*N)≤sheetPrice N:=by
  unfold sheetPrice loadPrice
  rw [Nat.mul_add _ _ 29]
  omega

structure Rack (T:TensorBlocks.Table) (b n p q : Nat) (prog:List Code) where
  paint : Nat
  mint : Nat
  start : MountedAt T b n p paint prog
  burst : Lines b paint (Burst.cycle paint mint) prog
  attach : Site prog Press.attachBoth mint q
  go : mint≤n
  finish : q≤n

/-- From the pre-edit directory alone; no pre-written pointer, alias or row slot. -/
theorem press (C : Codec F f) (weights : Ix b→Word b)
    (en : Enabled a.tab sc inp s) (ch : Charge s i j r name top (physical inp.n) D₁ E₅)
    (meet : s.line.desk.meet=some (i,j)) (same : s.line.desk.ancestorAt i=s.line.desk.ancestorAt j)
    (arcF : arc s.line i j=.fuse)
    (v : Double.Valid (physical inp.n) (event s.line i j r) en.reached.authorized.1.state.mounted.st.armed.ready.live.family)
    (d : Double.Forest H.main (physical inp.n) (event s.line i j r))
    (data : ∀y∈axes s,Decode.Data H.main s.line name y)
    (nm : Neck.Names H (physical inp.n) (event s.line i j r) i j r)
    (nums : Counter.Numbers H.main s top) (tally : get H.main .gram 5 0 9=s.book.cs.length)
    (ix : Indexed s.line name top)
    (dir : Directory b n D (physical inp.n) X s.line name)
    (st : Start prog inp (pack x X pc) n) (disp : Display C x X σ n)
    (buf : Buffer a.tab S (physical inp.n) (width inp.n) D X)
    (head : header a.tab+5≤D) (sp : D+16*physical inp.n≤X.ix (header a.tab+1))
    (site : Rack a.tab b n p q prog) (pos : σ.pc.val=p)
    (room : Small b (n+sheetPrice (physical inp.n))):
    ∃Z J t, Run C (env C inp weights) prog ⟨σ,H⟩ (.step (state C J (pack x Z q))) t ∧
      t≤sheetPrice (physical inp.n) ∧ Crossed H J ∧ Start prog inp (pack x Z q) (n+sheetPrice (physical inp.n)) ∧
      Buffer a.tab S (physical inp.n) (width inp.n) D Z ∧
      Directory b (n+sheetPrice (physical inp.n)) D (physical inp.n) Z (s.line.joining i j) (next s i j name top) ∧
      (∀u,31≤u→(u<D+11*physical inp.n∨D+16*physical inp.n≤u)→Z.ix u=X.ix u) ∧ Z.ix 24=aim s i j := by
  have lo : 31≤header a.tab:=by unfold header RollRowRoute.fence RollRowRoute.bank;omega
  have cap:=cover (physical inp.n)
  obtain ⟨Y,G,u,r₀,c₀,e₀,s₀,b₀,k₀,i₀,a₀,m₀⟩:=load C weights en ch meet same arcF v d data nm nums tally ix
    dir st disp buf head sp site.start pos (room.down (by omega))
  have dir₀:=up dir k₀ (Nat.le_add_right n 2) (room.down (by omega))
  obtain ⟨scope,size⟩:=enough en meet same
  obtain ⟨Z,J,t,r₁,c₁,e₁,new,s₁,b₁,k₁⟩:=Press.beginBoth C weights en ch arcF scope size dir₀ ix
    v (by rw [e₀.main];exact d) (by rw [e₀.main];exact data) i₀ (e₀.const nm.const) m₀
    site.burst site.attach s₀ b₀ (by omega) (by rw [k₀ _ (by omega)];exact sp)
    (by have:=site.go;omega) (by have:=site.finish;omega) (room.down (by omega))
  have saved (u:Nat) (l:31≤u) (m:u<D+11*physical inp.n∨D+16*physical inp.n≤u):Z.ix u=X.ix u:=
    (k₁ _ (by omega) m).trans (k₀ _ l)
  exact ⟨Z,J,_,r₀.append r₁,Nat.add_le_add c₀ c₁,e₀.chain (.paint e₁),
    Track.startAt s₁ (by unfold sheetPrice loadPrice;omega) (by have:=site.finish;omega),
    b₁,up new (fun _ _=>rfl) (by omega) room,saved,(k₁ 24 (by decide) (by omega)).trans a₀⟩
#print axioms press

end Stage
end Fuse
end Flow
end WordRAM.Native.Consult.Track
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

def pump : List StencilCode.Atom := [.mov 15 24]

/-- Transfer the original unrestricted block word without an index-to-label seek. -/
theorem restore (sc : Scalars P) (C : Codec F f) (weights : Ix b → Word b)
    (y : Rig X T N D top 0 Ω J₀') (key : X.ix 24=l)
    (site : Site prog (StencilCode.block pump) p q)
    (st : Start prog inp (pack x X p) n) (buf : Buffer T S N w D X)
    (hi : D+16*N≤X.ix (header T+1)) (lo : 30<D+9*N) (hq : q≤n) (room : Small b (n+1)) :
    ∃Z t, Run C (env C inp weights) prog (state C H (pack x X p)) (.step (state C H (pack x Z q))) t ∧
      t≤2 ∧ Rig Z T N D top l Ω J₀' ∧ Start prog inp (pack x Z q) (n+1) ∧
      Buffer T S N w D Z ∧ ∀j,j≠15→Z.ix j=X.ix j:=by
  let Z:=StencilCode.after X pump
  have eq (i:Nat) (h:i≠15):Z.ix i=X.ix i:=by
    simp [Z,pump,StencilCode.after,StencilCode.act,RollCode.setI,ParityMachine.put,h]
  have low:31≤header T:=by unfold header RollRowRoute.fence RollRowRoute.bank;omega
  have rig : Rig Z T N D top l Ω J₀':=
    ⟨⟨y.low,y.mid,y.src⟩,y.lane,by rw [eq _ (by decide),eq _ (by omega)];exact y.room,
      y.cap,y.lim,key,y.tip,y.bud⟩
  have keep:Buffer T S N w D Z:=Arena.preserve buf (fun i pin=>eq _ (by unfold pinned at pin;omega)) rfl
  obtain ⟨front,back,pr,ep⟩:=site
  rw [pr,ep] at st
  obtain ⟨u,le,pre,path⟩:=FieldCPU.run sc C H weights front back q (StencilCode.straight X pump) st room
  rw [←pr,←ep] at path
  rw [←pr] at pre
  have n₀:u≤1:=le
  exact ⟨Z,_,path,by omega,rig,Track.startAt pre (by omega) (by omega),keep,eq⟩
#print axioms restore

theorem specs (ch : Charge s i j r name top N D₁ E₅)
    (ix:Indexed s.line name top)
    (u:r∈axes s) (w:s.line.desk.s.mouth (cell s.line i j)∈axes s):
    (entryKey s i j r).tipSlot (next s i j name top)=top ∧
    (entryKey s i j r).budSlot (next s i j name top)=top+1 ∧
    name (entryKey s i j r).row<N ∧ name (entryKey s i j r).col<N:=by
  have du:=ix.lt _ u
  have dw:=ix.lt _ w
  have ht:=ch.space
  obtain ⟨l,k⟩:=ch.names
  unfold entryKey plan
  cases eq:revAt s.line r <;>simp only [spec,Spec.tipSlot,Spec.budSlot,ite_true,l,k,true_and] <;> omega
#print axioms specs

def mountPrice (N:Nat) := Bind.rate ingress high N + 2

structure Drive (T:TensorBlocks.Table) (b n p:Nat) (prog:List Code) where
  yes : Nat
  no : Nat
  nextPC : Bool→Nat
  stage : Lines b p (Bind.body T p ingress high yes no) prog
  pumpAt : ∀rev:Bool,Site prog (StencilCode.block pump) (if rev then yes else no) (nextPC rev)
  before : ∀rev:Bool,(if rev then yes else no)≤n
  after : ∀rev:Bool,nextPC rev≤n

theorem bind (C : Codec F f) (weights : Ix b→Word b)
    (en : Enabled T sc inp s) (ch : Charge s i j r name top N D₁ E₅)
    (meet : s.line.desk.meet=some (i,j)) (same : s.line.desk.ancestorAt i=s.line.desk.ancestorAt j)
    (v : Double.Valid N (event s.line i j r) en.reached.authorized.1.state.mounted.st.armed.ready.live.family)
    (data : ∀y∈axes s,Decode.Data H.main s.line name y)
    (nm : Neck.Names H N (event s.line i j r) i j r)
    (nums : Counter.Numbers H.main s top) (ix : Indexed s.line name top)
    (keep : Crossed H G) (key : X.ix 24=aim s i j)
    (st : Start prog inp (pack x X p) n) (buf : Buffer T S N w D X)
    (head : header T+5≤D) (sp : D+16*N≤X.ix (header T+1))
    (site : Drive T b n p prog)
    (room : Small b (n+mountPrice N)):
    let q:=site.nextPC (revAt s.line r)
    ∃Z J t, Run C (env C inp weights) prog (state C G (pack x X p)) (.step (state C J (pack x Z q))) t ∧
      t≤mountPrice N ∧ Crossed H J ∧ Start prog inp (pack x Z q) (n+mountPrice N) ∧
      Buffer T S N w D Z ∧ Rig Z T N D top (aim s i j) (next s i j name top) (entryKey s i j r) ∧
      Z.ix 22=name (entryKey s i j r).row ∧ Z.ix 23=name (entryKey s i j r).col ∧
      (∀u,31≤u→Z.ix u=X.ix u) := by
  intro q
  have cap:D+16*N≤n:=sp.trans (st.moves.2 _)
  have sn:=room.down (Nat.le_add_right n _)
  have low:31≤header T:=by unfold header RollRowRoute.fence RollRowRoute.bank;omega
  have c:=keep.const nm.const
  obtain ⟨disp,eq⟩:=clean C st sn (c.space.down (by decide))
  obtain ⟨u,z⟩:=ports en v meet same ch.stem
  obtain ⟨ht,hb,sr,sc₁⟩:=specs ch ix u z
  have rd:=inputs nm (data _ u) (data _ z) keep
  have topAt : Ask G high top:=by
    intro K h
    have l:=h.keep c
    rw [h.main,keep.main,←nums.topAt]
    exact .raw (.load (l.literal _ (by decide)) .zero (l.literal _ (by decide))) (by decide)
  have hp:p≤n:=st.moves.1
  obtain ⟨Y,J,t,r₀,c₀,h₀,s₀,b₀,y,a₀,a₁,k₀,_,f₀⟩:=Bind.bound (I:=env C inp weights) disp c buf sp
    (by omega) st (sn.down (by omega)) site.stage (idx_eq (sn.down hp)) rd sr sc₁ (Nat.zero_le _)
    topAt ch.space ht hb (site.before _) (room.down (by unfold mountPrice Bind.rate;omega))
  have keyY:Y.ix 24=aim s i j:=f₀.trans ((eq _ (c.space.down (by decide))).trans key)
  obtain ⟨Z,t₁,r₁,c₁,z,s₁,b₁,k₁⟩:=restore (H:=J) sc C weights y keyY (site.pumpAt _) s₀ b₀
    (by rw [k₀ _ (by omega)];exact sp) (by omega) (site.after _) (room.down (by unfold mountPrice;omega))
  exact ⟨Z,J,_,r₀.append r₁,Nat.add_le_add c₀ c₁,keep.chain (.hold h₀),
    Track.startAt s₁ (by unfold mountPrice;omega) ((site.after _).trans (Nat.le_add_right _ _)),b₁,z,
    (k₁ _ (by decide)).trans a₀,(k₁ _ (by decide)).trans a₁,
    fun u h=>(k₁ _ (by omega)).trans (k₀ _ h)⟩
#print axioms bind

end Stage
end Fuse
end Flow
end WordRAM.Native.Consult.Track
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

def socketCost (N:Nat) := sheetPrice N + mountPrice N
structure Carriage (T:TensorBlocks.Table) (b n p N:Nat) (prog:List Code) where
  atDrive : Nat
  rack : Rack T b n p atDrive prog
  drive : Drive T b (n+sheetPrice N) atDrive prog

theorem install (C : Codec F f) (weights : Ix b→Word b)
    (en : Enabled a.tab sc inp s) (ch : Charge s i j r name top (physical inp.n) D₁ E₅)
    (meet : s.line.desk.meet=some (i,j)) (same : s.line.desk.ancestorAt i=s.line.desk.ancestorAt j)
    (arcF : arc s.line i j=.fuse)
    (v : Double.Valid (physical inp.n) (event s.line i j r) en.reached.authorized.1.state.mounted.st.armed.ready.live.family)
    (d : Double.Forest H.main (physical inp.n) (event s.line i j r))
    (data : ∀y∈axes s,Decode.Data H.main s.line name y)
    (nm : Neck.Names H (physical inp.n) (event s.line i j r) i j r)
    (nums : Counter.Numbers H.main s top) (tally : get H.main .gram 5 0 9=s.book.cs.length)
    (ix : Indexed s.line name top)
    (dir : Directory b n D (physical inp.n) X s.line name)
    (st : Start prog inp (pack x X pc) n) (disp : Display C x X σ n)
    (buf : Buffer a.tab S (physical inp.n) (width inp.n) D X)
    (head : header a.tab+5≤D) (sp : D+16*physical inp.n≤X.ix (header a.tab+1))
    (site : Carriage a.tab b n p (physical inp.n) prog) (pos : σ.pc.val=p)
    (room : Small b (n+socketCost (physical inp.n))):
    let q:=site.drive.nextPC (revAt s.line r)
    let z:=n+socketCost (physical inp.n)
    ∃Z J t, Run C (env C inp weights) prog ⟨σ,H⟩ (.step (state C J (pack x Z q))) t ∧
      t≤socketCost (physical inp.n) ∧ Crossed H J ∧ Start prog inp (pack x Z q) z ∧
      Buffer a.tab S (physical inp.n) (width inp.n) D Z ∧
      Directory b z D (physical inp.n) Z (s.line.joining i j) (next s i j name top) ∧
      Rig Z a.tab (physical inp.n) D top (aim s i j) (next s i j name top) (entryKey s i j r) ∧
      Z.ix 22=name (entryKey s i j r).row ∧ Z.ix 23=name (entryKey s i j r).col ∧
      (∀u,31≤u→(u<D+11*physical inp.n∨D+16*physical inp.n≤u)→Z.ix u=X.ix u) := by
  intro q z
  have cap:n+sheetPrice (physical inp.n)≤z:=by unfold z socketCost;omega
  have low:31≤header a.tab:=by unfold header RollRowRoute.fence RollRowRoute.bank;omega
  obtain ⟨Y,G,t,r₀,c₀,h₀,s₀,b₀,d₀,k₀,a₀⟩:=press C weights en ch meet same arcF v d data nm nums tally ix
    dir st disp buf head sp site.rack pos (room.down cap)
  have sp₀:D+16*physical inp.n≤Y.ix (header a.tab+1):=by rw [k₀ _ (by omega) (by omega)];exact sp
  obtain ⟨Z,J,u,r₁,c₁,h₁,s₁,b₁,y,a₁,a₂,k₁⟩:=bind C weights en ch meet same v data nm nums ix h₀ a₀
    s₀ b₀ head sp₀ site.drive (room.down (by unfold socketCost;omega))
  rw [Nat.add_assoc] at s₁
  exact ⟨Z,J,_,r₀.append r₁,Nat.add_le_add c₀ c₁,h₁,s₁,b₁,up d₀ k₁ cap room,y,a₁,a₂,
    fun u h l=>(k₁ _ h).trans (k₀ _ h l)⟩
#print axioms install

def reload : List StencilCode.Atom := [.mov 19 1]
theorem hand (sc : Scalars P) (C : Codec F f) (weights : Ix b → Word b)
    (site : Site prog (StencilCode.block reload) p q)
    (st : Start prog inp (pack x X p) n) (buf : Buffer T S N w D X)
    (hi : D+16*N≤X.ix (header T+1)) (lo : 30<D+9*N) (hq : q≤n) (room : Small b (n+1)) :
    ∃Z t, Run C (env C inp weights) prog (state C H (pack x X p)) (.step (state C H (pack x Z q))) t ∧
      t≤2 ∧ Z.ix 19=N ∧ Start prog inp (pack x Z q) (n+1) ∧
      Buffer T S N w D Z ∧ ∀j,j≠19→Z.ix j=X.ix j:=by
  let Z:=StencilCode.after X reload
  have eq (i:Nat) (h:i≠19):Z.ix i=X.ix i:=by
    simp [Z,reload,StencilCode.after,StencilCode.act,RollCode.setI,ParityMachine.put,h]
  have low:31≤header T:=by unfold header RollRowRoute.fence RollRowRoute.bank;omega
  have keep:Buffer T S N w D Z:=Arena.preserve buf (fun i pin=>eq _ (by unfold pinned at pin;omega)) rfl
  obtain ⟨front,back,pr,ep⟩:=site
  rw [pr,ep] at st
  obtain ⟨u,le,pre,path⟩:=FieldCPU.run sc C H weights front back q (StencilCode.straight X reload) st room
  rw [←pr,←ep] at path
  rw [←pr] at pre
  have n₀:u≤1:=le
  exact ⟨Z,_,path,by omega,buf.live.factors.dim,Track.startAt pre (by omega) (by omega),keep,eq⟩
#print axioms hand

end Stage
end Fuse
end Flow
end WordRAM.Native.Consult.Track
