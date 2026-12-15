import WordGiftSpread
import WordGiftWatermark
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
open Pane (address)
open Neck
def leaderP := iteE (included (.reg .blk)) (.reg .old) (.reg .hit)
def ptr : Expr := .add (.reg .inner) (.mul (lit 3) (fetch8 13 leaderP))

theorem pointer (en : Enabled T sc inp s)
    (v : Double.Valid N (event s.line i j r) en.reached.authorized.1.state.mounted.st.armed.ready.live.family)
    (d : Double.Forest H.main N (event s.line i j r))
    (meet : s.line.desk.meet=some (i,j)) (same : s.line.desk.ancestorAt i=s.line.desk.ancestorAt j)
    (st : Staged H s i j r top D N)
    (data : ∀y∈axes s,Decode.Data H.main s.line name y) (index : Indexed s.line name top)
    (l : atReg H.env .blk i) (h : atReg H.env .hit j)
    (o : atReg H.env .old (cell s.line i j).neck)
    (sm :Small b (D+16*N)) (ht:top≤N):
    ∃z,z∈axes s ∧ aim s i j=s.line.desk.s.g.block z ∧ Ask H ptr (address D N (name z)):=by
  let g:=event s.line i j r
  let bF:=en.reached.authorized.1.state.mounted.st.armed.ready.live
  have f:Fork bF.family i j g.fork:=bF.forkRead meet same
  have pos : g.desk.s.g.role (leader g i j)=.plus:=by
    unfold leader;split
    · exact f.root.1
    exact ParitySenderTrack.finish f.right
  have m:=v.live _ pos
  have bound: name (leader g i j)<N:=(index.lt _ m).trans_le ht
  have a : Ask H leaderP (leader g i j):=by
    intro W e
    have c:=e.keep st.fixed
    have u : Double.Forest W.main N g:=by rw [e.main];exact d
    have t:=member v u c (v.live _ (ParitySenderTrack.finish f.left)) (.reg (takeReg e l (by decide)))
    apply t.ite
    · intro yes; rw [leader,ite_eq_left yes];exact .reg (takeReg e o (by decide))
    intro no; rw [leader,no,ite_eq_right (by decide : ¬false=true)]
    exact .reg (takeReg e h (by decide))
  have n:=fetchKey st.fixed a (by decide : 13≤33) (data _ m).fwd
  refine ⟨leader g i j,m,(Neck.choose v f).2,?_⟩
  intro W e
  have tri : Reads W.main W.env (lit 3) (3:Nat):=.raw ((e.keep st.fixed).literal _ (by decide)) (by decide)
  exact plus (.reg (takeReg e st.origin (by decide))) (mult tri (n _ e) (sm.down (by omega)))
    (sm.down (by omega))

def byPointer : List Bank.Cmd:=
   [⟨10,true,.reg .inner⟩,⟨11,true,scaleN 3⟩,⟨14,true,ptr⟩,
    ⟨17,true,.add (scaleN 4) baseP⟩,⟨18,true,.add (scaleN 4) length⟩,
    ⟨19,true,.add (scaleN 4) bridge⟩,⟨20,true,sheet⟩,
    ⟨21,true,.add (scaleN 3) headR⟩,⟨22,true,.add (scaleN 3) headC⟩,
    ⟨16,false,high⟩]

def requires (s:Sheet F P) (y r top D N:Nat):Nat→Nat
  | 10=>D+11*N
  | 11=>D+14*N
  | 14=>address D N y
  | 17=>D+15*N+s.line.desk.shelf.B.length
  | 18=>D+15*N+s.line.desk.shelf.axes.length
  | 19=>D+15*N+(s.line.desk.shelf.rows.length+1+s.line.desk.shelf.N.length)
  | 20=>address D N top
  | 21=>Pane.key D N (row s.line r)
  | 22=>Pane.key D N (col s.line r)
  | _=>top


theorem mapped (a:Staged H s i j r top D N) (sn : Small b n) (size:D+16*N≤n)
    (lz : s.line.desk.shelf.axes.length+2≤N)
    (hd : s.line.desk.shelf.D.length=s.book.cs.length)
    (he : s.line.desk.shelf.E.length=s.book.cs.length)
    (ht : top≤N) (l:row s.line r<N) (z:col s.line r<N) (s₀:m<N) (g:Ask H ptr (address D N m)):
    Bank.Plan H (D+11*N) (5*N) n (requires s m r top D N) byPointer:=by
  obtain ⟨v₀,v₁,_,v₃,v₄,v₅,v₆,v₇⟩:=ordinary a (sn.down size) lz hd he ht
  obtain ⟨u,v⟩:=pair a l z
  have side (h : Nat) (lh : h≤N) (e:Expr) (w:Ask H e h):
      Ask H (.add (scaleN 3) e) (Pane.key D N h):=
    fun G f=>plus (v₁ _ f) (w _ f) (sn.down (by omega))
  have v₈:=side _ (Nat.le_of_lt l) _ u
  have v₉:=side _ (Nat.le_of_lt z) _ v
  have ls:=lz
  simp only [Shelf.axes,Shelf.rows,Shelf.cols,List.length_append] at ls
  have fs:=a.fixed.space
  constructor
  · simp [byPointer,Bank.Safe]
  intro d m
  simp only [byPointer,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals refine ⟨fs.down (by decide),by assumption,?_⟩
  all_goals
    simp only [Bank.source,requires,address,Pane.key,ite_true,ite_false,Bool.false_eq_true,
     Shelf.axes,Shelf.rows,Shelf.cols,List.length_append]
    omega
#print axioms mapped

open StencilCode (Atom)
def savePair:List Atom:=[.get 24 14,.mov 14 24]
theorem take (sc:Scalars P) (C:Codec F f) (weights:Ix b→Word b)
    (plan : Bank.Plan H (D+11*physical inp.n) (5*physical inp.n) n
      (requires s (name m) r top D (physical inp.n)) byPointer)
    (key:aim s i j=s.line.desk.s.g.block m) (mem:m∈axes s)
    (dir : Directory b n D (physical inp.n) X s.line name)
    (fixed : Const H.env)
    (site : Lines b p (Bank.series byPointer p) prog)
    (loc : Site prog (StencilCode.block savePair) (p+71) q)
    (init : X.ix 16=D+11*physical inp.n)
    (st : Start prog inp (pack x X p) n)
    (buf : Buffer a.tab S (physical inp.n) (width inp.n) D X)
    (high : p+71≤n) (hq:q≤n) (space : D+16*physical inp.n≤X.ix (header a.tab+1)) (sn : Small b (n+2)):
    ∃Z J t, Run C (env C inp weights) prog (state C H (pack x X p)) (.step (state C J (pack x Z q))) t ∧
      t≤Bank.price byPointer (5*physical inp.n)+3 ∧ Hold H J ∧ Start prog inp (pack x Z q) (n+2) ∧
      Buffer a.tab S (physical inp.n) (width inp.n) D Z ∧ Z.mem=X.mem ∧
      (∀j,j<10∨24<j→Z.ix j=X.ix j) ∧ Press.Inputs s i j r D (physical inp.n) top Z ∧ Z.ix 24=aim s i j:=by
  obtain ⟨Y,J,t,run,cost,h,step,v,me,unch,wr⟩:=Bank.fill C (env C inp weights) site plan fixed
    (by simp [byPointer]) init st buf high (sn.down (by omega))
  have keep (k:Nat) (hk:k<10∨22<k):Y.ix k=X.ix k:=by
    apply unch
    intro d m
    simp only [byPointer,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp <;> omega
  simp only [byPointer,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at wr
  let Z:=StencilCode.after Y savePair
  have eq (k:Nat) (u:k≠14) (r:k≠24):Z.ix k=Y.ix k:=by
    simp [Z,StencilCode.after,savePair,StencilCode.act,RollCode.setI,ParityMachine.put,u,r]
  have val : Y.ix 14=address D (physical inp.n) (name m):=wr.2.2.1
  have seen : Y.ix (Y.ix 14)=aim s i j:=by
    rw [val,keep _ (by have:=dir.lo;unfold address;omega),(dir.hdr _ mem).block,key]
  have hw:=StencilQuiet.low a.tab
  have upper : D+16*physical inp.n≤Y.ix (header a.tab+1):=by rw [keep _ (by omega)];exact space
  have ready : Buffer a.tab S (physical inp.n) (width inp.n) D Z:=
    Arena.preserve v (fun k hk=>eq _ (by unfold pinned at hk;have:=dir.lo;omega)
      (by unfold pinned at hk;have:=dir.lo;omega)) rfl
  obtain ⟨front,back,pr,ep⟩:=loc
  change Start prog inp (pack x Y (p+71)) n at step
  rw [pr,ep] at step
  obtain ⟨k,sz,at₁,res⟩:=FieldCPU.run sc C J weights front back q (StencilCode.straight Y savePair) step sn
  rw [←pr,←ep] at res
  rw [←pr] at at₁
  have fee:k≤2:=sz
  refine ⟨Z,J,_,run.append res,Nat.add_le_add cost (by omega),h,
    Track.startAt at₁ (by omega) (by omega),ready,me,
    fun k hk=>(eq _ (by omega) (by omega)).trans (keep k (by omega)),?_,seen⟩
  exact ⟨⟨wr.2.2.2.2.2.2.2.2.2,wr.2.2.2.1,wr.2.2.2.2.1,wr.2.2.2.2.2.1,wr.2.2.2.2.2.2.1,
    wr.2.2.2.2.2.2.2.1,wr.2.2.2.2.2.2.2.2.1⟩,wr.1,wr.2.1,seen⟩
#print axioms pointer
#print axioms take

end Stage

end Fuse
end Flow
end WordRAM.Native.Consult.Track

