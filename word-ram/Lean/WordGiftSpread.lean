import WordGiftBrass
import WordGiftBank
import WordGiftNames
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
def count : Expr := .load .gram (lit 5) .zero (lit 9)
def baseP : Expr := .load .gram (lit 13) .zero (lit 7)
def reals : Expr := .load .gram (lit 13) .zero (lit 8)
def high : Expr := .load .gram (lit 13) .zero (lit 6)
def goal : Expr := .add (.reg .ti) (.reg .scale)
def first : Expr := .reg .tj
def last : Expr := .add (.reg .tj) (.reg .labels)
def flag : Expr := .load .gram (lit 8) (lit 14) (.reg .dig)
def headR : Expr := .test flag first last
def headC : Expr := .test flag last first
def scaleN (z : Int) : Expr:= .add (.reg .inner) (.mul (lit z) (.reg .outer))
def length : Expr := .add reals (.add count count)
def bridge : Expr := .add reals (.add count (.reg .labels))
def sheet : Expr := .add (.reg .inner) (.mul (lit 3) high)
def spread : List Bank.Cmd:=
   [⟨10,true,.reg .inner⟩,⟨11,true,scaleN 3⟩,⟨14,false,goal⟩,
    ⟨17,true,.add (scaleN 4) baseP⟩,⟨18,true,.add (scaleN 4) length⟩,
    ⟨19,true,.add (scaleN 4) bridge⟩,⟨20,true,sheet⟩,
    ⟨21,true,.add (scaleN 3) headR⟩,⟨22,true,.add (scaleN 3) headC⟩,
    ⟨16,false,high⟩]

def want (s:Sheet F P) (i j r top D N:Nat):Nat→Nat
  | 10=>D+11*N
  | 11=>D+14*N
  | 14=>aim s i j
  | 17=>D+15*N+s.line.desk.shelf.B.length
  | 18=>D+15*N+s.line.desk.shelf.axes.length
  | 19=>D+15*N+(s.line.desk.shelf.rows.length+1+s.line.desk.shelf.N.length)
  | 20=>address D N top
  | 21=>Pane.key D N (row s.line r)
  | 22=>Pane.key D N (col s.line r)
  | _=>top

structure Staged (H : File b) (s:Sheet F P) (i j r top D N : Nat):Prop where
  fixed : Const H.env
  stride : atReg H.env .outer N
  origin : atReg H.env .inner (D+11*N:Nat)
  tally : get H.main .gram 5 0 9=s.book.cs.length
  watermark : get H.main .gram 13 0 6=top
  basis : get H.main .gram 13 0 7=s.line.desk.shelf.B.length
  sum : get H.main .gram 13 0 8=(s.line.desk.shelf.B.length+s.line.desk.shelf.N.length:Nat)
  stem : atReg H.env .dig r
  key : atReg H.env .ti (aim s i j+1:Nat)
  fresh : atReg H.env .tj s.line.desk.vacant
  side : get H.main .gram 8 14 r=Decode.side s.line r

theorem plus {d : Mem b} (a:Reads d ρ E₀ i) (f:Reads d ρ E₁ j) (h:Small b (i+j)):
    Reads d ρ (.add E₀ E₁) (i+j:Nat):=by
  rw [Int.natCast_add]
  exact a.added f (by rw [←Int.natCast_add];exact nat_fits h)
theorem mult {d : Mem b} (a:Reads d ρ E₀ i) (f:Reads d ρ E₁ j) (h:Small b (i*j)):
    Reads d ρ (.mul E₀ E₁) (i*j:Nat):=by
  rw [Int.natCast_mul]
  exact a.times f (by rw [←Int.natCast_mul];exact nat_fits h)

theorem pair (a : Staged H s i j r top D N)
    (l:row s.line r<N) (z:col s.line r<N) :
    Ask H headR (row s.line r) ∧ Ask H headC (col s.line r):=by
  have small:=a.stride.small
  have bound:Small b (s.line.desk.vacant+1):=small.down (by
    unfold row at l;unfold col at z;split at l <;>split at z <;>omega)
  have aux (G : File b) (f : Hold H G) :
      Reads G.main G.env headR (row s.line r) ∧ Reads G.main G.env headC (col s.line r):=by
    have d:=f.keep a.fixed
    have m : atReg G.env .dig r:=by unfold atReg;rw [f.same _ (by decide)];exact a.stem
    have q : atReg G.env .tj s.line.desk.vacant:=by unfold atReg;rw [f.same _ (by decide)];exact a.fresh
    have l : Reads G.main G.env first s.line.desk.vacant:=.reg q
    have h : Reads G.main G.env last (s.line.desk.vacant+1:Nat):=plus l (.reg d.one) bound
    have u : Reads G.main G.env flag (Decode.side s.line r):=by
      rw [f.main,←a.side];exact .raw (.load (d.literal _ (by decide)) (d.literal _ (by decide))
        (var_read m)) (by decide)
    by_cases p:r∈s.line.desk.shelf.rows
    · simp only [Decode.side,row,col,ite_eq_left p] at u ⊢
      exact ⟨u.yes l,u.yes h⟩
    simp only [Decode.side,row,col,ite_eq_right p] at u ⊢
    exact ⟨u.no (by decide) h,u.no (by decide) l⟩
  exact ⟨fun G f=>(aux G f).1,fun G f=>(aux G f).2⟩
#print axioms pair

theorem ordinary (a:Staged H s i j r top D N) (sm : Small b (D+16*N))
    (lz : s.line.desk.shelf.axes.length+2≤N)
    (hd : s.line.desk.shelf.D.length=s.book.cs.length)
    (he : s.line.desk.shelf.E.length=s.book.cs.length)
    (ht : top≤N):
    Ask H (.reg .inner) (D+11*N) ∧ Ask H (scaleN 3) (D+14*N) ∧
    Ask H goal (aim s i j) ∧ Ask H (.add (scaleN 4) baseP) (D+15*N+s.line.desk.shelf.B.length) ∧
    Ask H (.add (scaleN 4) length) (D+15*N+s.line.desk.shelf.axes.length) ∧
    Ask H (.add (scaleN 4) bridge) (D+15*N+(s.line.desk.shelf.rows.length+1+s.line.desk.shelf.N.length)) ∧
    Ask H sheet (address D N top) ∧ Ask H high top:=by
  simp only [Shelf.axes,Shelf.rows,Shelf.cols,List.length_append,hd,he] at lz ⊢
  have one : Ask H (.reg .inner) (D+11*N):=by
    intro G f;apply Reads.reg;unfold atReg;rw [f.same _ (by decide)];exact a.origin
  have two : Ask H (.reg .outer) N:=by
    intro G f;apply Reads.reg;unfold atReg;rw [f.same _ (by decide)];exact a.stride
  have tri : Ask H (lit 3) 3:=by
    intro G f;exact .raw ((f.keep a.fixed).literal _ (by decide)) (by decide)
  have step : Ask H (scaleN 3) (D+14*N):=by
    intro G f;rw [show D+14*N=D+11*N+3*N by omega]
    exact plus (one _ f) (mult (tri _ f) (two _ f) (sm.down (by omega))) (sm.down (by omega))
  have start : Ask H (scaleN 4) (D+15*N):=by
    intro G f;rw [show D+15*N=D+11*N+4*N by omega]
    have four : Reads G.main G.env (lit 4) (4:Nat):=.raw ((f.keep a.fixed).literal _ (by decide)) (by decide)
    exact plus (one _ f) (mult four (two _ f) (sm.down (by omega))) (sm.down (by omega))
  have a₀ : Ask H high top:=by
    intro G f;have c:=f.keep a.fixed;rw [f.main,←a.watermark]
    exact .raw (.load (c.literal _ (by decide)) .zero (c.literal _ (by decide))) (by decide)
  have a₁ : Ask H baseP s.line.desk.shelf.B.length:=by
    intro G f;have c:=f.keep a.fixed;rw [f.main,←a.basis]
    exact .raw (.load (c.literal _ (by decide)) .zero (c.literal _ (by decide))) (by decide)
  have a₂ : Ask H reals (s.line.desk.shelf.B.length+s.line.desk.shelf.N.length):=by
    intro G f;have c:=f.keep a.fixed;rw [f.main,←a.sum]
    exact .raw (.load (c.literal _ (by decide)) .zero (c.literal _ (by decide))) (by decide)
  have a₃ : Ask H count s.book.cs.length:=by
    intro G f;have c:=f.keep a.fixed;rw [f.main,←a.tally]
    exact .raw (.load (c.literal _ (by decide)) .zero (c.literal _ (by decide))) (by decide)
  refine ⟨one,step,?_,fun G f=>plus (start _ f) (a₁ _ f) (sm.down (by omega)),?_,?_,?_,a₀⟩
  · intro G f
    have k : atReg G.env .ti (aim s i j+1:Nat):=by
      unfold atReg;rw [f.same _ (by decide)];exact a.key
    have v:=Reads.added (h:=G.main) (.reg k) (.reg (f.keep a.fixed).neg)
      (by rw [show ((aim s i j+1:Nat):Int)+ -1=aim s i j by omega]
          exact nat_fits (k.small.down (by omega)))
    rw [show ((aim s i j+1:Nat):Int)+ -1=aim s i j by omega] at v
    exact v
  · intro G f
    have r:=plus (a₂ _ f) (plus (a₃ _ f) (a₃ _ f) (sm.down (by omega))) (sm.down (by omega))
    have s₀:=plus (start _ f) r (sm.down (by omega))
    unfold length
    convert s₀ using 1
    omega
  · intro G f
    have one : Reads G.main G.env (.reg .labels) (1:Nat):=.reg (f.keep a.fixed).one
    have r:=plus (a₂ _ f) (plus (a₃ _ f) one (sm.down (by omega))) (sm.down (by omega))
    have s₀:=plus (start _ f) r (sm.down (by omega))
    unfold bridge
    convert s₀ using 1
    omega
  intro G f
  exact plus (one _ f) (mult (tri _ f) (a₀ _ f) (sm.down (by omega))) (sm.down (by omega))
#print axioms ordinary

theorem ready (a:Staged H s i j r top D N) (sn : Small b n) (size:D+16*N≤n)
    (lz : s.line.desk.shelf.axes.length+2≤N)
    (hd : s.line.desk.shelf.D.length=s.book.cs.length)
    (he : s.line.desk.shelf.E.length=s.book.cs.length)
    (ht : top≤N) (l:row s.line r<N) (z:col s.line r<N) (g:aim s i j≤N):
    Bank.Plan H (D+11*N) (5*N) n (want s i j r top D N) spread:=by
  obtain ⟨v₀,v₁,v₂,v₃,v₄,v₅,v₆,v₇⟩:=ordinary a (sn.down size) lz hd he ht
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
  · simp [spread,Bank.Safe]
  intro d m
  simp only [spread,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals refine ⟨fs.down (by decide),by assumption,?_⟩
  all_goals
    simp only [Bank.source,want,address,Pane.key,ite_true,ite_false,Bool.false_eq_true,
     Shelf.axes,Shelf.rows,Shelf.cols,List.length_append]
    omega
#print axioms ready

theorem array (C:Codec F f) (I:InputROM b f)
    (plan : Bank.Plan H (D+11*physical inp.n) (5*physical inp.n) n
      (want s i j r top D (physical inp.n)) spread)
    (fixed : Const H.env)
    (site : Lines b p (Bank.series spread p) prog)
    (init : X.ix 16=D+11*physical inp.n)
    (st : Start prog inp (pack x X p) n)
    (buf : Buffer a.tab S (physical inp.n) (width inp.n) D X)
    (high : p+71≤n) (sn : Small b n):
    ∃Z J t, Run C I prog (state C H (pack x X p)) (.step (state C J (pack x Z (p+71)))) t ∧
      t≤Bank.price spread (5*physical inp.n) ∧ Hold H J ∧ Start prog inp (pack x Z (p+71)) n ∧
      Buffer a.tab S (physical inp.n) (width inp.n) D Z ∧ Z.mem=X.mem ∧
      (∀j,j<10∨22<j→Z.ix j=X.ix j) ∧ Press.Inputs s i j r D (physical inp.n) top Z:=by
  obtain ⟨Z,J,t,run,cost,h,step,v,me,unch,wr⟩:=Bank.fill C I site plan fixed
    (by simp [spread]) init st buf high sn
  refine ⟨Z,J,t,run,cost,h,step,v,me,?_,?_⟩
  · intro k hk
    apply unch
    intro d m
    simp only [spread,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp <;> omega
  simp only [spread,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at wr
  exact ⟨⟨wr.2.2.2.2.2.2.2.2.2,wr.2.2.2.1,wr.2.2.2.2.1,wr.2.2.2.2.2.1,wr.2.2.2.2.2.2.1,
    wr.2.2.2.2.2.2.2.1,wr.2.2.2.2.2.2.2.2.1⟩,wr.1,wr.2.1,wr.2.2.1⟩
#print axioms array

end Stage

end Fuse
end Flow
end WordRAM.Native.Consult.Track

