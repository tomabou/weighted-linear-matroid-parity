import PortOwnerGroup
/-! The directional predecessor pass. Multiple active axes of a single owner can only repeat the same idempotent substitution. Inactive headers remain byte-for-byte unchanged. -/
namespace PortOwnerView
open Lean.Grind ParityCode ParityPrice ParityMachine
open ForestLine.Executable (Book Desk Frontline Shelf)
open PortChart.Exit (Books Network)
open PortBill (physical)
open TensorBlocks (Table)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {R N k i j l : Nat}
  {a d a₁ d₁ : Desk F P} {ms ds ms₁ ds₁ : Nat→Option Nat} {x y : Ctrl F P}
  {w v : Books P}


open PortChart hiding physical
open PortChart.Replay (hop hopRun jumped Untouched)
open PortGauge.Trim.Yard (runUp runUpRun vault)
open PortGauge.Trim.Yard.Files (rootCell)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortScanArena (Arena)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {z : Ctrl F P} {V H D C S M A B E L T n r : Nat}

namespace Arm

open BoardWalk (Legs)
open PeelArray (Block)
open PortArm (slot owner pointer Directory)
open PortArm.Donor (bank Tagged)
open ParityGuard (Role)
variable {xs : Legs} {g d₀ y₀ t₀ m o U J K Q W Y : Nat}

namespace Redirect

variable {owner₀ : Nat→Nat}

def bump:=block [.inc 18,.inc 19,.inc 19,.inc 20,.inc 21]
def scan:=loop (.le 1 18) (call ;;ₚ bump)

structure Info (x : Ctrl F P) (T U A S D N j : Nat) : Prop where
  dim : x.index 1=N
  zero : x.index 16=0
  one : x.index 17=1
  count : x.index 18=j
  pos : x.index 19=slot T j
  role : x.index 20=U+j
  roster : x.index 21=A+j
  old : x.index 23=S
  new : x.index 24=D

structure Room (T U A N : Nat) : Prop where
  low : 49≤A
  clear : A+N≤T
  high : T+6*N≤U

def Reach (x : Ctrl F P) (T U A j n l : Nat) :=
  ∃i,j≤i ∧ i<j+n ∧ lit x (A+i) (U+i) ∧ x.index (slot T i)+1=l

def safe (i : Nat) := i≤17 ∨ i=22 ∨ 23≤i ∧ i≤25 ∨ 30≤i

structure Applied (x y : Ctrl F P) (T U A S D j n : Nat) : Prop where
  yes : ∀l,49≤l→Reach x T U A j n l→y.index l=rot S D (x.index l)
  no : ∀l,safe l→¬Reach x T U A j n l→y.index l=x.index l
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem bumpRun (sc : Scalars P) (u : Input F P) (h : Info x T U A S D N j) :
    ∃y,Runs sc u bump x y 5 ∧ Info y T U A S D N (j+1) ∧
      (∀i,i<18 ∨ 21<i→y.index i=x.index i) ∧
      y.field=x.field ∧ y.value=x.value ∧ y.result=x.result := by
  let y:=after sc x [.inc 18,.inc 19,.inc 19,.inc 20,.inc 21]
  have hold (i : Nat) (m : i<18 ∨ 21<i) : y.index i=x.index i:=by
    simp [y,after,act,setI,put,show i≠18 by omega,show i≠19 by omega,
      show i≠20 by omega,show i≠21 by omega]
  refine ⟨y,straight sc u x _,⟨h.dim,h.zero,h.one,?_,?_,?_,?_,h.old,h.new⟩,hold,rfl,rfl,rfl⟩ <;>
    simp [y,after,act,setI,put,h.count,h.pos,h.role,h.roster,slot] <;>omega

theorem Reach.live (h : PortArm.Slots T N x owner₀) (e : Reach x T U A j n l)
    (last : j+n≤N) : T+2*N<l ∧ l<T+6*N := by
  obtain ⟨i,a,b,_,d⟩:=e
  have small:=h.bounded i (by omega)
  rw [h.addr i (by omega),owner] at d
  omega

theorem scanRun (sc : Scalars P) (u : Input F P) (n : Nat) (a : Info x T U A S D N j)
    (room : Room T U A N) (slot₀ : PortArm.Slots T N x owner₀) (last : j+n=N) :
    ∃y,Runs sc u scan x y (22*n+1) ∧ Applied x y T U A S D j n:=by
  induction n generalizing x j with
  | zero=>
    have t : test x (.le 1 18):=by rw [test,a.dim,a.count];omega
    refine ⟨x,Runs.stop sc u t _,?_,fun _ _ _=>rfl,rfl,rfl,rfl⟩
    rintro l _ ⟨i,v,w,_⟩
    omega
  | succ n ih=>
    have t : ¬test x (.le 1 18):=by rw [test,a.dim,a.count];omega
    have lo:=room.low
    have gap:=room.clear
    have hi:=room.high
    let B:=owner T N (owner₀ j)+1
    have small:=slot₀.bounded j (by omega)
    have low : T+2*N<B:=by unfold B owner;omega
    have high : B<T+6*N:=by unfold B owner;omega
    have hit : x.index (slot T j)+1=B:=by rw [slot₀.addr _ (by omega)]
    obtain ⟨v,o,e⟩:=callRun sc u a.zero a.one a.old a.new a.pos a.role a.roster hit
      (by omega) (by unfold slot;omega) (by omega)
    have c (i : Nat) (h : i≤25) : v.index i=x.index i:= e.keep _ (by omega) (by omega)
    have av : Info v T U A S D N j := ⟨(c _ (by decide)).trans a.dim,
      (c _ (by decide)).trans a.zero,(c _ (by decide)).trans a.one,(c _ (by decide)).trans a.count,
      (c _ (by decide)).trans a.pos,(c _ (by decide)).trans a.role,(c _ (by decide)).trans a.roster,
      (c _ (by decide)).trans a.old,(c _ (by decide)).trans a.new⟩
    obtain ⟨z,w,az,hz,zf,zv,zr⟩:=bumpRun sc u av
    have hold (l : Nat) (s : safe l) (ne : l≠B) : z.index l=x.index l:=by
      unfold safe at s
      exact (hz _ (by omega)).trans (e.keep _ (by omega) ne)
    have sv : PortArm.Slots T N z owner₀:=
      ⟨slot₀.bounded,fun i m=>(hold _ (by unfold slot safe;omega)
        (by unfold slot;omega)).trans (slot₀.addr i m),
       fun i m=>(hold _ (by unfold slot safe;omega) (by unfold slot;omega)).trans (slot₀.name i m)⟩
    have res (i : Nat) (h:i<N) : lit z (A+i) (U+i) ↔ lit x (A+i) (U+i):=by
      rw [lit,lit,hold _ (by unfold safe;omega) (by omega),hold _ (by unfold safe;omega) (by omega)]
    obtain ⟨y,g,s⟩:=ih az sv (by omega)
    have act (l : Nat) : Reach x T U A j (n+1) l ↔
        (lit x (A+j) (U+j) ∧ B=l) ∨ Reach z T U A (j+1) n l:=by
      constructor
      · rintro ⟨i,m,n₀,p,h⟩
        by_cases eq:i=j
        · subst i;exact .inl ⟨p,hit.symm.trans h⟩
        exact .inr ⟨i,by omega,by omega,(res _ (by omega)).mpr p,
          (congrArg (·+1) ((sv.addr i (by omega)).trans (slot₀.addr _ (by omega)).symm)).trans h⟩
      rintro (⟨v,c⟩|⟨i,m,n₀,p,h⟩)
      · exact ⟨j,by omega,by omega,v,hit.trans c⟩
      exact ⟨i,by omega,by omega,(res _ (by omega)).mp p,
        (congrArg (·+1) ((slot₀.addr i (by omega)).trans (sv.addr _ (by omega)).symm)).trans h⟩
    refine ⟨y,(Runs.again t (o.seq w) g).mono (by omega),?_,?_,s.field.trans (zf.trans e.field),
      s.val.trans (zv.trans e.val),s.res.trans (zr.trans e.res)⟩
    · intro l m h
      have safe₀ : safe l:=by unfold safe;omega
      by_cases fst:lit x (A+j) (U+j) ∧ B=l
      · obtain ⟨p,rfl⟩:=fst
        have b: z.index B=rot S D (x.index B):=(hz _ (by omega)).trans (e.positive p)
        by_cases second:Reach z T U A (j+1) n B
        · rw [s.yes _ m second,b,twice]
        rw [s.no _ safe₀ second,b]
      rw [s.yes _ m (((act l).mp h).resolve_left fst)]
      by_cases be:B=l
      · subst l;rw [hz _ (by omega),e.dark (fun p=>fst ⟨p,rfl⟩)]
      rw [hold _ safe₀ (Ne.symm be)]
    intro l sl no
    rw [s.no _ sl (fun p=>no ((act l).mpr (.inr p)))]
    by_cases be:B=l
    · subst l;rw [hz _ (by omega),e.dark (fun p=>no ((act B).mpr (.inl ⟨p,rfl⟩)))]
    exact hold _ sl (Ne.symm be)

#print axioms scanRun

end Redirect

end Arm

end PortOwnerView

