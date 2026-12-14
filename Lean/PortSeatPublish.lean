import PortSeatMove
/-! Export all old and all fresh route masks to the fixed vault interval; preserve card and backing-mask geometry. -/
namespace PortSeat
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open ForestLine.Executable (Book Frontline Shelf Desk)
open PortChart.Replay (Untouched hop hopRun jumped)
open PortGauge.Form (Raw Patch fixed)
open PortGauge.Trim (rawMove Region)
open PortArm.Stack (Keep)
open PortRoster (Roster Layout Slot Encoded Shows)
set_option maxHeartbeats 1400000
set_option maxRecDepth 4800
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E H J K L M N R S T U V W X Y Z : Nat}
  {xs ys rs cs : List Nat} {f : Frontline F P} {a : Desk F P} {g : Shelf F}
  {p₀ : Region}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P}

open PortController (grand)
open PortChart.Exit (Books graph Vault)
open PortChart.Exit.Reopen (headKey bud tip cabin role marker desk stage)
open PortRecordStart (classAt xorWord)
open PortRole (Words bank)
open PortClockShift (code)
open PortScanArena (Arena mark)
open PortFreshBank (Space)
open PortArm (Directory slot owner)
open PortArm.Donor (Tagged)
open PortRoster.Stem (encode)
open ParityPrice (Lex)
variable {w : Books P} {routes : Nat→List Nat} {origin : Lex P}
open PortGauge.Reroll (takeWord takeWordRun)
open PortArm.Donor renaming bank → tagBank
open PortChart.Exit (Harvest)
open PortChart.Exit.Reopen
open PortChart.Exit.Reopen.Gauge (Pick Tray traverse visit)
open PortChart.Exit.Reopen.Gauge.Heritage (Log initialLog record listAt port write)
open PortChart.Exit.Compact (Alias paths ledger)
variable {a₀ b₀ : Alias} {f₀ : Pick F} {log₀ : Log F} {vis : Nat→Bool}
  {js : List (Nat × Option Nat)} {h : Harvest F P}
variable {pick : Option Nat} {O I : Nat}
variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
open PortChart.Exit (reserve rack roster)
open PortChart.Exit.Reopen.Gauge.Heritage (nextRoutes selector)
open PortChart.Exit.Compact (address)
open PortGauge.Trim (Logged)
open PortGauge.Trim.Pack (Mappings Stamped forward)
open PortGauge.Reroll (control controlFloor)
open PortGauge.Trim.Yard (Fenced vault)
open PortGauge.Trim.Pack (Seal)

def publish := loop (.le 24 22) oneRoute

def LinkedStripes (x : Ctrl F P) (N D B l : Nat) :=
  ∀i<l,x.index (B+7*i+1)=D+N*i

theorem LinkedStripes.step (p : LinkedStripes x N O B (l+1)) (f : PatchOne x y N B D)
    (lo : 49≤B) (high : D+N≤B) : LinkedStripes y N (O+N) (B+7) l := by
  intro i m
  have e:=p (i+1) (by omega)
  rw [Nat.mul_succ,Nat.mul_succ N] at e
  rw [f.keep _ (by omega) (by omega) (by omega)]
  rw [show B+7+7*i+1=B+(7*i+7)+1 by omega,e]
  omega

theorem LinkedStripes.join (p : LinkedStripes y N (D+N) (B+7) l)
    (a : PatchOne x z N B D) (f : Shift z y (D+N) (D+N+N*l) (B+7) E)
    (lo : 49≤B) (top : D+N+N*l≤B) : LinkedStripes y N D B (l+1) := by
  intro i m
  cases i with
  | zero => rw [Nat.mul_zero,Nat.add_zero,f.keep _ (by omega) (by omega) (by omega),a.pointer,Nat.mul_zero,Nat.add_zero]
  | succ i =>
    rw [Nat.mul_succ,show B+(7*i+7)=B+7+7*i by omega,p _ (by omega),Nat.mul_succ N];omega

theorem PatchOne.out (a : PatchOne x y N B D) (size : B+7≤E) (f : Shift y z (D+N) (D+N+N*l) (B+7) E) :
    Shift x z D (D+N*(l+1)) B E := by
  refine ⟨?_,f.field.trans a.field,f.val.trans a.val,f.res.trans a.res⟩
  intro i t e k
  rw [Nat.mul_succ] at e
  rw [f.keep _ t (by omega) (by omega),a.keep _ t (by omega) (by omega)]

theorem relocateFace (a : Face n R x B w routes k)
    (h : PatchOne x y (physical n) B D)
    (f : Shift y z (D+physical n) (D+physical n+physical n*l) (B+7) E)
    (lo : 49≤D) (lower : R+281*physical n≤D)
    (top : D+physical n+physical n*l≤B) (size : B+7+7*l=E)
    (base : E≤x.index (B+3)) :
    Face n R z B w routes k := by
  have keep:=h.out (show B+7≤E by omega) f
  have low (i : Nat) (r₁ : 2≤i ∧ i≤6) : z.index (B+i)=x.index (B+i) :=
    keep.keep _ (by omega) (by rw [Nat.mul_succ];omega) (by omega)
  have ptr : z.index (B+1)=D :=
    (f.keep _ (by omega) (by omega) (by omega)).trans h.pointer
  have bit := low 3 (by decide)
  refine ⟨a.low,(low _ (by decide)).trans a.key,(low _ (by decide)).trans a.donor,
    bit.symm ▸ a.bitBase,by omega,?_,?_⟩
  · intro i r
    rw [bit,keep.keep _ (by omega) (by rw [Nat.mul_succ];omega) (by omega),a.bit i r]
  intro i r p
  rw [ptr,f.keep _ (by omega) (by omega) (by omega),h.copied i r,a.gate i r p]

def Pinned (x : Ctrl F P) (N M : Nat) : Nat→List Nat→Prop
  | _,[] => True
  | B,_::xs => M≤x.index (B+3) ∧ Pinned x N M (B+7) xs

theorem Pinned.keep (p : Pinned x N E B xs) (high : ∀j,B≤j→y.index j=x.index j) :
    Pinned y N E B xs := by
  induction xs generalizing B with
  | nil => trivial
  | cons k xs ih =>
    refine ⟨?_,ih p.2 (fun _ l=>high _ (by omega))⟩
    rw [high _ (by omega)];exact p.1

theorem still (a : Faces n R x w routes B xs) (pin : Pinned x (physical n) E B xs)
    (src : LinkedStripes x (physical n) O B xs.length)
    (zero : L≤O) (old : L≤B) (last : B+7*xs.length=E)
    (frame : ∀j,L≤j→(j<O+physical n*xs.length ∨ B≤j)→y.index j=x.index j) :
    Faces n R y w routes B xs := by
  induction xs generalizing B O with
  | nil => trivial
  | cons k xs ih =>
    rw [List.length_cons] at src last frame
    rw [Nat.mul_succ] at frame
    have ptr : x.index (B+1)=O:=by simpa only [Nat.mul_zero,Nat.add_zero] using! src 0 (by omega)
    have mask:=pin.1
    have j (i : Nat) : y.index (B+i)=x.index (B+i):=frame _ (by omega) (by omega)
    have tail : LinkedStripes x (physical n) (O+physical n) (B+7) xs.length:=by
      intro i l
      rw [show B+7+7*i=B+7*(i+1) by omega,src _ (by omega),Nat.mul_succ];omega
    refine ⟨⟨a.1.low,(j 4).trans a.1.key,(j 6).trans a.1.donor,?_,?_,?_,?_⟩,
      ih a.2 pin.2 tail (by omega) (by omega) (by omega) (fun _ l m=>frame _ l (by omega))⟩
    · rw [j];exact a.1.bitBase
    · rw [j];exact a.1.gateBase
    · intro i l
      rw [j,frame _ (by omega) (by omega),a.1.bit i l]
    intro i l m
    rw [j,frame _ (by omega) (by omega),a.1.gate i l m]

theorem publishRun (sc : Scalars P) (u : Input F P) (p : Cursor x (physical n) B E D)
    (h : Faces n R x w routes B xs) (pin : Pinned x (physical n) E B xs)
    (src : LinkedStripes x (physical n) O B xs.length)
    (lo : 49≤D) (lower : R+281*physical n≤D)
    (gap : D+physical n*xs.length≤O)
    (upper : O+physical n*xs.length≤B) (size : B+7*xs.length=E) :
    ∃y,Runs sc u publish x y (xs.length*(physical n*11+26)+1) ∧
      Shift x y D (D+physical n*xs.length) B E ∧
      LinkedStripes y (physical n) D B xs.length ∧ Faces n R y w routes B xs := by
  induction xs generalizing x O B D with
  | nil =>
    rw [List.length_nil] at size ⊢
    have done : test x (.le 24 22):=by rw [test,p.last,p.card];omega
    exact ⟨x,(Runs.stop sc u done oneRoute).mono (by omega),
      ⟨fun _ _ _ _=>rfl,rfl,rfl,rfl⟩,fun _ l=>False.elim (by omega),trivial⟩
  | cons k xs ih =>
    rw [List.length_cons,Nat.mul_succ] at gap upper
    rw [List.length_cons] at src size
    have go : ¬test x (.le 24 22):=by rw [test,p.last,p.card];omega
    have target : x.index (B+1)=O:=by simpa only [Nat.mul_zero,Nat.add_zero] using! src 0 (by omega)
    obtain ⟨v,q,j,c⟩:=oneRouteRun sc u p lo (by omega) (by omega)
    have same (l : Nat) (r : B+7≤l) : v.index l=x.index l :=
      j.keep _ (by omega) (by omega) (by omega)
    have tail:=src.step j (by omega) (by omega)
    have rest : Faces n R v w routes (B+7) xs := by
      have prev : LinkedStripes x (physical n) (O+physical n) (B+7) xs.length:=by
        intro i l
        rw [←same _ (by omega)];exact tail _ l
      exact still (L:=O) h.2 pin.2 prev (by omega) (by omega) (by omega)
        (fun _ l m=>j.keep _ (by omega) (by omega) (by omega))
    obtain ⟨y,r,f,d,e⟩:=ih c rest (pin.2.keep same) tail (by omega)
      (by omega) (by omega) (by omega) (by omega)
    refine ⟨y,(Runs.again go q r).mono ?_,j.out (by omega) f,d.join j f (by omega) (by omega),
      relocateFace h.1 j f lo lower (by omega) (by omega) pin.1,e⟩
    rw [List.length_cons,Nat.succ_mul];omega
#print axioms LinkedStripes.step
#print axioms LinkedStripes.join
#print axioms PatchOne.out
#print axioms relocateFace
#print axioms Pinned.keep
#print axioms still
#print axioms publishRun

end PortSeat
