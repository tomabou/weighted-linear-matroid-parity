import PortChartGaugeFilePlan

/-! Read the split compacted records. The former logical key, current compacted key and the two physical line labels are deliberately different words. -/
namespace PortGauge
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun)
open PortPivot (Bid)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live Returned)

open StencilGaugeLane (flags)
open StencilClipLane (Bits)
open StencilPivotBuild (probe firstFee)
open PortChart.PriceBank (At ptrs read)
open StencilPivotWindow (ceiling bounds)

set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
namespace Trim
variable {F P : Type} {u : Input F P} {t : Table} {d r : Nat} {x y z : Ctrl F P}
    {i j k n p : Nat} {ys : List Nat} {H : Nat→Bool} {rev : Bool} {s s₂ : Store F}
    {l : Nat} {a : Recipe .rect (2*l) (4*l+1)}

open PortChart.Replay (Untouched hop jumped hopRun)
open Seek (Query Ready Bank Cells)
variable {K A B J M N R E W : Nat} {q : Query P}


variable {S D L V U X T C : Nat} {rs cs xs : List Nat}

variable {rmap cmap : Nat→Nat} {dest : Nat} {mat : Nat→Nat→F}


open Deck (Gap key)
open Form (Raw Patch)
open Reroll (Item control Same routed)
variable {Z Y : Nat} {fs : Nat→Nat→Bool} {ks : List Nat}

open ForestLine.Executable (Proposal)
open PortChart.Exit (Harvest Annotated rack reserve)
open PortBatchArchive (Banks)
open PortChart.Exit.Reopen (tip)
open PortChart.Exit.Reopen.Gauge (row)
open PortChart.Exit.Reopen.Gauge.Device (rotate)
open StencilPivotQueue (Pairs)
open StencilClipSpec (agrees)
open ParityPriceDigits (count)
open ParityPrice (Lex)
open ParityPeelPass (Gate)
variable {h : Harvest F P} {S₀ : Labels} {B₀ N₀ : List Nat}
   {v : PortPrefix.Book F P} {r₀ : PortRoster.Roster} {xs₀ : Pairs} {d₀ : PortPivot.Bid}
   {resume : Nat} {w : Ctrl F P} {p₀ : Region} {b : Proposal F (Lex P)}

namespace Yard
open PortScanSort (levels)
open PortScanArena (Arena limit)
open PortFreshBank (top)
variable {R₀ Q : Nat}

namespace Files
open PortChart.Exit (Books)
open PortChart.Exit.Compact (Alias ledger)
open PortArm (owner slot Directory)
open PortRole (bank)
open PortScanArena (mark)
open PortSignedCap (roleAt)
open PortGauge.Trim.Pack (Stamped Seal)
variable {F₀ D₀ S₁ M₁ C₁ R₁ Q₁ H₀ T₀ : Nat} {v₀ : Books P}
    {a₀ b₀ : Alias} {d₁ : ForestLine.Executable.Desk F P} {f : Nat→Nat}
    {ms : Nat→Option Nat}

variable {o : Nat}

structure Control (x : Ctrl F P) (N J D E S M F₀ T U : Nat) : Prop where
  dim : x.index 1=N
  card : x.index 10=J
  prior : x.index 22=D
  dest : x.index 23=S
  halt : x.index 24=E
  mask : x.index 25=M
  deck : x.index 26=F₀
  role : x.index 27=U
  mode : x.index 28=0
  mark : x.index 29=T

theorem Control.keep (p : Control x N J D E S M F₀ T U)
    (f : ∀i,i=1 ∨ i=10 ∨ 22≤i ∧ i≤29 → y.index i=x.index i) :
    Control y N J D E S M F₀ T U :=
  ⟨(f _ (by decide)).trans p.dim,(f _ (by decide)).trans p.card,
    (f _ (by decide)).trans p.prior,(f _ (by decide)).trans p.dest,
    (f _ (by decide)).trans p.halt,(f _ (by decide)).trans p.mask,
    (f _ (by decide)).trans p.deck,(f _ (by decide)).trans p.role,
    (f _ (by decide)).trans p.mode,(f _ (by decide)).trans p.mark⟩

structure Seen (x : Ctrl F P) (A : Nat) (w : Books P) (k o : Nat) : Prop where
  src : x.index 14=A
  key : x.index 15=k
  prior : x.index 19=o
  left : x.index 20=(w.link k).1
  right : x.index 21=(w.link k).2

theorem Seen.keep (v : Seen x A v₀ k o)
    (f : ∀i,14≤i → i≤21 → y.index i=x.index i) : Seen y A v₀ k o :=
  ⟨(f _ (by decide) (by decide)).trans v.src,(f _ (by decide) (by decide)).trans v.key,
    (f _ (by decide) (by decide)).trans v.prior,(f _ (by decide) (by decide)).trans v.left,
    (f _ (by decide) (by decide)).trans v.right⟩

def read₁ : List Atom := [.mov 12 10,.inc 12,.inc 12,.get 13 12,.inc 12,.get 14 12]
def read₂ : List Atom := [.inc 12,.get 15 12,.inc 12,.get 16 12,.inc 12,.get 17 12]
def read₃ : List Atom := [.lit 18 0,.get 19 22]
def facing (rev : Bool) : List Atom :=
  if rev then [.mov 20 17,.mov 21 16] else [.mov 20 16,.mov 21 17]
def load := ((block read₁ ;;ₚ block read₂) ;;ₚ block read₃) ;;ₚ fork (.le 13 18) (block (facing false)) (block (facing true))


variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}



theorem readFront (sc : Scalars P) (u : Input F P)
    (p : x.index 10=J) (lo : 49≤J) :
    ∃y,Runs sc u (block read₁) x y 6 ∧ Untouched x y 12 14 ∧
      y.index 12=J+3 ∧ y.index 13=x.index (J+2) ∧ y.index 14=x.index (J+3) := by
  let y:=after sc x read₁
  refine ⟨y,straight sc u x _,⟨?_,rfl,rfl,rfl⟩,?_,?_,?_⟩
  · intro i g
    simp only [y,read₁,after,act]
    repeat rw [set_ne _ _ (by omega)]
  all_goals simp [y,read₁,after,act,setI,put,p,show J+2≠12 by omega,
    show J+3≠12 by omega,show J+3≠13 by omega]

theorem readBack (sc : Scalars P) (u : Input F P)
    (p : x.index 12=J+3) (lo : 49≤J) :
    ∃y,Runs sc u (block read₂) x y 6 ∧ Untouched x y 12 17 ∧
      y.index 13=x.index 13 ∧ y.index 14=x.index 14 ∧
      y.index 15=x.index (J+4) ∧ y.index 16=x.index (J+5) ∧ y.index 17=x.index (J+6) := by
  let y:=after sc x read₂
  refine ⟨y,straight sc u x _,⟨?_,rfl,rfl,rfl⟩,rfl,rfl,?_,?_,?_⟩
  · intro i g
    simp only [y,read₂,after,act]
    repeat rw [set_ne _ _ (by omega)]
  all_goals simp [y,read₂,after,act,setI,put,p,show J+4≠12 by omega,
    show J+5≠12 by omega,show J+5≠15 by omega,show J+6≠12 by omega,show J+6≠15 by omega,
    show J+6≠16 by omega]

theorem loadRun (sc : Scalars P) (u : Input F P)
    (p : Control x N J D E S M F₀ T U) (h : SealAt x N J D A v₀ k o) (lo : 49≤J) (high : 49≤D) :
    ∃y,Runs sc u load x y 18 ∧ Untouched x y 12 21 ∧ Seen y A v₀ k o := by
  obtain ⟨a,p₁,f,addr,rev,ptr⟩:=readFront sc u p.card lo
  obtain ⟨v,p₂,q₁,rev',ptr',name,tip,bud⟩:=readBack sc u addr lo
  let m:=after sc v read₃
  have p₃ : Runs sc u (block read₃) v m 2:=straight sc u v _
  have step:=(p₁.seq p₂).seq p₃
  have g : m.index 13=x.index (J+2):=rev'.trans rev
  have s : m.index 14=A:=ptr'.trans (ptr.trans h.mask)
  have c : m.index 15=k:=name.trans ((f.same _ (by omega)).trans h.name)
  have t : m.index 16=x.index (J+5):=tip.trans (f.same _ (by omega))
  have b : m.index 17=x.index (J+6):=bud.trans (f.same _ (by omega))
  have z : m.index 18=0:=rfl
  have d : v.index 22=D:=(q₁.same _ (by decide)).trans ((f.same _ (by decide)).trans p.prior)
  have q : m.index 19=o:=by
    simp [m,read₃,after,act,setI,put,d,show D≠18 by omega,q₁.same D (by omega),
      f.same D (by omega),h.prior]
  have kept (rev : Bool) : Untouched x (after sc m (facing rev)) 12 21 := by
    refine ⟨?_,?_,?_,?_⟩
    · intro i hi
      cases rev <;>simp [facing,m,read₃,after,act,setI,put,show i≠20 by omega,
        show i≠21 by omega,show i≠19 by omega,show i≠18 by omega,
        q₁.same i (by omega),f.same i (by omega)]
    · cases rev <;> exact q₁.field.trans f.field
    · cases rev <;> exact q₁.val.trans f.val
    cases rev <;> exact q₁.res.trans f.res
  have links:=h.links
  by_cases e : x.index (J+2)=0
  · rw [ite_eq_left e] at links
    have yes : test m (.le 13 18):=by rw [test,g,z,e];omega
    have d : Runs sc u (block (facing false)) m (after sc m (facing false)) 2:=straight sc u m _
    exact ⟨_,(step.seq (Runs.yes yes d _)).mono (by omega),kept false,
      s,c,q,t.trans (congrArg Prod.fst links),b.trans (congrArg Prod.snd links)⟩
  rw [ite_eq_right e] at links
  have no : ¬test m (.le 13 18):=by rw [test,g,z];omega
  have d : Runs sc u (block (facing true)) m (after sc m (facing true)) 2:=straight sc u m _
  exact ⟨_,step.seq (Runs.no no d _),kept true,s,c,q,
    b.trans (congrArg Prod.fst links),t.trans (congrArg Prod.snd links)⟩

#print axioms loadRun

end Files
end Yard
end Trim
end PortGauge
