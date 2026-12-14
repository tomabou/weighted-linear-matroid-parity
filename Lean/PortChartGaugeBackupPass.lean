import PortChartGaugeBackupStep

/-! Linear passes over alternating key and bud strips, with the complementary strip retained at either offset. -/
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

namespace Backup
open Reroll (seek seekRun seekFee takeWord controlFloor)
variable {a₀ : Nat} {ds : List Nat} {o : Nat}

def tape (x : Ctrl F P) (stride o : Nat) : Nat→List Nat→Prop
  | _,[]=>True
  | D,k::ks => x.index (D+o)=k ∧ tape x stride o (D+stride) ks

theorem tape.move (a : tape x i o D ks) (ho : o<i)
    (f : ∀j,D≤j → j<D+i*ks.length → y.index j=x.index j) : tape y i o D ks := by
  induction ks generalizing D with
  | nil => trivial
  | cons k ks ih =>
    rw [List.length_cons,Nat.mul_succ] at f
    exact ⟨(f _ (by omega) (by omega)).trans a.1,ih a.2 (fun _ l h=>f _ (by omega) (by omega))⟩

theorem tape.unchanged (a : tape x 2 (1-o) D ks)
    (f : ∀j,j<ks.length → y.index (D+2*j+(1-o))=x.index (D+2*j+(1-o))) :
    tape y 2 (1-o) D ks := by
  induction ks generalizing D with
  | nil => trivial
  | cons k ks ih =>
    rw [List.length_cons] at f
    refine ⟨by simpa using (f 0 (by omega)).trans a.1,ih a.2 ?_⟩
    intro j l
    rw [show D+2+2*j=D+2*(j+1) by omega]
    exact f _ (by omega)

def pass (o : Nat) := loop (.le 18 26) (step o)

structure Result (x y : Ctrl F P) (o D : Nat) (ks : List Nat) : Prop where
  frame : Frame x y D (D+2*ks.length)
  data : tape y 2 o D ks
  retain : ∀j,j<ks.length → y.index (D+2*j+(1-o))=x.index (D+2*j+(1-o))

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
theorem passRun (sc : Scalars P) (u : Input F P) (ho : o≤1)
    (e : x.index 18=B+7*ks.length) (b : x.index 26=B) (c : x.index 27=D)
    (a : tape x 7 o B ks) (lo : 49≤B) (sep : B+7*ks.length≤D) :
    ∃y,Runs sc u (pass o) x y (ks.length*13+1) ∧ Result x y o D ks := by
  induction ks generalizing B D x with
  | nil =>
    have endP : test x (.le 18 26) := by simp [test,e,b]
    exact ⟨x,(Runs.stop sc u endP (step o)).mono (by decide),
      ⟨Frame.refl x D _,trivial,fun _ _=>rfl⟩⟩
  | cons k ks ih =>
    rw [List.length_cons] at e sep
    have go : ¬ test x (.le 18 26) := by rw [test,e,b];omega
    obtain ⟨m,p,f⟩ := stepRun sc u ho lo b c (by omega)
    have pos : m.index 18=B+7+7*ks.length := by
      rw [f.same _ (by decide) (by decide) (by decide) (by omega),e];omega
    have tail : tape m 7 o (B+7) ks := a.2.move (by omega)
      (fun _ l h=>f.frame.ix _ (by unfold fixed;omega) (by omega))
    obtain ⟨y,q,g⟩ := ih pos f.src f.dst tail (by omega) (by omega)
    have fr := f.frame.merge g.frame (by omega) (by omega)
    rw [show D+2+2*ks.length=D+2*(k::ks).length by simp;omega] at fr
    refine ⟨y,(Runs.again go p q).mono (by rw [List.length_cons];omega),⟨fr,
      ⟨(g.frame.ix _ (by unfold fixed;omega) (by omega)).trans (f.data.trans a.1),g.data⟩,?_⟩⟩
    intro j hj
    rw [List.length_cons] at hj
    cases j with
    | zero =>
      exact (g.frame.ix _ (by unfold fixed;omega) (by omega)).trans
        (f.same _ (by omega) (by omega) (by omega) (by omega))
    | succ j =>
      rw [show D+2*(j+1)=D+2+2*j by omega,g.retain _ (by omega)]
      exact f.frame.ix _ (by unfold fixed;omega) (by omega)

def cmd (t : Table) (o : Nat) := load t ;;ₚ pass o
def bill (n k : Nat) := loadFee n+(k*13+1)

theorem run (sc : Scalars P) (t : Table) (u : Input F P) (ho : o≤1)
    (dim : x.index 1=physical u.n) (p : Words x (control t u.n) p₀)
    (e : p₀.E=p₀.B+7*ks.length) (low : 49≤p₀.B) (sep : p₀.E≤p₀.X)
    (a : tape x 7 o p₀.B ks) :
    ∃y,Runs sc u (cmd t o) x y (bill u.n ks.length) ∧ Result x y o (p₀.X+physical u.n) ks := by
  obtain ⟨m,f,r,s,endP,cur⟩ := loadRun sc t u dim p
  have a' := a.move (y:=m) (by omega) (fun _ l h=>r.ix _ (by unfold fixed;omega) (by omega))
  obtain ⟨y,g,h⟩ := passRun sc u ho (endP.trans e) s cur a' low (by omega)
  exact ⟨y,f.seq g,⟨r.merge h.frame (by omega) (by omega),h.data,fun i l=>(h.retain i l).trans
    (r.ix _ (by unfold fixed;omega) (by omega))⟩⟩

#print axioms run

end Backup
end Trim
end PortGauge
