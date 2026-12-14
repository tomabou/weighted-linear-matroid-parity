import PortMaskWrite
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Exact in-place lift from the source endpoint mask to the full mask,
including inactive copied labels, and its two on-walk populations. -/
namespace PortTwin
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live Returned)
open PortGauge.Deck (Gap Guard Anchor Saved Changes Still Focus Source Copy key steer steerFee)
open StencilGaugeLane (flags)
open ParityPeelPass (Gate)
open ParityInstall (Tags write build)
open PortChart.Replay (Untouched)
set_option maxHeartbeats 1900000
set_option maxRecDepth 6300
set_option linter.unusedSectionVars false

variable {F P : Type} {u : Input F P} {t : Table} {x y z : Ctrl F P}
    {N M A J E k i j n : Nat} {ps : List (Gate Nat)} {p : Gate Nat}
    {a : Tags Nat} {m : Nat→Nat} {s s₁ s₂ : Store F} {l : Nat}
    {col rev : Bool}


namespace Masks
open PortChart.Exit (Harvest Books)
open ForestLine.Executable (Desk Proposal)
open PortGauge.Reroll (control)
open PortTwin.Seed (scratch)
open PortClipVacant (Pair Zero)
variable {h : Harvest F P} {w : Books P} {v b d r T U B Z H D N₀ W Q : Nat}
  {keys L X Y : List Nat} {g : Nat→Bool}
open PortRoster (Roster Encoded Shows Slot)
variable {r₀ : Roster} {T₀ : Nat}

structure Written (T U D : Nat) (X Y : List Nat) (g : Nat→Bool)
    (x y : Ctrl F P) (i : Nat) : Prop where
  frame : Region D i x y
  next : Scan T U D i X Y g y
  data : ∀j<i,y.index (D+j)=(g j).toNat
  code : y.index 47=x.index 47
  stop : y.index 48=x.index 48
  work : y.index 27=x.index 27
  saved : ∀j,26≤j → j≤48 → y.index j=x.index j

def collect := loop (.le 1 14) write

structure Lifting (N D : Nat) (X Y : List Nat) (g : Nat→Bool)
    (x y : Ctrl F P) : Prop where
  frame : Region D N x y
  data : ∀j<N,y.index (D+j)=(g j).toNat
  code : y.index 47=x.index 47
  stop : y.index 48=x.index 48
  work : y.index 27=x.index 27
  saved : ∀j,26≤j → j≤48 → y.index j=x.index j
  rows : y.index 24=(X.filter g).length
  cols : y.index 25=(Y.filter g).length

def seeded : List Atom := [.lit 14 0,.lit 18 3,.lit 19 4,.lit 20 0,.lit 24 0,.lit 25 0]
def gather := block seeded ;;ₚ collect

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem collectRun (sc : Scalars P) (u : Input F P) (a : TableData N M T U D n k w X Y x)
    (q : Scan T U D 0 X Y (w.zones n k) x) :
    ∃ y,Runs sc u collect x y (N*18+1) ∧ Written T U D X Y (w.zones n k) x y N := by
  have lo:=a.lo
  have mid:=a.mid
  have bank:=a.bank
  have hi:=a.hi
  have dim {i : Nat} {y : Ctrl F P} (f : Region D i x y) :=
    (f.keep 1 (by decide) (by omega)).trans a.dim
  apply iterate (n:=N) (k:=16) (d:=.le 1 14) (body:=write)
    (fun i y=>Written T U D X Y (w.zones n k) x y i)
  · exact ⟨.refl _,q,fun _ h=>False.elim (by omega),rfl,rfl,rfl,fun _ _ _=>rfl⟩
  · intro i lt y p
    refine ⟨by rw [test,dim p.frame,p.next.count];omega,?_⟩
    have ay : TableData N M T U D n k w X Y y :=
      a.keep (fun _ l r=>p.frame.keep _ (by omega) (by omega)) (p.frame.keep _ (by decide) (by omega))
    obtain ⟨z,r,f,v,next,h₁,h₂,h₃,h₄⟩:=writeRun sc u ay p.next lt
    refine ⟨z,r,⟨fun k b e=>(f.keep k b (by omega)).trans (p.frame.keep k b (by omega)),
        f.field.trans p.frame.field,f.val.trans p.frame.val,f.res.trans p.frame.res⟩,
      next,?_,h₁.trans p.code,h₂.trans p.stop,h₃.trans p.work,fun j l r=>(h₄ _ l r).trans (p.saved j l r)⟩
    intro j hj
    by_cases e:j=i
    · subst j;exact v
    exact (f.keep _ (by omega) (by omega)).trans (p.data _ (by omega))
  intro y stop
  rw [test,dim stop.frame,stop.next.count];omega

theorem gatherRun (sc : Scalars P) (u : Input F P) (a : TableData N M T U D n k w X Y x)
    (nd : (X++Y).Nodup) (small : PeelArray.bound N (X++Y))
    (src : x.index 17=T) (role : x.index 16=U) (dst : x.index 21=D) :
    ∃ y,Runs sc u gather x y (6+(N*18+1)) ∧ Lifting N D X Y (w.zones n k) x y := by
  let v:=after sc x seeded
  have run : Runs sc u (block seeded) x v 6:=straight sc u x _
  have keep (i : Nat) (g : i<11 ∨ i=22 ∨ 26≤i) : v.index i=x.index i := by
    simp only [v,seeded,after,act];repeat rw [set_ne _ _ (by omega)]
  have b : TableData N M T U D n k w X Y v := a.keep
    (fun _ l _=>keep _ (by omega)) (keep 1 (by decide))
  have q : Scan T U D 0 X Y (w.zones n k) v := ⟨rfl,role,src,rfl,rfl,rfl,dst,rfl,rfl⟩
  obtain ⟨y,e,g⟩:=collectRun sc u b q
  obtain ⟨pa,pb⟩:=PortBitmap.pair nd small
  exact ⟨y,run.seq e,⟨fun k h l=>(g.frame.keep _ h l).trans (keep _ (by omega)),
    g.frame.field,g.frame.val,g.frame.res⟩,g.data,g.code,g.stop,g.work,
    fun j l r=>(g.saved _ l r).trans (keep _ (by omega)),
    g.next.row.trans (hits_eq pa),g.next.col.trans (hits_eq pb)⟩

#print axioms collectRun
#print axioms gatherRun
end Masks
end PortTwin
