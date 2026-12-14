import PortShadowLayer
/-! Preserve the same cache equations through the full paid post-pass. -/
/-! Use the signed installer on the surviving old shadow, physically trim and index the live masks, and run the gauging program. The next shadow and next active tape are outputs. -/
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

open Form (Booklet Compiled)
open PortChart.Exit.Reopen.Gauge
open Device (RawBoard start Scene)
open Deck (Guard)
variable {routes : Nat→List Nat} {c₀ : Nat}

variable [Field F] [DecidableEq F]
variable [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
    {sc : Scalars P}
theorem gaugeRunScored (a : Recipe .rect (2*l) (4*l+1)) (hc : Device.quota a≤c₀) (deg : Nat)
    (legal : u.Legal) (ok : h.Contact sc u) (busy : h.Busy u) (routes : Nat→List Nat)
    (p : Resident a.tab u h.board p₀ x) (b : Live a.tab u s x)
    (bound : ∀i∈(rack h.board).axes,i<physical u.n)
    (size : (rack h.board).axes.length≤physical u.n)
    (eq : eval s=h.board.table) (old : Shadow x p₀ h) :
    ∃ y s₂ j,Runs sc u (gauge a) x y (gaugeFee a u.n c₀ deg h.board.new.length j) ∧
      Scene a.tab u (Heritage.post h routes) (reserve h.board) p₀.M p₀.A y s₂ p₀.E [] ∧
      Last a.tab u h p₀ y ∧ Shield a.tab u p₀ x y ∧
      (∀i,p₀.E≤i → i<p₀.R → y.index i=x.index i) ∧
      j*width u.n+FiveStore.width s₂≤FiveStore.width s+h.board.new.length ∧
      2*(h.board.old++h.board.new).length≤physical u.n ∧
      PortShadow.Layer (physical u.n) p₀.S p₀.D h y := by
  obtain ⟨m,f,win,p₁,signed⟩ := PortSignInstall.run ok p b.live.factors.dim bound size old
  obtain ⟨live,f₁,w₁⟩ := installed legal p b win
  obtain ⟨z,q,d,f₂,_,_,pins,w₂⟩ := numbered legal ok p₁ live bound eq signed
  obtain ⟨y,s₂,j,r,⟨v,w,c,bk,ptr,e,guard⟩,a₁,cost,many,layer⟩ :=
    Device.runRawPinsScored a hc deg ok busy routes d pins
  obtain ⟨last,frame,above⟩ := keepLast legal p₁ d f₂ w₂ c bk ptr e guard
  have hn := Nat.lt_of_lt_of_le b.live.positive b.live.narrow
  change 2*(h.board.old++h.board.new).length≤physical u.n at many
  exact ⟨y,s₂,j,(f.seq (q.seq r)).mono (debitPaid _ _ _ _ _ _ hn size (by omega)),a₁,
    last,f₁.thenShield frame,fun _ l r=>(above _ l r).trans (w₁ _ l r),cost,many,layer⟩
open Reroll (orderBound)
open Polish (freshMatrix)
open PortCopyWalk (Done)
theorem resumeRunScored (a : Recipe .rect (2*l) (4*l+1)) (hc : Device.quota a≤c₀) (deg : Nat)
    (legal : u.Legal) (ok : h.Contact sc u) (busy : h.Busy u) (routes : Nat→List Nat)
    (q : Done a.tab u d₀ (initialLabels u h.board.B) v s x r₀ h xs xs₀ resume y)
    (p : Resident a.tab u h.board p₀ y) (shadow : Shadow y p₀ h) :
    ∃ z s₂ j k,Runs sc u (postCmd a) y z
      (resumeFee a u.n (count u) c₀ deg h.board.old.length h.board.new.length j k) ∧
      Scene a.tab u (Heritage.post h routes) (reserve h.board) p₀.M p₀.A z s₂ p₀.E [] ∧
      Last a.tab u h p₀ z ∧ Banks a.tab u d₀ (initialLabels u h.board.B') z ∧ z.result=y.result ∧
      (∀i,p₀.E≤i → i<p₀.R → z.index i=y.index i) ∧
      (j+k)*width u.n+FiveStore.width s₂≤2*h.board.old.length+5*h.board.new.length ∧
      2*(h.board.old++h.board.new).length≤physical u.n ∧
      PortShadow.Layer (physical u.n) p₀.S p₀.D h z := by
  obtain ⟨w,r,p',bank,live,val,res,keep⟩ := retained legal ok q p
  obtain ⟨m,s₁,j,g,e,cost,f,live'⟩ := Polish.cleanRun a ok (p'.bundle legal) live (FiveStore.initial_exact _)
  have low := p.place.lowerZone legal
  have ord := p.place.order
  have step := p.place.mask
  have zero : FiveStore.width (FiveStore.initial (Polish.freshMatrix h))=0 := rfl
  rw [zero,Nat.zero_add] at cost
  have bb := f.banks bank (by omega) (by omega) (by omega)
  have shadow' : Shadow m p₀ h := by
    intro i mi
    rw [Cache.raw,Deck.value,f.value,val]
    exact shadow _ mi
  obtain ⟨bound,size⟩ := boundsOn ok q
  obtain ⟨z,s₂,k,o,scene,last,shield,above,edits,many,layer⟩ :=
    gaugeRunScored a hc deg legal ok busy routes (p'.peeled legal f) live' bound size e shadow'
  refine ⟨z,s₂,j,k,(r.seq g).seq o,scene,last,shield.banks p.place legal bb,
    shield.result.trans (f.result.trans res),?_,?_,many,layer⟩
  · intro i l h
    exact (above _ l h).trans ((f.keep _ (by omega) (by omega) (by omega)).trans (keep _ l h))
  rw [Nat.add_mul]
  omega
open PortCopyWalk (Complete after addrAfter)
theorem closeScored (a : Recipe .rect (2*l) (4*l+1)) (hc : Device.quota a≤c₀) (deg : Nat)
    (legal : u.Legal) (ok : h.Contact sc u) (busy : h.Busy u) (routes : Nat→List Nat)
    (q : Complete a.tab u d₀ (initialLabels u h.board.B) v s x r₀ h p₀.A p₀.J s₂ j xs₀ resume y)
    (p : Resident a.tab u h.board p₀ y) (linked : Backup.Linked (physical u.n) p₀ y h.board)
    (room : Backup.room (physical u.n) p₀ (h.board.old++h.board.new).length)
    (shadow : Shadow y p₀ h) :
    y.pc=resume ∧ ∃ z s₃, Runs sc u (postCmd a) y z (passFee a u.n c₀ deg) ∧
      Closed a.tab u d₀ h p₀ routes z s₃ ∧
      PortShadow.Layer (physical u.n) p₀.S p₀.D h z := by
  obtain ⟨x₁,x₂,L,_,_,done,_⟩:=q.core
  obtain ⟨z,s₃,i,k,r,scene,last,b,empty,keep,edits,few,layer⟩:=
    resumeRunScored a hc deg legal ok busy routes done p shadow
  refine ⟨done.returned.pc,z,s₃,r.mono ?_,⟨scene,last,linked.move ?_,b,
    empty.trans done.returned.current.empty,few⟩,layer⟩
  · have hn := Nat.lt_of_lt_of_le legal.1 legal.2.1
    have f := few
    rw [List.length_append] at f
    refine paid a hn hc _ _ _ _ _ _ ?_ f (by omega)
    have m := legal.2.1
    unfold count physical Input.n at *
    omega
  intro i lo hi
  have l := p.place.axes
  unfold Backup.base at lo hi
  unfold Backup.room at room
  exact keep _ (by omega) (by omega)
#print axioms gaugeRunScored
#print axioms resumeRunScored
#print axioms closeScored

end Trim
end PortGauge
