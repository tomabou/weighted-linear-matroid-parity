import PortChartGaugeTrimShape

/-! Retain the same raw input cards through a pivot, a canonical map rebuild and both cleanup passes. Explicitly exclude [T,T+2N), even for pointed-to mask data. -/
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

theorem ptrs.parts (a : ptrs x N B R (xs++ys)) :
    ptrs x N B R xs ∧ ptrs x N (B+7*xs.length) (R+N*xs.length) ys := by
  induction xs generalizing B R with
  | nil => exact ⟨trivial,by simpa using a⟩
  | cons i xs ih =>
    obtain ⟨l,r⟩ := ih a.2
    rw [List.length_cons,show B+7*(xs.length+1)=B+7+7*xs.length by omega,
      show R+N*(xs.length+1)=R+N+N*xs.length by rw [Nat.mul_succ];omega]
    exact ⟨⟨a.1,l⟩,r⟩

variable {gs : List (Gate Nat)} {tags : ParityInstall.Tags Nat} {m : Nat→Nat}

theorem movePrior (c : Polish.list N M A x J gs) (a : ptrs x N J R ks)
    (len : gs.length=ks.length) (lo : B≤J) (hi : B≤R)
    (keep : ∀i,B≤i → i<A → y.index i=x.index i) : Polish.list N M A y J gs := by
  induction gs generalizing J R ks with
  | nil => trivial
  | cons g gs ih =>
    cases ks with
    | nil => simp at len
    | cons k ks =>
      rw [List.length_cons,List.length_cons,Nat.succ.injEq] at len
      have top := c.1.high
      have last := c.1.last
      have first := c.1.first
      have ptr := a.1
      have fix (i : Nat) (e : i<7) : y.index (J+i)=x.index (J+i) := keep _ (by omega) (by omega)
      refine ⟨⟨c.1.low,top,(fix 0 (by decide)).trans c.1.tip,(fix 1 (by decide)).trans c.1.bud,
        (fix 2 (by decide)).trans c.1.mode,by rw [fix _ (by decide)];exact first,
        by rw [fix _ (by decide)];exact last,?_,(fix 6 (by decide)).trans c.1.scratch,
        c.1.row,c.1.column⟩,ih c.2 a.2 len (by omega) (by omega)⟩
      intro i e
      rw [fix 3 (by decide),keep _ (by omega) (by omega),c.1.source i e]

theorem moveCopies (c : PortTwin.cards N M A x tags m J gs) (a : ptrs x N J R ks)
    (len : gs.length=ks.length) (lo : B≤J) (hi : B≤R)
    (keep : ∀i,B≤i → i<A → y.index i=x.index i) : PortTwin.cards N M A y tags m J gs := by
  induction gs generalizing J R ks with
  | nil => trivial
  | cons g gs ih =>
    cases ks with
    | nil => simp at len
    | cons k ks =>
      rw [List.length_cons,List.length_cons,Nat.succ.injEq] at len
      have top := c.1.high
      have last := c.1.last
      have first := c.1.first
      have ptr := a.1
      have fix (i : Nat) (e : i<7) : y.index (J+i)=x.index (J+i) := keep _ (by omega) (by omega)
      refine ⟨⟨c.1.low,top,(fix 0 (by decide)).trans c.1.tip,(fix 1 (by decide)).trans c.1.bud,
        (fix 2 (by decide)).trans c.1.mode,by rw [fix _ (by decide)];exact first,
        by rw [fix _ (by decide)];exact last,?_,(fix 4 (by decide)).trans c.1.origin,
        (fix 5 (by decide)).trans c.1.image,(fix 6 (by decide)).trans c.1.scratch,
        c.1.fromRow,c.1.fromCol,c.1.toRow,c.1.toCol⟩,ih c.2 a.2 len (by omega) (by omega)⟩
      intro i e
      rw [fix 3 (by decide),keep _ (by omega) (by omega),c.1.source i e]

variable [Field F] [DecidableEq F]

theorem Resident.move (a : Resident t u b p₀ x)
    (fixed : ∀i, control t u.n≤i → i<p₀.A → i<p₀.T ∨ p₀.T+2*physical u.n≤i →
      y.index i=x.index i)
    (room : p₀.A≤y.index (header t+1)) (paid : charges y b.p p₀.B (b.old++b.new)) :
    Resident t u b p₀ y := by
  have o := a.place.order
  have endAt := a.place.endAt
  have close := a.place.limit
  have above (i : Nat) (l : p₀.B≤i) (h : i<p₀.A) : y.index i=x.index i :=
    fixed _ (by omega) h (by omega)
  obtain ⟨old,new⟩ := a.addr.parts
  rw [←a.place.middle] at new
  exact ⟨a.place,room,held a.ctrl (fun _ h d=>fixed _ h (by omega) (by omega)),
    (fixed _ (by omega) (by omega) (by omega)).trans a.old,
    rawMove a.raw (fun _ l h=>above _ (by omega) (by omega)),
    movePrior a.prior old (by simp [Proposal.oldGates]) (Nat.le_refl _) (by omega) above,
    moveCopies a.copies new (by simp [Proposal.newGates,ParityConnect.reserved])
      (by omega) (by omega) above,
    a.addr.move (fun _ l h=>above _ l (by omega)),paid⟩

#print axioms Resident.move
end Trim
end PortGauge
