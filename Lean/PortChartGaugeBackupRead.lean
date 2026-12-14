import PortChartGaugeBackupActual
import PortChartGaugeTrimResume

/-! The post-gauge tape still identifies both endpoint sides and every active raw key, link, charge and mark at explicit indexed addresses, in ledger order reversed. -/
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

open PortChart.Exit (Books)
open PortChart.Exit.Reopen (bud)
open Form (Booklet)
variable {book : Books P} {f : Nat→Gate Nat}

def linkAt (x : Ctrl F P) (J D : Nat) : Nat×Nat :=
  if x.index (J+2)=0 then (x.index J,x.index (D+1)) else (x.index (D+1),x.index J)

structure Reader (x : Ctrl F P) (N : Nat) (book : Books P) (J D R k : Nat) : Prop where
  name : x.index D=k
  top : x.index J=tip book k
  other : x.index (D+1)=bud book k
  side : x.index (J+2)=(rotate book k).toNat
  link : linkAt x J D=book.link k
  fee : Deck.value x J=book.q k
  ptr : x.index (J+3)=R
  mark : ∀i<N,x.index (R+i)=(book.sets k i).toNat

def mounted (x : Ctrl F P) (N : Nat) (book : Books P) : Nat→Nat→Nat→List Nat→Prop
  | _,_,_,[]=>True
  | J,D,R,k::ks=>Reader x N book J D R k ∧ mounted x N book (J+7) (D+2) (R+N) ks

theorem mount (b : Booklet x N S E A book J ks) (a : ptrs x N J R ks)
    (d : tape x 2 0 D ks) (r : tape x 2 1 D ((ks.map f).map PortTwin.bud))
    (corr : ∀k∈ks,PortTwin.bud (f k)=bud book k) :
    mounted x N book J D R ks := by
  induction ks generalizing J D R with
  | nil=>trivial
  | cons k ks ih=>
    have partner : x.index (D+1)=bud book k := r.1.trans (corr k List.mem_cons_self)
    have base := b.1
    refine ⟨⟨d.1,base.pivot,partner,base.mode,?_,base.base.pay,a.1,?_⟩,
      ih b.2 a.2 d.2 r.2 (fun i h=>corr i (List.mem_cons_of_mem _ h))⟩
    · rw [linkAt,base.mode,base.pivot,partner]
      cases e : book.sets k (book.link k).1 <;> simp [rotate,e,tip,bud,row]
    intro i m
    rw [←a.1]
    exact base.base.data _ m

theorem mounted.atIndex (d : mounted x N book J D R ks) (m : i<ks.length) :
    Reader x N book (J+7*i) (D+2*i) (R+N*i) ks[i] := by
  induction ks generalizing J D R i with
  | nil=>simp at m
  | cons k ks ih=>
    cases i with
    | zero=>simpa using d.1
    | succ i=>
      have z := ih d.2 (i:=i) (by simpa using m)
      rw [List.getElem_cons_succ,Nat.mul_succ N,show J+7*(i+1)=J+7+7*i by omega,
        show D+2*(i+1)=D+2+2*i by omega,show R+(N*i+N)=R+N+N*i by omega]
      exact z


variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
    {sc : Scalars P}

theorem readAll (ok : h.Contact sc u) (last : Last t u h p₀ x)
    (linked : Linked (physical u.n) p₀ x h.board) :
    mounted x (physical u.n) (reserve h.board) p₀.B (base (physical u.n) p₀) p₀.R
      (reserve h.board).cs.reverse := by
  change mounted _ _ _ _ _ _ (h.board.old++h.board.new).reverse.reverse
  rw [List.reverse_reverse]
  have p := linked.2
  rw [ok.annotation.gates] at p
  refine mount last.book last.addr linked.1 p ?_
  intro k mk
  rw [PortTwin.bud,←circle ok (ok.annotation.all.subset mk)]
  rfl

theorem readKey (ok : h.Contact sc u) (last : Last t u h p₀ x)
    (linked : Linked (physical u.n) p₀ x h.board) (mk : k∈(reserve h.board).cs) :
    ∃i,i<(reserve h.board).cs.length ∧ Reader x (physical u.n) (reserve h.board)
      (p₀.B+7*i) (base (physical u.n) p₀+2*i) (p₀.R+physical u.n*i) k := by
  obtain ⟨i,m,r⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr mk)
  rw [←r]
  exact ⟨i,by simpa using m,(readAll ok last linked).atIndex m⟩

#print axioms readAll
#print axioms readKey

end Backup
end Trim
end PortGauge
