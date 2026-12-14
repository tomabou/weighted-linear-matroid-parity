import PortSeatDrive
/-! Recover the exact birth paths of surviving old keys from the prior physical hook bank. -/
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
open PortGauge.Trim.Yard (vaultFee locate locateRun)
open FiveBound (width)
open PortChart.Exit.Reopen.Gauge.Heritage (post)
open PortChart.Exit.Compact (axis cut accounts routed chart Indexed)
open PortController (span)
open PortRefresh (Plan Prices)
open PortShadow (Signed)
open PortChart.Replay (many manyRun)
variable {G : Nat} {way : Bool}
theorem reread (s : Stamped x N w a₀ b₀ B D R xs)
    (lo : 49≤B) (ltD : 49≤D) (ltR : 49≤R)
    (cards : ∀j,B≤j→(j-B)%7≠1→y.index j=x.index j)
    (names : ∀j,D≤j→y.index j=x.index j)
    (bits : ∀j,R≤j→y.index j=x.index j) (val : y.value=x.value) :
    Stamped y N w a₀ b₀ B D R xs := by
  induction xs generalizing B D R with
  | nil => trivial
  | cons k xs ih =>
    obtain ⟨f,v⟩:=s
    refine ⟨⟨(names _ (by omega)).trans f.name,(cards _ (by omega) (by omega)).trans f.raw,
      (names _ (by omega)).trans f.old,(cards _ (by omega) (by omega)).trans f.side,
      (cards _ (by omega) (by omega)).trans f.ptr,(cards _ (by omega) (by omega)).trans f.key,
      (cards _ (by omega) (by omega)).trans f.top,(cards _ (by omega) (by omega)).trans f.donor,
      ?_,fun i h=>(bits _ (by omega)).trans (f.bits i h)⟩,?_⟩
    · rw [←f.fee];unfold PortGauge.Deck.value;rw [val]
    exact ih v (by omega) (by omega) (by omega) (fun _ m h=>cards _ (by omega) (by omega))
      (fun _ m=>names _ (by omega)) (fun _ m=>bits _ (by omega))

theorem rehydrate (lo : 49≤D) (hi : D+N*N≤L)
    (data : ∀k∈xs,let S:=x.index (G+bud w k);
                       D≤S ∧ S+N≤D+N*N ∧ ∀i<N,w.sets k i=true →
                         x.index (S+i)=(decide (i∈routes k)).toNat)
    (m : ∀i (hi : i<xs.length),y.index (B+7*i+1)=x.index (G+bud w xs[i]))
    (preserve : ∀j,D≤j→j<D+N*N→y.index j=x.index j) :
    History y N L w routes B xs := by
  induction xs generalizing B with
  | nil => trivial
  | cons k ks ih =>
    obtain ⟨a,b,c⟩:=data k (by simp)
    have p : y.index (B+1)=x.index (G+bud w k):=by
      simpa only [List.getElem_cons_zero,Nat.mul_zero,Nat.add_zero] using! m 0 (by simp)
    refine ⟨by omega,by omega,?_,ih (fun _ q=>data _ (List.mem_cons_of_mem _ q)) ?_⟩
    · intro i l s
      rw [p,preserve _ (by omega) (by omega),c i l s]
    intro i l
    have j:=m (i+1) (by simp only [List.length_cons,Nat.succ_lt_succ_iff,l])
    rw [List.getElem_cons_succ,show B+7*(i+1)=B+7+7*i by omega] at j
    exact j

def oldBuds (h : Harvest F P) := h.board.old.map (bud (reserve h.board))

theorem rawLabels
    (cards : Stamped x N (reserve h.board) a₀ b₀ B (X+N) R (reserve h.board).cs.reverse) :
    ∀i (hi : i<(oldBuds h).length),x.index (X+N+1+2*i)=(oldBuds h)[i] := by
  intro i hi
  change Stamped x N (reserve h.board) a₀ b₀ B (X+N) R (h.board.old++h.board.new).reverse.reverse at cards
  rw [List.reverse_reverse] at cards
  unfold oldBuds at *
  rw [List.length_map] at hi
  have l:=cards.atIndex (i:=i) (by rw [List.length_append];omega)
  have eq:=l.old
  rw [List.getElem_append_left hi,show X+N+2*i+1=X+N+1+2*i by omega] at eq
  rw [List.getElem_map]
  exact eq

theorem inherited (r : h.Restart sc u routes) (old : Hooks x u.n R h.ledger routes)
    (g : Near u.n R p₀) (a : Driven false x y (handle u.n R) p₀.B (oldBuds h)) :
    History y (physical u.n) (strips p₀.T (physical u.n)) (reserve h.board) routes p₀.B h.board.old := by
  have l:=g.low
  have q:=g.gap
  have k:=g.free
  have v:=g.endStrips
  have f:=g.endScratch
  have d:=g.aliasing
  have m : 49≤depot u.n R:=by unfold depot;omega
  apply rehydrate m q (fun _ mk=>old.old r mk)
  · intro i hi
    have e:=a.hit i (by rw [oldBuds,List.length_map];exact hi)
    simp only [oldBuds,List.getElem_map,fromCell,toCell,Bool.false_eq_true,ite_false] at e
    exact e
  intro j b c
  apply a.keep _ (by omega)
  intro i hi
  change j≠p₀.B+7*i+1
  omega
#print axioms reread
#print axioms rehydrate
#print axioms rawLabels
#print axioms inherited

end PortSeat
