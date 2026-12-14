import PortSeatStripe
import PortAtlasMov
/-! Physically select each card mode. Old route stripes are copied through a single fixed temporary window; fresh selectors are loaded and translated by the active site map. -/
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

structure Pegs (x : Ctrl F P) (N B J E A T U I V O : Nat) : Prop where
  dim : x.index 1=N
  card : x.index 22=B
  fresh : x.index 23=J
  endCard : x.index 24=E
  selector : x.index 25=A
  map : x.index 26=T
  raw : x.index 27=U
  lookup : x.index 28=I
  visible : x.index 29=V
  post : x.index 30=O

theorem Pegs.next (p : Pegs x N B J E A T U I V O)
    (s : ∀j,j=1 ∨ 22≤j ∧ j≤30→y.index j=x.index j) :
    Pegs y N B J E A T U I V O := by
  constructor <;> rw [s _ (by decide)]
  all_goals first | exact p.dim | exact p.card | exact p.fresh | exact p.endCard | exact p.selector | exact p.map | exact p.raw | exact p.lookup | exact p.visible | exact p.post

structure Bounds (N O U I V T B E A : Nat) : Prop where
  low : 49≤O
  first : O+N≤U
  second : U+N≤I
  third : I+N≤V
  fourth : V+N≤T
  cards : T+2*N≤B
  rest : B+7≤E
  high : E≤A

def Source (x : Ctrl F P) (N O I U T B J A : Nat) (w : Books P)
    (routes : Nat→List Nat) (k : Nat) : Option Nat → Prop
  | none => B<J ∧ 49≤x.index (B+1) ∧ x.index (B+1)+N≤O ∧
    ∀i<N,w.sets k i=true→∃j<N,x.index (I+i)=U+j ∧ x.index (x.index (B+1)+j)=(decide (i∈routes k)).toNat
  | some r => J≤B ∧ ∃j<N,x.index A=j+1 ∧ x.index (T+j)=r

def oldStart := block [.mov 12 22,.inc 12,.get 12 12,.mov 13 27,.mov 15 1,.lit 16 0,.lit 34 0]
def newStart := block [.get 18 25,.dec 18,.mov 19 26,.lit 34 1]
def feed := fork (.le 23 22)
  ((newStart ;;ₚ hop 19 18 1) ;;ₚ block [.get 35 19])
  (oldStart ;;ₚ PortAtlas.copy)

structure Loaded (x y : Ctrl F P) (U N : Nat) : Prop where
  keep : ∀j,j<10 ∨ 21<j ∧ j<31 ∨ 43<j → j<U ∨ U+N≤j → y.index j=x.index j
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem feedRun (sc : Scalars P) (u : Input F P) (p : Pegs x N B J E A T U I V O)
    (b : Bounds N O U I V T B E A)
    (h : Source x N O I U T B J A w routes k pick) :
    ∃y,Runs sc u feed x y (N*7+11) ∧ Loaded x y U N ∧ mode y pick ∧
      (pick=none → ∀i<N,w.sets k i=true → O+N≤y.index (I+i) ∧ y.index (I+i)<V ∧
        y.index (y.index (I+i))=(decide (i∈routes k)).toNat) := by
  obtain ⟨lo,g₁,g₂,g₃,g₄,g₅,g₆,g₇⟩:=b
  cases pick with
  | none =>
    obtain ⟨lt,safe,endOld,on⟩:=h
    let m:=after sc x [.mov 12 22,.inc 12,.get 12 12,.mov 13 27,.mov 15 1,.lit 16 0,.lit 34 0]
    have t : Runs sc u oldStart x m 7:=straight sc u x _
    have frame (j : Nat) (l : j<10 ∨ 21<j ∧ j<31 ∨ 43<j) : m.index j=x.index j := by
      simp only [m,after,act];repeat rw [set_ne _ _ (by omega)]
    have read : m.index 12=x.index (B+1) := by
      change (setI (setI x 12 (x.index 22)) 12 (x.index 22+1)).index (x.index 22+1)=_
      rw [p.card,set_ne _ _ (by omega),set_ne _ _ (by omega)]
    obtain ⟨y,q,e⟩:=PortAtlas.transfer sc u read (show m.index 13=U from p.raw)
      (show m.index 15=N from p.dim) rfl (by omega) (by omega) (.inl (by omega))
    have same : Loaded x y U N:=⟨fun j l f=>(e.keep _ (by omega) f).trans (frame _ l),e.field,e.val,e.res⟩
    have c : ¬test x (.le 23 22):=by rw [test,p.fresh,p.card];omega
    refine ⟨y,(Runs.no c (t.seq q) _).mono (by omega),same,?_,?_⟩
    · exact (e.keep 34 (by decide) (.inl (by omega))).trans (show m.index 34=0 from rfl)
    intro _ i l s
    obtain ⟨j,a,v,d⟩:=on i l s
    rw [same.keep _ (by omega) (by omega),v,e.wrote _ a,frame _ (by omega),d]
    exact ⟨by omega,by omega,rfl⟩
  | some r =>
    obtain ⟨le,j,lt,src,v⟩:=h
    let m:=after sc x [.get 18 25,.dec 18,.mov 19 26,.lit 34 1]
    have t : Runs sc u newStart x m 4:=straight sc u x _
    have sel : m.index 18=j:=by
      change x.index (x.index 25)-1=j
      rw [p.selector,src];omega
    have l:=hopRun sc u m 19 18 1 (by decide) (by decide) (by decide)
    rw [sel] at l
    let z:=jumped m 19 1 j
    have key : z.index 19=T+j := by
      change x.index 26+j*1=T+j;rw [p.map,Nat.mul_one]
    have same (i : Nat) (q : i<10 ∨ 21<i ∧ i<31 ∨ 43<i) : z.index i=x.index i:=by
      simp only [z,m,jumped,after,act];repeat rw [set_ne _ _ (by omega)]
    let y:=setI z 35 (z.index (z.index 19))
    have o : Runs sc u (block [.get 35 19]) z y 1:=straight sc u z _
    have c : test x (.le 23 22):=by rw [test,p.fresh,p.card];omega
    refine ⟨y,(Runs.yes c ((t.seq l).seq o) _).mono (by omega),
      ⟨fun i q _=>(set_ne _ _ (by omega)).trans (same _ q),rfl,rfl,rfl⟩,⟨rfl,?_⟩,fun e=>by contradiction⟩
    change z.index (z.index 19)=r
    rw [key,same _ (by omega),v]
#print axioms Pegs.next
#print axioms feedRun

end PortSeat
