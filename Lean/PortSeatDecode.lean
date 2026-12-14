import PortSeatReserve
/-! Decode the actual card and selector address words, then derive the temporary layout by the paired rewind. -/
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
open PortGauge.Reroll (seek seekRun Same)
def decode (t : Table) := ((((seek t ;;ₚ takeWord 0 23) ;;ₚ takeWord 1 24) ;;ₚ
  takeWord 1 22) ;;ₚ takeWord 2 26) ;;ₚ takeWord 13 25

structure Entry (x : Ctrl F P) (N : Nat) (p : Region) : Prop where
  dim : x.index 1=N
  card : x.index 22=p.B
  fresh : x.index 23=p.J
  endCard : x.index 24=p.E
  selector : x.index 25=p.A
  map : x.index 26=p.T

theorem decodeRun (sc : Scalars P) (u : Input F P) (t : Table)
    (d : x.index 1=physical u.n) (z : PortGauge.Trim.Words x (control t u.n) p₀)
    (log : x.index (control t u.n+17)=p₀.A) :
    ∃y,Runs sc u (decode t) x y (physical u.n*47+25) ∧ Untouched x y 11 35 ∧
      Entry y (physical u.n) p₀ := by
  have l:=controlFloor t u.n
  obtain ⟨v,r,i,cur,_⟩:=seekRun sc t u d
  obtain ⟨x₁,p₁,f₁,k₁,j,c₁⟩:=takeWordRun sc u 23 0 (by decide) cur l
  obtain ⟨x₂,p₂,f₂,k₂,e,c₂⟩:=takeWordRun sc u 24 1 (by decide) k₁ (by omega)
  obtain ⟨x₃,p₃,f₃,k₃,b,c₃⟩:=takeWordRun sc u 22 1 (by decide) k₂ (by omega)
  obtain ⟨x₄,p₄,f₄,k₄,m,c₄⟩:=takeWordRun sc u 26 2 (by decide) k₃ (by omega)
  obtain ⟨y,p₅,f₅,_,a,c₅⟩:=takeWordRun sc u 25 13 (by decide) k₄ (by omega)
  have s₁:=Same.link i f₁
  have s₂:=s₁.link f₂
  have s₃:=s₂.link f₃
  have s₄:=s₃.link f₄
  have s₅:=s₄.link f₅
  refine ⟨y,(((((r.seq p₁).seq p₂).seq p₃).seq p₄).seq p₅).mono
    (by unfold PortGauge.Reroll.seekFee;omega),s₅,(s₅.same _ (by decide)).trans d,?_,?_,?_,?_,?_⟩
  · rw [c₅ _ (by decide) (by decide),c₄ _ (by decide) (by decide),b,s₂.same _ (by omega)]
    exact z.old
  · rw [c₅ _ (by decide) (by decide),c₄ _ (by decide) (by decide),c₃ _ (by decide) (by decide),
      c₂ _ (by decide) (by decide),j,i.same _ (by omega)]
    exact z.start
  · rw [c₅ _ (by decide) (by decide),c₄ _ (by decide) (by decide),c₃ _ (by decide) (by decide),
      e,s₁.same _ (by omega)]
    exact z.stop
  · rw [a,s₄.same _ (by omega)]
    exact log
  rw [c₅ _ (by decide) (by decide),m,s₃.same _ (by omega)]
  exact z.rows

def opened := (block [.mov 12 26,.mov 28 27,.mov 29 27] ;;ₚ hop 12 1 1) ;;ₚ
  (hop 28 1 1 ;;ₚ hop 29 1 2)

def begin (t : Table) := (decode t ;;ₚ reverseSquare) ;;ₚ opened

def scratch (T N : Nat) := T-N*N
def strips (T N : Nat) := T-2*(N*N)

theorem openRun (sc : Scalars P) (u : Input F P) (h : Entry x N p₀)
    (m : Squares x y p₀.T N N) :
    ∃v,Runs sc u opened y v (N*13+9) ∧ Untouched y v 11 29 ∧
      Pegs v N p₀.B p₀.J p₀.E p₀.A p₀.T (scratch p₀.T N)
        (scratch p₀.T N+N) (scratch p₀.T N+2*N) (strips p₀.T N) ∧ v.index 12=p₀.T+N := by
  let a:=after sc y [.mov 12 26,.mov 28 27,.mov 29 27]
  let b:=jumped a 12 1 N
  let c:=jumped b 28 1 N
  let v:=jumped c 29 2 N
  have same (j : Nat) (l : j=1 ∨ 22≤j ∧ j≤26) : y.index j=x.index j:=
    m.keep _ (by omega) (by omega) (by omega) (by omega)
  have dim:= (same 1 (by decide)).trans h.dim
  have key:= (same 26 (by decide)).trans h.map
  have r : Runs sc u (block [.mov 12 26,.mov 28 27,.mov 29 27]) y a 3:=straight sc u _ _
  have e:=hopRun sc u a 12 1 1 (by decide) (by decide) (by decide)
  have f:=hopRun sc u b 28 1 1 (by decide) (by decide) (by decide)
  have g:=hopRun sc u c 29 1 2 (by decide) (by decide) (by decide)
  rw [show a.index 1=N from dim] at e
  rw [show b.index 1=N from dim] at f
  rw [show c.index 1=N from dim] at g
  refine ⟨v,((r.seq e).seq (f.seq g)).mono (by omega),⟨?_,rfl,rfl,rfl⟩,
    ⟨dim,(same _ (by decide)).trans h.card,(same _ (by decide)).trans h.fresh,
      (same _ (by decide)).trans h.endCard,(same _ (by decide)).trans h.selector,key,
      m.old,?_,?_,m.post⟩,?_⟩
  · intro j l
    simp only [v,c,b,jumped,a,after,act]
    repeat rw [set_ne _ _ (by omega)]
  · change y.index 27+N*1=_
    rw [m.old,Nat.mul_one];rfl
  · change y.index 27+N*2=_
    rw [m.old,Nat.mul_comm N 2];rfl
  change y.index 26+N*1=_
  rw [key,Nat.mul_one]

#print axioms decodeRun
#print axioms openRun

end PortSeat
