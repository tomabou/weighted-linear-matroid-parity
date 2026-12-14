import PortSeatFrame
/-! Select the fixed future phase bank by the same physical allocator used at the beginning of the phase. -/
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

def relocate (t : Table) := ((locate t ;;ₚ block [.mov 42 30]) ;;ₚ decode t) ;;ₚ block [.mov 30 42]

theorem relocateRun (sc : Scalars P) (sp : Space t u x) (ar : Arena t u R x)
    (dim : x.index 1=physical u.n) (inner : x.index 5=width u.n)
    (c : PortGauge.Trim.Words x (control t u.n) p₀) (log : x.index (control t u.n+17)=p₀.A) :
    ∃y,Runs sc u (relocate t) x y (vaultFee u.n+(physical u.n*47+27)) ∧
      Untouched x y 10 43 ∧ Cursor y (physical u.n) p₀.B p₀.E (depot u.n R) := by
  obtain ⟨v,g,f,d,_⟩:=locateRun sc sp ar dim inner
  let m:=setI v 42 (v.index 30)
  have a : Runs sc u (block [.mov 42 30]) v m 1:=straight sc u v _
  have frame (i : Nat) (h : i<10 ∨ 43<i) : m.index i=x.index i:=
    (set_ne _ _ (by omega)).trans (f.same _ (by omega))
  have floor:=controlFloor t u.n
  have z:=PortGauge.Trim.held c (y:=m) (fun _ q _=>frame _ (by omega))
  obtain ⟨p,k,l,b⟩:=decodeRun sc u t ((frame _ (by decide)).trans dim) z
    ((frame _ (by omega)).trans log)
  let y:=setI p 30 (p.index 42)
  have r : Runs sc u (block [.mov 30 42]) p y 1:=straight sc u p _
  refine ⟨y,(((g.seq a).seq k).seq r).mono (by omega),⟨?_,l.field.trans f.field,
    l.val.trans f.val,l.res.trans f.res⟩,b.dim,b.card,b.endCard,?_⟩
  · intro i e
    unfold y;rw [set_ne _ _ (by omega),l.same _ (by omega),frame _ e]
  change p.index 42=_
  rw [l.same _ (by decide)]
  exact d

structure Durable (x y : Ctrl F P) (n R : Nat) (p : Region) (w : Books P) (routes : Nat→List Nat) : Prop
    extends Shift x y (depot n R) p.T p.B p.E where
  pointer : LinkedStripes y (physical n) (depot n R) p.B w.cs.length
  faces : Faces n R y w routes p.B w.cs.reverse

def migrate (t : Table) := (generate t ;;ₚ relocate t) ;;ₚ publish
def migrateFee (n : Nat) := generateFee n+(vaultFee n+(physical n*47+27))+
  (physical n*(physical n*11+26)+1)

theorem Archive.lock (d : Archive t u R h p₀ a₀ b₀ routes x)
    (sp : Space t u x) (ar : Arena t u R x) (inner : x.index 5=width u.n)
    (sc : Scalars P) (wide : 128≤header t) (v : Vault sc u (rack h.board) (reserve h.board)) :
    ∃y,Runs sc u (generate t ;;ₚ relocate t) x y
      (generateFee u.n+(vaultFee u.n+(physical u.n*47+27))) ∧
      Generated x y u.n R p₀ (ledger a₀ b₀ (reserve h.board)) (paths a₀ b₀ (nextRoutes h routes)) ∧
      Cursor y (physical u.n) p₀.B p₀.E (depot u.n R) := by
  have pos := Nat.lt_of_lt_of_le sp.legal.1 sp.legal.2
  obtain ⟨z,r,b⟩:=d.generateRun sc wide pos v
  have near:=yards d.fence wide pos
  have lo:=near.low
  have f:=near.free
  have g:=near.aliasing
  have w₁:=near.endScratch
  have w₂:=near.endStrips
  have l:=near.gap
  unfold depot at l
  have p : R≤strips p₀.T (physical u.n):=by omega
  have q : R≤p₀.B:=by omega
  have keep:=b.low p q
  obtain ⟨s,a⟩:=b.space p q ar sp
  have low:=d.fence.low
  have bound:=controlFloor t u.n
  have m : 0<physical u.n:=by unfold physical;omega
  have old : z.index (control t u.n+17)=p₀.A:=by
    rw [b.keep _ (by omega) (by omega) (by omega),d.logStart]
  obtain ⟨y,t,j,c⟩:=relocateRun sc s a ((keep _ (by decide) (by omega)).trans d.dim)
    ((keep _ (by decide) (by omega)).trans inner) (b.controls p q low d.ctrl) old
  exact ⟨y,r.seq t,⟨b.pad j,fun _ i=>(j.same _ (by omega)).trans (b.pointer _ i),
    b.faces.move (fun _ i=>j.same _ (by omega))⟩,c⟩
#print axioms relocateRun
#print axioms Archive.lock

end PortSeat
