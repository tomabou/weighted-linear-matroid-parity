import PortStripsAudit
namespace PortStrips
open PortWorld
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key Word
open PortBill (physical)
open PortRecordBank (Trees)
open PortScanArena (Arena Protected mark)
open TensorBlocks (Table)
open StencilPort (header)
set_option maxHeartbeats 2600000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd} {prior : Request t price D x}
open PortRoster (Roster)
open ForestLine.Executable (Desk Frontline)
open PortClip (Circuit noted pending)
open BoardCalendar (Log)
open PortChart.Exit (Books)
open PortChart.Exit.Sweeper (Clear)
open PortPulse (Archive)
open PortPivot (Bid)
open FiveStore (Store)
open PortLedger (Record)
open PortRole (Words)
open PortRefresh (Plan Prices)
open PortScanTariff (packet)
open PortLaunch.Records (ptr)
open ParityGuard (Closed)
variable {u : Input F P} {R : Nat} {r : Roster} {a : Desk F P} {d : Bid}
  {z₀ : Record} {q : Log F P} {sc : Scalars P}
  {L : Type} {A : L→Nat→F} {rs : List L} {E xs : List Nat} {f : Frontline F P}
  {v : PortPrefix.Book F P} {s : Store F} {S : Labels} {w : Books P} {archive : Archive}


open PortRefresh (Filled)
open PortDeadlineMerge (key)
open PortRole (bank)
open PortZero (post)
variable {i j : Nat}

open PortOrder (contact Branch)
open PortClockShift (pair Stable)
open PortChart.Replay (jumped hop hopRun)
open PortClip (capture)

open BoardCalendar (Sample)
open PortLedger (UniqueIn)
open ParityPrice (Lex)
open PortRefresh (task period)
variable {δ : Lex P}


structure Tagged (t : Table) (u : Input F P) (R : Nat) (d : Bid) (S : Labels)
    (v : PortPrefix.Book F P) (s : Store F) (x : Ctrl F P) (r : Roster) (q : Log F P)
    (xs : List Nat) (archive : Archive) (sc : Scalars P) (A : L→Nat→F) (rs : List L)
    (E : List Nat) (f : Frontline F P) (w : Books P) (z₀ : Record) (i j : Nat) : Prop
    extends State t u R d S v s x r q xs archive sc A rs E f w z₀ where
  raw : pair x=(i,j)
  one : x.index 37=1
  branch : Branch f.desk i j (x.index 36)
  high : x.index 97=R+24*physical u.n

theorem Tagged.pp (h : Tagged t u R d S v s x r q xs archive sc A rs E f w z₀ i j) (m : test x (.le 36 37)) :
    f.desk.meet=some (i,j) := by
  change x.index 36≤x.index 37 at m
  rw [h.one] at m
  exact (h.branch.resolve_right (fun e=>by have := e.1;omega)).2

theorem Tagged.pi (h : Tagged t u R d S v s x r q xs archive sc A rs E f w z₀ i j) (m : ¬test x (.le 36 37)) :
    f.desk.meet=none ∧ f.desk.discover=some (i,j) := by
  change ¬x.index 36≤x.index 37 at m
  rw [h.one] at m
  exact (h.branch.resolve_left (fun e=>by have := e.1;omega)).2

theorem State.screen (h : State t u R d S v s x r q xs archive sc A rs E f w z₀) (wide : 128≤header t) :
    ∃ y,Runs sc u (PortStrips.screen t) x y (320*physical u.n*packet t u.n) ∧
      State t u R d S v s y r q xs archive sc A rs E f w z₀ ∧ Scanned t u R y r f.desk := by
  obtain ⟨y,m,a,b,g⟩ := screenRun h.circuit h.shape wide
  exact ⟨y,m,⟨a,b.toSurface,PortShadow.SignedAt.transport h.signed h.shape.panel.bound g⟩,b⟩

theorem State.color (h : State t u R d S v s x r q xs archive sc A rs E f w z₀) (wide : 128≤header t)
    (m : Scanned t u R x r f.desk) (choice : post f.desk=some (i,j)) :
    ∃ y,Runs sc u (PortStrips.color t) x y (410*physical u.n+53) ∧
      Tagged t u R d S v s y r q xs archive sc A rs E f w z₀ i j := by
  obtain ⟨y,k,c,p,b,e,o,l,val⟩ := m.colorRun h.circuit wide choice
  exact ⟨y,k,⟨⟨c,p,PortShadow.SignedAt.copy h.signed val⟩,o,e,b,l⟩⟩

def fee (t : Table) (n reads : Nat) := 1024*(physical n+reads)*packet t n

theorem quick (t : Table) {n} (pos : 0<n) (reads : Nat) :
    320*physical n*packet t n + (2 + (410*physical n+53)) ≤ fee t n reads := by
  have lo := Nat.mul_le_mul_left (physical n) (show 68≤packet t n by unfold packet;omega)
  have many : 64≤physical n := by unfold physical;omega
  unfold fee
  rw [Nat.mul_assoc 1024,Nat.add_mul,Nat.mul_assoc 320];omega

theorem long (t : Table) {n} (pos : 0<n) (reads : Nat) :
    320*physical n*packet t n +
      ((costOf t n reads+PortShadow.fee n+320*physical n*packet t n+1)+(410*physical n+53))
      ≤ fee t n reads := by
  have lo := Nat.mul_le_mul_left (physical n) (show 68≤packet t n by unfold packet;omega)
  have many : 64≤physical n := by unfold physical;omega
  have fixed := Nat.mul_le_mul_right (packet t n) many
  unfold fee costOf PortShadow.fee
  rw [Nat.mul_assoc 1024,Nat.add_mul (physical n),Nat.add_mul (338*physical n),Nat.mul_assoc 320,
    Nat.mul_assoc 338,Nat.mul_assoc 6,Nat.add_mul,Nat.one_mul]
  omega

#print axioms State.screen
#print axioms State.color
#print axioms long
end PortStrips
