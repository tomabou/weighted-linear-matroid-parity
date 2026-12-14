import PortEpochStripeEnter

namespace PortStrips.Restart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key read
open PortBill (physical)
open TensorBlocks (Table)
open StencilPort (header)
open ForestLine.Executable (Desk Shelf)
open PortLaunch.Records (ptr)
open PortRole (bank)
open PeelArray (Block)
open PortGauge.Form (Raw)
open PortChart.Replay (many manyRun hop Untouched)
open PortController (span)
open PortEpoch.Physical.Reader (shift)
set_option maxHeartbeats 2400000
set_option maxRecDepth 7200
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y z v : Ctrl F P} {t : Table}
  {i j k r N n A B T R g q p X Y V d : Nat} {xs ys zs : List Nat} {a : Desk F P}

def selected (u : Input F P) (fake : Bool) (i : Nat) := decide (span u ≤ i)==fake
def gate (k : Nat) (fake : Bool) := if fake then fork (.le 31 40) (lodgeOne k) skip
  else fork (.le 31 40) skip (lodgeOne k)
def piece (k : Nat) (fake : Bool) :=
  block [.dec 23,.get 40 23] ;;ₚ gate k fake
def loopDown (k : Nat) (fake : Bool) := loop (.le 23 22) (piece k fake)
def band (k : Nat) (fake : Bool) (left right : Nat) := start k ;;ₚ
  block [.mov 22 left,.mov 23 right] ;;ₚ loopDown k fake
def four := band 0 false 14 15 ;;ₚ band 1 true 14 15 ;;ₚ band 2 false 15 16 ;;ₚ band 3 true 15 16
def openAt (t : Table) :=
  PortRole.recover t ;;ₚ PortGauge.Trim.Pack.anchors t ;;ₚ PortGauge.Trim.Pack.measure t ;;ₚ
  block [.mov 37 36,.mov 38 36] ;;ₚ hop 37 1 280 ;;ₚ hop 38 1 32
def rebuild (t : Table) := openAt t ;;ₚ four

variable {fake : Bool}

theorem gateRun (sc : Scalars P) (b : Setup t u R x) (bound : k<4)
    (s : Full t u R k ys x) (space : ys.length<physical u.n)
    (word : x.index 40=i) (small : i<physical u.n) :
    ∃ y,Runs sc u (gate k fake) x y (9*physical u.n+25) ∧
      Trail t u R k x y ∧ Full t u R k (([i].filter (selected u fake))++ys) y ∧
      y.index 22=x.index 22 ∧ y.index 23=x.index 23 := by
  have eq : test x (.le 31 40) ↔ span u ≤ i:=by rw [test,b.real,word]
  have same : Trail t u R k x x:=(Quiet.id x).trail b.pos b.floor
  have push:=lodgeOneRun sc b bound s space word small
  cases fake with
  | false =>
    by_cases a : span u≤i
    · refine ⟨_,(Runs.yes (eq.mpr a) (Runs.skip sc u x) _).mono (by omega),same,?_,rfl,rfl⟩
      simpa [selected,a] using s
    obtain ⟨v,r,g,h,m,e⟩:=push
    refine ⟨_,(Runs.no (fun p=>a (eq.mp p)) r _).mono (by omega),g,?_,m,e⟩
    simpa [selected,a] using h
  | true =>
    by_cases a : span u≤i
    · obtain ⟨v,r,g,h,m,e⟩:=push
      refine ⟨_,(Runs.yes (eq.mpr a) r _).mono (by omega),g,?_,m,e⟩
      simpa [selected,a] using h
    refine ⟨_,(Runs.no (fun p=>a (eq.mp p)) (Runs.skip sc u x) _).mono (by omega),same,?_,rfl,rfl⟩
    simpa [selected,a] using s

theorem pieceRun (sc : Scalars P) (b : Setup t u R x) (bound : k<4)
    (s : Full t u R k ys x) (space : ys.length<physical u.n)
    (lo : 128≤X) (endAt : x.index 23=X+1) (word : x.index X=i) (small : i<physical u.n) :
    ∃ y,Runs sc u (piece k fake) x y (9*physical u.n+27) ∧
      Trail t u R k x y ∧ Full t u R k (([i].filter (selected u fake))++ys) y ∧
      y.index 22=x.index 22 ∧ y.index 23=X := by
  let x₀:=setI x 23 (x.index 23-1)
  let x₁:=setI x₀ 40 (x₀.index (x₀.index 23))
  have run:Runs sc u (block [.dec 23,.get 40 23]) x x₁ 2:=straight sc u x _
  have quiet:Quiet x x₁:= by
    refine ⟨?_,rfl,rfl,rfl⟩
    intro j a; unfold safe at a; unfold x₁ x₀
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega)]
  have quo:Trail t u R k x x₁:=quiet.trail b.pos b.floor
  have read:x₁.index 40=i:=by
    unfold x₁ x₀
    rw [set_eq,set_eq,endAt,Nat.add_sub_cancel,set_ne _ _ (by omega),word]
  obtain ⟨y,r,g,h,m,e⟩:=gateRun (fake:=fake) sc (b.next quo) bound
    (quiet.full b.pos b.floor bound s) space read small
  refine ⟨y,(run.seq r).mono (by omega),quo.link g,h,m.trans ?_,e.trans ?_⟩
  · unfold x₁ x₀;rw [set_ne _ _ (by decide),set_ne _ _ (by decide)]
  unfold x₁ x₀;rw [set_ne _ _ (by decide),set_eq,endAt,Nat.add_sub_cancel]

#print axioms pieceRun
end PortStrips.Restart

