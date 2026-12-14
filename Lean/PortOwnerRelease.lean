import PortOwnerDisclose
import PortOwnerSplice
import BoardPositionRelay
/-! The logical calendar's possibly unbounded fresh offset is never used as a raw address. For the actual post-release shaded desk the old exterior representatives are untouched and the new raw names are decoded by a row of the disclosure table. -/
namespace PortOwnerView
open Lean.Grind ParityCode ParityPrice ParityMachine
open ForestLine.Executable (Book Desk Frontline Shelf)
open PortChart.Exit (Books Network)
open PortBill (physical)
open TensorBlocks (Table)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {R N k i j l : Nat}
  {a d a₁ d₁ : Desk F P} {ms ds ms₁ ds₁ : Nat→Option Nat} {x y : Ctrl F P}
  {w v : Books P}


open PortChart.Exit (Ports Plain Station graph Topology)
open PortChart.Exit.Reopen (Shell bud tip headKey block marker cabin cabin_iff Top)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open PortChart.Exit.Station (forgetKey)
open ParityConnectGate (Below Laminar)
variable {V C p : Nat} {g g₁ : Shelf F} {s : Frontline F P}
variable [Field F] [DecidableEq F]

open BoardCalendar (Log Calibration)
open BoardWalk (Tiles Legs)
open ForestLine.Executable (Roster)
open PortChart.Exit (Turnstile)
open PortChart.Exit.Station (dictionary remarks occupied)
variable [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {δ : Lex P} {z : Log F P} {q : Tiles} {xs : Legs}
  {r b : Nat} {pool : Nat→Roster}

def unpack (i j : Nat) := if j=0 then i/2 else (j-1)/2

theorem decoded (i : Nat) (m : Option Nat) : unpack i (code m)=(m.getD i)/2 := by
  cases m with
  | none => exact ite_eq_left rfl
  | some j =>
    change unpack i (1+j)=j/2
    rw [unpack,ite_eq_right (by omega)]
    omega

variable (h : Station sc u s w) (mk : k∈w.cs)
  (pay : w.falling s.desk s.mark k=true)
  (same : (z.tick δ).desk=s.desk)
  (cal : Calibration z h.board k r b mk sc δ)

local notation "Z" => (z.openArm h.board k mk δ q pool r p xs)
local notation "Y" => (Desk.dim (Log.desk (Z)) (dictionary s w k q pool))
local notation "D" => (RebuildMove.bud h.board.w k)
local notation "B" => (s.desk.s.g.block D)
local notation "T" => (remarks z D s.mark q pool (occupied w k q.key))
local notation "A" => (Frontline.mk (Y) (T) (dictionary s w k q pool))
local notation "W" => (forgetKey w k)
local notation "ρ" => (splice s.desk d.s.g.block (picked (Y) (T)) (B))

theorem Paired.after (u0 : Paired w) (k : Nat) : Paired (forgetKey w k) :=
  fun _ m=>u0 _ (List.mem_of_mem_erase m)

include h mk same cal
theorem released : Change s.desk (Y) (B) := by
  have stay (i : Nat) : i∈(Y).shelf.axes ↔ i∈s.desk.shelf.axes ∧ ¬RebuildGeometry.slot h.board.w k i :=
    h.hereAfter (q:=q) (p:=p) (xs:=xs) (pool:=pool) mk cal
  have addr (i : Nat) : (Y).s.g.block i=if s.desk.s.g.block i=(B)
      then z.offset+q.key i else s.desk.s.g.block i :=
    h.addressAfter (q:=q) (p:=p) (xs:=xs) (pool:=pool) (r:=r) mk same i
  refine ⟨fun {i} m=>((stay i).mp m).1,
    fun i m no=>(stay i).mpr ⟨m,h.oldOutside mk no⟩,?_,?_⟩
  · intro i _ no
    rw [addr i,ite_eq_right no]
  intro i _ inside j mj
  rw [addr i,ite_eq_left inside]
  have lt:=PortChart.Exit.Station.below same mj
  omega

theorem rebind (e : View s.desk d s.mark ds) (even : u.m%2=0)
    (paired : Paired w) (app : Turnstile sc u (A) (W)) :
    View (Y) (encode (Y) (ρ)) (T) (names (Y) (ρ) (T)) :=
  (released (q:=q) (pool:=pool) (xs:=xs) (p:=p) h mk same cal).view e
    app.escrow.toNetwork app.ports app.plain app.table even (paired.after k)

include pay
theorem rowRead (e : View s.desk d s.mark ds)
    (app : Turnstile sc u (A) (W)) (top : Topology w)
    (f : Floor x N R V w) (mi : i∈(Y).shelf.axes) (ib : i<N) :
    let hit:=w.sets k i
    let z₀:=x.index (layer V N (w.link k).1+i)
    (ρ) i=(if hit then unpack i z₀ else d.s.g.block i) ∧
    code ((T) ((Y).s.g.block i))=(if hit then z₀ else code (ds (d.s.g.block i))) := by
  have c:=released (q:=q) (pool:=pool) (xs:=xs) (p:=p) h mk same cal
  have inner : w.sets k i=true ↔ s.desk.s.g.block i=(B) :=
    h.slotAfter (q:=q) (pool:=pool) (xs:=xs) (p:=p) mk pay cal mi
  dsimp only
  unfold splice
  by_cases on : w.sets k i=true
  · have geo : Shell u s.desk.shelf w:=
      ⟨h.armed.ready.table,h.escrow.layout,top,h.escrow.own,h.escrow.real⟩
    have t:=fallingTop geo h.escrow.toNetwork mk pay
    have now : Shell u (Y).shelf (W) :=
      h.shellAfter (q:=q) (pool:=pool) (xs:=xs) (p:=p) mk same cal top
    have read:=f.read geo now h.escrow.unique t on ib app.escrow.toNetwork app.ports mi
    rw [ite_eq_left (inner.mp on),ite_eq_left on,ite_eq_left on,read,decoded]
    exact ⟨rfl,rfl⟩
  have skip : s.desk.s.g.block i≠(B) := fun p=>on (inner.mpr p)
  have old:=c.subset mi
  have low:=PortChart.Exit.Station.below same old
  have other : s.desk.s.g.block i≠z.desk.s.g.block (D) := by
    intro eq
    apply skip
    have shifted:=congrArg (fun a : Desk F P=>a.s.g.block (D)) same
    exact eq.trans shifted
  rw [ite_eq_right skip,ite_eq_right on,ite_eq_right on,c.stable _ mi skip,e.tags _ old]
  simp only [remarks,ite_eq_left low,ite_eq_right other,and_self]

#print axioms released
#print axioms rebind
#print axioms rowRead

end PortOwnerView

