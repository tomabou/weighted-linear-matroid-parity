import PortOwnerShape
import PortOwnerFloor
/-! At the initial empty-cut epoch and every compact reentry, the prior physical owner bank is already a valid representative encoding. No unary relabel pass is needed. -/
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


open PortChart.Exit (Station graph Ports Plain)
open PortChart.Exit.Reopen (Shell bud stage block marker headKey)
open PortChart.Exit.Compact (Indexed axis cut ledger chart)
open PortController (grand span)
open PortPivot (normalized)
open ParityBud (ends)

variable {g : Shelf F} {s : Frontline F P} {routes : Nat→List Nat} {c : Lex P}

def Consecutive (u : Input F P) (w : Books P) :=
  ∀k∈w.cs,w.link k=(2*(grand u+k),2*(grand u+k)+1)

theorem Consecutive.paired (z : Consecutive u w) : Paired w :=
  fun k m=>⟨_,Or.inl (z k m)⟩

theorem dense (ix : Indexed (span u) g w) (even : u.m%2=0) :
    Consecutive u (ledger (axis (span u) w) (cut w) w) := by
  intro k m
  rw [ix.dense.2,List.mem_range] at m
  rw [ix.card m]
  have eq : span u=2*grand u := by
    unfold span grand ParityPriceDigits.count Input.n
    omega
  rw [eq,Nat.left_distrib]

variable [Field F] [DecidableEq F]
theorem identity (net : Network u a ms w) (pt : Ports a ms w)
    (free : Plain u a ms) (gr : a.shelf.Grounded (normalized u) u.rows (ends (graph u)))
    (even : u.m%2=0) (q : Paired w) (addr : ∀i∈a.shelf.axes,picked a ms i=a.s.g.block i) :
    View a a ms ms := by
  have h:=choice net pt free gr even q
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_,?_,fun _ _ _ _ eq=>eq,fun _ _=>rfl,fun _ _=>rfl,
    fun _ _=>rfl,fun k i m=>⟨(net.marks k i m).1,(net.marks k i m).2.1⟩⟩
  · intro i mi
    rw [←addr i mi]
    exact h.active _ mi
  intro i mi
  rw [←addr i mi]
  exact (h.owns _ mi).trans (addr _ mi).symm

theorem start (net : Network u a ms w) (pt : Ports a ms w)
    (free : Plain u a ms) (gr : a.shelf.Grounded (normalized u) u.rows (ends (graph u)))
    (even : u.m%2=0) (blank : w.cs=[]) (mark : ms=fun _=>none)
    (init : ∀i∈a.shelf.axes,a.s.g.block i=i/2) : View a a ms ms := by
  refine identity net pt free gr even (by intro k m;rw [blank] at m;contradiction) ?_
  intro i mi
  rw [picked,mark,init _ mi]
  rfl

theorem settled [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}
    (st : Station sc u (stage u g w c routes) w)
    (geometry : Shell u g w) (even : u.m%2=0) (z : Consecutive u w) :
    View (stage u g w c routes).desk (stage u g w c routes).desk (marker u w) (marker u w) := by
  refine identity st.escrow.toNetwork st.ports st.plain geometry.grounded even z.paired ?_
  intro i mi
  change ((marker u w (block u w i)).getD i)/2=block u w i
  cases e : headKey w i with
  | none =>
    rw [(geometry.uncovered even mi).mpr e,block,e]
    rfl
  | some k =>
    rw [geometry.assigned e,block,e]
    change (bud w k)/2=grand u+k
    have sides:=direction w k
    rw [z k (geometry.topAt e).1] at sides
    dsimp only at sides
    omega

#print axioms start
#print axioms dense
#print axioms settled

end PortOwnerView

