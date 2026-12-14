import PortOwnerView

namespace PortOwnerView
open Lean.Grind ParityCode ParityPrice ParityMachine
open ForestLine.Executable (Book Desk Frontline Shelf)
open PortChart.Exit (Books Network)
open PortBill (physical)
open TensorBlocks (Table)
open PortRoster (Roster)
open PortRefresh (Prices Plan)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {R N k i j l r : Nat}
  {a d a₁ d₁ : Desk F P} {ms ds ms₁ ds₁ : Nat→Option Nat} {x y : Ctrl F P}
  {w v : Books P} {rr : Roster}

/-- Only the physical owner addresses and pointer-valued fields survive.
All off-axis role values are taken from the logical state, at no machine cost. -/
def reshape (a d:Desk F P) : Desk F P :=
  {a with s:={a.s with g:={a.s.g with block:=d.s.g.block},prev:=d.s.prev,gate:=d.s.gate}}

theorem reshape.directory (h:PortArm.Directory R N x d.s) (a:Desk F P) :
    PortArm.Directory R N x (reshape a d).s :=
  ⟨h.slots,h.links.prev,h.links.gate,h.links.name⟩

theorem reshape.words (h:PortRole.Words N R x d) (ax:d.shelf.axes=a.shelf.axes)
    (role:∀i∈a.shelf.axes,d.s.g.role i=a.s.g.role i) :
    PortRole.Words N R x (reshape a d) := by
  intro i mi
  have atI:=h i (ax.symm ▸ mi)
  rw [role _ mi] at atI
  exact atI

theorem reshape.plan (h:Plan t u R x rr d)
    (rows:d.shelf.rows=a.shelf.rows) (cols:d.shelf.cols=a.shelf.cols)
    (role:∀i∈a.shelf.axes,d.s.g.role i=a.s.g.role i)
    (fee:∀i∈a.shelf.axes,d.s.g.h i=a.s.g.h i) :
    Plan t u R x rr (reshape a d) := by
  have ax : d.shelf.axes=a.shelf.axes:=by rw [Shelf.axes,Shelf.axes,rows,cols]
  refine ⟨h.arena,h.space,h.size,directory (d:=d) h.dir a,h.encoded,?_,?_,?_,words h.words ax role,?_⟩
  · change PortRoster.Shows _ _ false a.shelf.rows a.shelf.cols
    rw [←rows,←cols];exact h.sides
  · exact ax ▸ h.clear
  · change ∀i∈a.shelf.axes,i<physical u.n
    rw [←ax];exact h.bound
  intro i mi
  exact (h.prices _ (ax.symm ▸ mi)).trans (fee _ mi)

theorem View.entry (e:View a d ms ds) (mi:i∈a.shelf.axes) :
    d.s.entry i=a.s.entry i:=e.gate _ mi

theorem View.refresh (e:View a d ms ds) : View a (reshape a d) ms ds :=
  ⟨rfl,rfl,rfl,rfl,rfl,e.active,e.owns,e.together,e.prev,e.gate,e.tags,e.anchors⟩

variable [Field F] [DecidableEq F]

theorem View.scrub (e:View a d ms ds) (i r:Nat) :
    View (a.scrub i r) (reshape (a.scrub i r) (d.scrub i r)) ms ds :=
  ⟨rfl,rfl,rfl,rfl,rfl,e.active,e.owns,e.together,e.prev,e.gate,e.tags,e.anchors⟩

theorem View.swing (e:View a d ms ds) (mi:i∈a.shelf.axes) (r:Nat) :
    View (a.swing i r) (reshape (a.swing i r) (d.swing i r)) ms ds := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,e.active,e.owns,e.together,?_,?_,e.tags,e.anchors⟩
  · intro j mj
    change (d.s.prev (d.s.g.block j)).map (d.s.redirect i)=
      (a.s.prev (a.s.g.block j)).map (a.s.redirect i)
    rw [e.prev j mj]
    have dir:d.s.redirect i=a.s.redirect i:=by
      funext k
      rw [Book.redirect,Book.redirect,e.entry mi]
    rw [dir]
  intro j mj
  change (if d.s.g.block j=d.s.g.block i then i else d.s.gate (d.s.g.block j))=
     (if a.s.g.block j=a.s.g.block i then i else a.s.gate (a.s.g.block j))
  simp only [e.same (i:=j) mj mi,e.gate _ mj]

theorem View.spin (e:View a d ms ds) (mi:i∈a.shelf.axes) (r:Nat) :
    ∀ j∈(a.swing i r).shelf.axes,(d.swing i r).s.g.role j=(a.swing i r).s.g.role j := by
  intro j mj
  change (d.s.reorient i).g.role j=(a.s.reorient i).g.role j
  simp only [Book.reorient,e.same (i:=j) mj mi,e.candidate,e.roles]

#print axioms reshape.plan
#print axioms View.scrub
#print axioms View.swing
#print axioms View.spin
end PortOwnerView
