import WordBasisRule
import WordLinearFeed
import WordLowSeedOp

namespace WordRAM.Native.Birth
open Ordinary ParityCode PortController WordBootWeightSpec WordGram
open WordSize Low32.Seed
open PortChart (Job)
open Lean.Grind
open Low32.Salary.Gather (desc)
open Stitch (putAt before)
open WordRAM.Native.Dynamic (Exact Feed Same)
open WordWide (lit)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x : Ctrl F P} {L : Nat→Int}
  {J : Job F P} {b f r w m i j n K s k l : Nat}
  {H D : File b} {M : Nat→Int} {V : Store} {v : Coord→Int} {z y : Int} {e d : Expr}

def Source (H : File b) (e : Expr) (z : Int) (fee : Nat) :=
  ∀D, Same H D → Eval D.main D.env e z fee

theorem Source.get (h : Source H e z k) (cap : k≤100) : Exact H e z :=
  fun D q=>⟨k,h D q,cap⟩

theorem Source.add (h : Source H e z k) (g : Source H d y l) (fit : Fits b (z+y)) :
    Source H (.add e d) (z+y) (k+l+1) := fun D a => .add (h D a) (g D a) fit

theorem Source.mul (h : Source H e z k) (g : Source H d y l) (fit : Fits b (z*y)) :
    Source H (.mul e d) (z*y) (k+l+1) := fun D a => .mul (h D a) (g D a) fit

def high (e : Expr) := Expr.add (.reg .outer) e
def low (e : Expr) := Expr.add (.reg .terms) (.mul (.reg .scale) e)
def twice := Expr.mul (lit 2) (field 4)
def localPay := Expr.add (.add (field 2) (field 3)) (.mul (.reg .scale) twice)
def downPay := Expr.mul (.reg .scale) (field 4)
def feed : List (Expr × Expr) := [
  (high (field 0),localPay),(high (shared 0),twice),
  (low (field 0),field 2),(low (field 1),field 3),
  (low (shared 0),twice),(low (shared 1),downPay),(low (shared 2),downPay)]

theorem compile (panel : Metadata J H.main) (c : Low32.Const H.env)
    (nAt : atReg H.env .terms (grand J.u)) (sAt : atReg H.env .outer s)
    (iAt : atReg H.env .old (i+1 : Nat)) (ok : i<span J.u) (room : Small b (s+grand J.u)) :
    Feed H feed (terms J s i) := by
  have stable (D : File b) (p : Same H D) : Low32.Write.Stable H.main D.main := by
    refine ⟨?_,p.data⟩
    intro k _ _ i j;unfold get;rw [p.tape]
  have f (k : Nat) (hk : k≤33) {z : Int} (h : get H.main .gram 5 (i+1) k=z) :
      Source H (field k) z (14+2*k) :=
    fun D p=>field_read (p.const c) (stable D p) ((p.env .old (by decide) (by decide)).trans iAt) hk h
  have g (k : Nat) (hk : k≤33) {z : Int} (h : get H.main .gram 6 0 k=z) :
      Source H (shared k) z (16+2*k) :=
    fun D p=>shared_read (p.const c) (stable D p) hk h
  have a := f 0 (by decide) (panel.coord i ok)
  have b' := f 1 (by decide) (panel.buddy i ok)
  have sum := f 2 (by decide) (panel.direct i ok)
  have adj := f 3 (by decide) (panel.indirect i ok)
  have dlt := f 4 (by decide) (panel.swing i ok)
  have ln := g 0 (by decide) panel.line
  have upper := g 1 (by decide) panel.top
  have lower := g 2 (by decide) panel.mate
  have minus : Source H (.reg .scale) (-1) 1 := fun _ p=>var_read (p.const c).neg
  have bump : Source H (.reg .outer) s 1 :=
    fun _ p=>var_read ((p.env .outer (by decide) (by decide)).trans sAt)
  have num : Source H (.reg .terms) (grand J.u) 1 :=
    fun _ p=>var_read ((p.env .terms (by decide) (by decide)).trans nAt)
  have two : Source H (lit 2) 2 5 := fun _ p=>(p.const c).literal 2 (by decide)
  have highRead {j k : Nat} {e : Expr} (h : Source H e j k) (lt : j<grand J.u) (fee : k≤24) :
      Exact H (high e) (s+j : Nat) := by
    rw [Int.natCast_add]
    exact (bump.add h (by rw [←Int.natCast_add];exact nat_fits (room.down (by omega)))).get (by omega)
  have lowRead {j k : Nat} {e : Expr} (h : Source H e j k) (lt : j<grand J.u) (fee : k≤24) :
      Exact H (low e) (grand J.u-j : Nat) := by
    rw [show ((grand J.u-j : Nat):Int)=(grand J.u:Int)+ -1*(j:Int) by omega]
    exact (num.add (minus.mul h (room.down (by omega))) (room.down (by omega))).get (by omega)
  have good := small J i
  have double := two.mul dlt (c.fits (by omega))
  have awayOK : Exact H twice (away J i) := double.get (by decide)
  have back : Exact H downPay (-delta J i) := by
    rw [show -delta J i= -1*delta J i by omega]
    exact (minus.mul dlt (c.fits (by omega))).get (by decide)
  have homeOK : Exact H localPay (home J i) := by
    rw [show home J i=base J i+edge J i+ -1*(2*delta J i) by unfold home;omega]
    exact ((sum.add adj (c.fits (by omega))).add (minus.mul double (c.fits (by omega)))
      (c.fits (by omega))).get (by decide)
  have self : i/2<grand J.u := by have := totalColumns J.u J.even;omega
  have valid : J.d.line<grand J.u := by have := J.offer.line;unfold grand;omega
  have top : up J<grand J.u := by have := J.offer.row;unfold up grand;omega
  have down' : down J<grand J.u := by have := J.offer.col;unfold down grand;omega
  exact .cons (highRead a self (by decide)) homeOK
    (.cons (highRead ln valid (by decide)) awayOK
    (.cons (lowRead a self (by decide)) (sum.get (by decide))
    (.cons (lowRead b' (edge_bound J i) (by decide)) (adj.get (by decide))
    (.cons (lowRead ln valid (by decide)) awayOK
    (.cons (lowRead upper top (by decide)) back
    (.cons (lowRead lower down' (by decide)) back .nil))))))

#print axioms compile
end WordRAM.Native.Birth
