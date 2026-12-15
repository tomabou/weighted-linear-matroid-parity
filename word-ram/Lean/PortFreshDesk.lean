import PortFreshQueue
import PortFreshPop
import PortFreshLog

/-!
The only name-supply component of a contraction is determined by
the resident table and its advancing physical cursor. In particular,
freshness relative to the full Calendar, including deleted labels,
is an output rather than a precondition of a new fold.
-/
namespace PortFreshBank
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortRoster (Layout Encoded Roster Shows)
open PortChart.Replay (Untouched hop jumped hopRun)
open PortPivot (Bid)
open PortBill (physical lines)
open PortFreshPairs (quota queue clear)
open ParityPriceDigits (count)
open StencilPort (header)
open TensorBlocks (Table)

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable {F P : Type} {u : Input F P} {t : Table} {d : Bid} {x y z : Ctrl F P}
    {i j p n : Nat} {R C xs : List Nat} {r : Roster}

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]


open ForestLine.Executable (Desk Cutout)
open BoardCalendar (Log History)
open PortFreshLog (Stock)
open PortFreshPairs (demand)
open PortLedger (Valid Record)
variable {z₀ z₁ : Record} {s : Log F P} {a : Desk F P} {sc : Scalars P}

structure Loaded (t : Table) (u : Input F P) (z : Record) (s : Log F P)
    (x : Ctrl F P) (xs : List Nat) : Prop where
  space : Space t u x
  stored : Stored t u x xs
  stock : Stock (physical u.n) (lines u.m u.n) z s xs

theorem load (sc : Scalars P) (lay : Space t u x)
    (all : Shows (physical u.n) r false a.shelf.rows a.shelf.cols) (enc : Encoded t u r x)
    (v : Valid (lines u.m u.n) z₀)
    (size : a.shelf.axes.length≤2*lines u.m u.n+2*(PortLedger.cuts z₀.start).length)
    (axis : ∀ i∈a.shelf.axes,i<physical u.n) (start : demand z₀=0) :
    ∃ y, Runs sc u (program t) x y (70*physical u.n+37) ∧ Frame t u x y ∧
      Loaded t u z₀ (BoardCalendar.init a) y
        (queue (physical u.n) (lines u.m u.n) a.shelf.axes) := by
  obtain ⟨y,p,f,w⟩ := run sc lay all enc
  exact ⟨y,p,f,f.space lay,w,PortFreshLog.launch a lay.legal.1 lay.legal.2 v size axis start⟩

theorem Loaded.take (h : Loaded t u z₀ s x xs) (sc : Scalars P)
    (v : Valid (lines u.m u.n) z₁) (actual : demand z₁=demand z₀+1) :
    ∃ y i ys, Runs sc u (pop t) x y (42*physical u.n+31) ∧ Frame t u x y ∧
      xs=i::ys ∧ y.index 22=2*i ∧ y.index 23=2*i+1 ∧
      2*i+1<physical u.n ∧ PortFreshLog.Free s i ∧
      Loaded t u z₁ s y ys := by
  have pos := (PortBill.dimensions h.space.legal.1 h.space.legal.2).1
  obtain ⟨i,ys,rfl,g,k⟩ := h.stock.pop pos v actual
  obtain ⟨y,p,f,w,m,n⟩ := popRun sc h.space h.stored
  exact ⟨y,i,ys,p,f,rfl,m,n,g.room _ List.mem_cons_self,g.unused _ List.mem_cons_self,
    f.space h.space,w,⟨(List.nodup_cons.mp g.once).2,
      fun _ u=>g.unused _ (List.mem_cons_of_mem _ u),fun _ u=>g.room _ (List.mem_cons_of_mem _ u),
      g.high⟩,k⟩

theorem Loaded.fold (h : Loaded t u z₀ s x xs)
    (v : Valid (lines u.m u.n) z₁) (actual : demand z₁=demand z₀+1)
    (live : s.desk.LiveState sc) (c : Cutout)
    (plan : ∀ t b, s.desk.s.fresh t b → s.desk.s.Plan c t b) :
    ∃ y i ys, Runs sc u (pop t) x y (42*physical u.n+31) ∧ Frame t u x y ∧
      xs=i::ys ∧ y.index 22=2*i ∧ y.index 23=2*i+1 ∧
      2*i+1<physical u.n ∧ s.desk.shelf.Fresh (s.desk.tag c (2*i) (2*i+1)) ∧
      History sc s (s.fold c (2*i) (2*i+1)) ∧
      Loaded t u z₁ (s.fold c (2*i) (2*i+1)) y ys := by
  have pos := (PortBill.dimensions h.space.legal.1 h.space.legal.2).1
  obtain ⟨i,ys,rfl,g,k,q,l⟩ := h.stock.fold pos v actual live c plan
  obtain ⟨y,p,f,w,m,n⟩ := popRun sc h.space h.stored
  exact ⟨y,i,ys,p,f,rfl,m,n,g,k,q,f.space h.space,w,l⟩

#print axioms load
#print axioms Loaded.take
#print axioms Loaded.fold
end PortFreshBank
