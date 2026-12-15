import WordAuditRoomCascade
namespace WordAudit.Room
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open PortLedger (Record)
open WordOrbit WordRelative.Source Reopen WordOrbit.Address
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
set_option maxRecDepth 7600
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {bill : Bill} {D E G : Record} {bs : List Bill}
  {N i j k d n : Nat} {s : Frontline F P} {w v : Books P}
  {T : TensorBlocks.Table} {c : Cursor sc u}

open PortBill (physical)


open BoardWalk BoardCalendar
variable {B t r l p e g:Nat} {z₀:Book P} {q:Tiles} {f:Cutout}

variable {L:Log F P} {δ:ParityPrice.Lex P} {routes:Nat→List Nat} {storage:Nat→Nat→List Nat}
    {A:RoundState sc u s w routes storage} {pocket:Pocket F P}
theorem All.release (a:All N B s.desk.s) (lim:∀i∈s.desk.shelf.axes,i<N)
    (ids:∀i∈w.cs,i<N) (pos:0<N) (same:L.desk=s.desk)
    (evt:RoundState.Trigger A δ) (old:RoundState.Release A L δ t d k pocket):
    All N (B+(grand u+N)) pocket.result.front.desk.s:=by
  have hand:=old.releasedCascade evt same
  unfold Station.descent at hand
  dsimp only at hand
  apply All.cascade _ _ _ (by omega) hand
  · intro i mi
    change L.desk.s.g.block i<B
    rw [same]
    exact a i mi
  · change ∀i∈L.desk.shelf.axes,i<N
    rw [same];exact lim
  intro i mi
  apply fresh (w:=Station.forgetKey w k) _ mi
  intro j mj
  exact ids _ (List.mem_of_mem_erase mj)

def bound (u:Input F P) (D:Record):=(removals D+1)*(grand u+physical u.n)
local notation "M₀" => physical u.n

theorem All.step (v:All M₀ (bound u D) x.line.desk.s)
    (lim:∀i∈axes x,i<M₀) (ids:∀i∈x.book.cs,i<M₀)
    (pos:0<M₀) (paid:Debit a D y E bill):
    All M₀ (bound u E) y.line.desk.s:=by
  unfold bound at *
  rw [paid.retires]
  cases paid.event with
  | edit step _=>exact v.edit a lim step
  | join hit same _ _=>exact v.fuse a lim hit same
  | rise _ _=>exact v
  | pulse _ trail _ _=>
    change All M₀ ((removals D+1)*(grand u+M₀)) x.pre.line.desk.s
    have e:x.pre.line.desk.s=x.line.desk.s:=trail.structural.1
    rw [e];exact v
  | release _ trail _ same _ evt _ old _=>
    have e:x.pre.line.desk.s=x.line.desk.s:=trail.structural.1
    have h:All M₀ ((removals D+1)*(grand u+M₀)) x.pre.line.desk.s:=by rw [e];exact v
    have l:∀i∈x.pre.line.desk.shelf.axes,i<M₀:=by
      rw [trail.structural.2.2.2.1]
      exact lim
    rw [Nat.add_mul, Nat.one_mul]
    exact h.release l ids pos same evt old

#print axioms All.step
end WordAudit.Room
