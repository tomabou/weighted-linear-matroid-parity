import WordRosterStore
import WordRosterGauge
namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {P F : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} 
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}


namespace Salary
open PortController (span totalColumns)
open WordOrbit
open WordSize (now)
open WordOrbit.Address (axes)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
open ParityGuard (Role move)
variable {x y z : Sheet F P} {a : Ready sc u x} {D E G : PortLedger.Record} {bill : Bill}
    {T : TensorBlocks.Table}

variable {send : Nat→Nat} {w : Books P} {L : List Nat}
    {o : Nat} {h' : Mem b}
open WordOrbit.Raw (changed)






namespace Roster
open Ingest (Config Incoming Same bit)
open PortEpoch.Physical.Sparse (reals hitCuts)
open WordOrbit.Packed (flip)
open Source (contactAt)
open ParityConnectGate (turn swapGate popLength)
open ParityBud (ends pop)
open ParityPeelPass (Gate)
open ParityBare (stay)
variable {H : Harvest F P} {B : List Nat} {routes : Nat→List Nat}

open ParityLayout (dr dc)
open WordOrbit.Packed (Dense renew)

variable {c : Cursor sc u}

open Codegen (Billable)
open Flat (atAxis)
variable {d p q l : Nat} {e a₀ a₁ : Expr} {xs ys : List Nat} {f : Nat→Nat} {pick : Nat→Bool}



open Carry.Switch.Residual (Dues)
variable {N : Nat}



theorem otherSlot (s : Same old h 5 d 1) (m : Small b p) (ne : p≠5) (i j : Nat) :
    get h .gram p i j=get old .gram p i j := by
  simpa only [get,show idx b (idx b j).val=idx b j from Fin.ext (idx_eq (idx b j).isLt)]
    using s.gr p m i (idx b j).val (idx b j).isLt (.inl ne)

theorem keepSource (src : SourceAt old H u N) (room : Small b 66)
    (s : Same old h 5 d 1) : SourceAt h H u N := by
  refine ⟨?_,?_,?_,src.high,⟨?_,?_,?_⟩,⟨?_,?_⟩⟩
  · intro j mj;rw [otherSlot s (room.down (by decide)) (by decide),src.rows j mj]
  · intro j mj;rw [otherSlot s (room.down (by decide)) (by decide),src.cols j mj]
  · intro j mj;rw [otherSlot s (room.down (by decide)) (by decide),src.keys j mj]
  · intro j mj;rw [otherSlot s (room.down (by decide)) (by decide),src.live.first j mj]
  · intro j mj;rw [otherSlot s (room.down (by decide)) (by decide),src.live.last j mj]
  · intro j mj i mi;rw [otherSlot s (room.down (by decide)) (by decide),src.live.bits j mj i mi]
  · intro j mj;rw [otherSlot s (room.down (by decide)) (by decide),src.dues.flip j mj]
  intro j mj;rw [otherSlot s (room.down (by decide)) (by decide),src.dues.signed j mj]

def Locate (h : Mem b) (j k : Nat) (e : Expr) :=
    ∀ρ : Env b, Const ρ→atReg ρ .outer j→Billable h ρ e k 36

def inside (e i : Expr) := Expr.load .gram (lit 7) e i

def regard (e : Expr) (l : Nat) (asMark : Bool) : Expr:=
  let val:=inside e (.add (label l .dig) (.reg .labels))
  if asMark then
    .test (.add val (.mul (.reg .scale) (inside e (.load .gram (lit 2) e .zero))))
      (.reg .labels) .zero
  else val

def examine (e : Expr) (l : Nat) (asMark : Bool) : Expr:=
  .mul (bitAt (label l .dig)) (regard e l asMark)

def predicate (H : Harvest F P) (k : Nat) (asMark : Bool) (i : Nat) :=
  Carry.turns H i && if asMark then mark H k i else H.ledger.sets k i

theorem verify (a : Const ρ) (src : SourceAt h H u N) (r : H.Contact sc u)
    (loc : Locate h j k e) (idx : atReg ρ .outer j) (mk : k∈H.ledger.cs)
    (si : Eval h ρ (label l .dig) i (32+2*l)) (sl : l≤1)
    (lt : i<span u) (mi : i∈H.front.desk.shelf.axes) (size : Small b (span u))
    (asMark : Bool) :
    Billable h ρ (examine e l asMark) (predicate H k asMark i).toNat 260 := by
  obtain ⟨t,rv,lim⟩:=loc ρ a idx
  have x : Eval h ρ (bitAt (label l .dig)) (bit (Carry.turns H i)) (23+(32+2*l)+1+1):=by
    rw [←src.dues.flip _ lt];exact .load (a.literal _ (by decide)) si zero_read
  have y : Eval h ρ (inside e (.add (label l .dig) (.reg .labels))) (bit (H.ledger.sets k i))
      (15+t+(32+2*l+1+1)+1):=by
    rw [←src.live.bits k mk i (src.high i mi)]
    have dir : Eval h ρ (.add (label l .dig) (.reg .labels)) (Ingest.dir i) (32+2*l+1+1):=by
      unfold Ingest.dir;rw [Int.natCast_add]
      exact .add si (var_read (show atReg _ .labels (1:Nat) from a.one))
        (by rw [←Int.natCast_add];exact nat_fits (size.down lt))
    exact .load (a.literal _ (by decide)) rv dir
  have z : Eval h ρ (inside e (.load .gram (lit 2) e .zero))
      (bit (H.ledger.sets k (H.ledger.link k).1)) (15+t+(5+t+1+1)+1):=by
    rw [←src.live.bits k mk _ (src.high _ (r.phase.base.escrow.toNetwork.axes mk).1)]
    refine .load (a.literal _ (by decide)) rv ?_
    rw [←src.live.first k mk]
    exact .load (a.literal _ (by decide)) rv zero_read
  have choose : Billable h ρ (regard e l asMark)
      (bit (if asMark then mark H k i else H.ledger.sets k i)) 197:=by
    cases asMark
    · exact ⟨_,y,by omega⟩
    have sm (b : Bool) : -1≤bit b ∧ bit b≤1:=by cases b<;>decide
    have sm₁:=sm (H.ledger.sets k i)
    have sm₂:=sm (H.ledger.sets k (H.ledger.link k).1)
    have w:=Eval.add y (Eval.mul (var_read a.neg) z (a.fits (by omega))) (a.fits (by omega))
    simp only [regard,ite_true,mark]
    cases m:H.ledger.sets k i <;>cases n:H.ledger.sets k (H.ledger.link k).1 <;>
      rw [m,n] at w
    · exact ⟨_,.yes w (var_read a.one),by omega⟩
    · exact ⟨_,.no w (by decide) zero_read,by omega⟩
    · exact ⟨_,.no w (by decide) zero_read,by omega⟩
    exact ⟨_,.yes w (var_read a.one),by omega⟩
  obtain ⟨u,sel,c⟩:=choose
  have mul (x y : Bool) : ((x && y).toNat:Int)=bit x * bit y:=by cases x<;>cases y<;>decide
  unfold predicate;rw [mul]
  exact ⟨_,.mul x sel (by rw [←mul];exact a.fits (by generalize (_ && _) = z;cases z<;>decide)),by omega⟩

#print axioms verify

end Roster
end Salary
end WordRAM.Native.Low32

