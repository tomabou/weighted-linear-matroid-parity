import WordAuditRoomStep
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

local notation "M₀" => physical u.n

theorem lower (u:Input F P) (D:Record):grand u+physical u.n≤bound u D:=by
  unfold bound;rw [Nat.add_mul,Nat.one_mul];omega

theorem paid (legal:u.Legal) (h:Paid T sc u x D n):All M₀ (bound u D) x.line.desk.s:=by
  induction h with
  | @start D ok _=>
    intro i hi
    change i/2<bound u D
    have:=lower u D
    omega
  | @move x y D E n a _ old _ p ih=>
    have prior:Reach T sc u x:=⟨D,n,old⟩
    have lim:=(Packed.high legal prior).2
    have ids:=Stamp.capacity legal prior
    obtain ⟨h1,h2,_⟩:=WordAudit.sizes legal
    exact ih.step lim (fun i m=>(ids.2 i m).1) (by omega) p
  | @renew D E n q old busy tr _=>
    have h:Reach T sc u (after q):=⟨E,n+1,.renew old busy tr⟩
    have ids:=Stamp.capacity legal h
    intro i mi
    exact Nat.lt_of_lt_of_le (fresh (w:=(after q).book) (fun j m=>(ids.2 j m).1) mi) (lower u E)

theorem quadratic (legal:u.Legal) (p:Tracked u x D):
    bound u D+(grand u+M₀)≤M₀*M₀:=by
  obtain ⟨_,a⟩:=p
  have hi:=a.removalCeiling
  obtain ⟨h1,h2,_⟩:=WordAudit.sizes legal
  have mult:=Nat.mul_le_mul (show 2*(removals D+2)≤M₀ by omega) (show grand u+M₀≤2*M₀ by omega)
  rw [Nat.mul_assoc, Nat.mul_left_comm (physical u.n) 2] at mult
  unfold bound
  rw [show removals D+2=removals D+1+1 by rfl,Nat.add_mul (removals D+1) 1,Nat.one_mul] at mult
  omega

theorem capacity (legal:u.Legal) (h:Reach T sc u x):
    Desk.spare ((axes x).map x.line.desk.s.g.block)+(grand u+M₀)≤M₀*M₀:=by
  have lim:=(Packed.high legal h).2
  obtain ⟨D,n,w⟩:=h
  have spare:=All.spare (A:=x.line.desk) (paid legal w) lim
  exact Nat.le_trans (Nat.add_le_add_right spare _) (quadratic legal w.valid.2.1)

#print axioms paid
#print axioms capacity
end WordAudit.Room
