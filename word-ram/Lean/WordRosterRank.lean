import WordRosterIssue
namespace WordRAM.FieldCPU.Gift
open Ordinary Native ParityCode Lean.Grind ParityRectRun
open PortController (grand)
open ParityPriceDigits (count)
open ParityMachine (put)
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortEpoch.Physical.Sparse (reals)
open WordOrbit (Contact)
open Native.Pane (Directory)
open RollCode (Tape pack)
set_option maxHeartbeats 1700000
set_option maxRecDepth 7800
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f n j k pc t d R i : Nat} {sc : Scalars P} {u : Input F P}
  {C : Codec F f} {H G L : File b} {weights : Ix b→Word b}
  {x y z : Ctrl F P} {q : List Code} {s : Sheet F P}
  {X : Tape F} {name : Nat→Nat} {D N : Nat} {front back : List Code}
  {α : Nat→Int}

open PortBill (physical)
open StencilStartup (directory)
open StencilPort (header)
open StencilCode
open RollCode (setI)
open PortChart.Exit (graph)
open ForestLine.Executable
variable {T : TensorBlocks.Table} {Y Z : Tape F} {l : Nat}

open Native.Low32.Salary
open Native.Low32.Salary.Carry.Switch (receive dispatch spanAt)
open Native.Low32.Salary.Gather (Setup desc)
open Consult.Roster (Common Slots)
open WordFredman (Cell)

variable {V : Store} {M ot : Nat→Int} {en : Enabled T sc u s} {Q : Slots}
  {owner : Cell→Nat} {role : ParityGuard.Role} {w m K : Nat}


variable {no : Nat}


open WordBootAuxCPU (atPC)
open WordBootGate (save captureAt ownEnv captured)
open WordBootWeightInit (litAt)
open WordBootWeightAbs (compAt)
open Native.Low32.Salary.Carry.Switch.Residual (Dues Outside grant sizeGrant)
variable {σ : State b f} {I : InputROM b f}



open Native.Low32
open WordRelative.Source (contactAt after)
open PortController (span)
open WordOrbit.Address (axes)
variable {c : Cursor sc u} {r : Nat} {dir : Nat→Nat}

open WordGram
open Consult.Roster (Slot)
variable {D₀ : Nat→Nat} {L₀ : Nat→Nat→Int} {dec : Coord→Option Nat}

open Roster.Previous (decodeAt addr decodeLen decodeRun)


def rankExpr : Expr:=.quot (.add (.add (.reg .ti) (.reg .ti))
  (.mul (.reg .old) (.quot (.reg .hit) (.reg .inner)))) (.reg .terms)

def rankCode (T : TensorBlocks.Table) : List Code:=
  [.capture .hit (.reg (header T)),.capture .ti (.reg 16),
   .lit .inner 64,.lit .old (-1),.lit .terms 3,.compute false .hit rankExpr]

theorem rankLen (T : TensorBlocks.Table) : (rankCode T).length=6:=rfl

theorem rankEval {ρ : Env b} {a : Mem b} (even : u.m%2=0)
    (hi : atReg ρ .hit (physical u.n)) (g : atReg ρ .ti (grand u)) (scale : atReg ρ .inner 64)
    (neg : atReg ρ .old (-1)) (three : atReg ρ .terms 3) (room : Small b (2*grand u)) :
    Eval a ρ rankExpr u.m 11:=by
  have n : Small b u.n:=hi.small.down (by unfold physical;omega)
  have v : Eval a ρ (.quot (.reg .hit) (.reg .inner)) (u.n:Int) 3:=
    .quot (var_read hi) (var_read scale) (by decide)
      (by unfold physical;omega) (nat_fits n)
  have nh : Fits b ((-1)*(u.n:Int)):=by simpa [Fits,Small] using n
  have add : Fits b ((grand u:Int)+(grand u:Int)):=by
    rw [←Int.natCast_add];exact nat_fits (room.down (by omega))
  have eq : (grand u:Int)+(grand u:Int)+(-1)*(u.n:Int)=3*(u.m:Int):=by
    unfold grand ParityPriceDigits.count Input.n;omega
  have s : Fits b ((grand u:Int)+(grand u:Int)+(-1)*(u.n:Int)):=by
    rw [eq];unfold Fits;have lim : (2*grand u)<2^b:=room;omega
  exact .quot (.add (.add (var_read g) (var_read g) add) (.mul (var_read neg) v nh) s)
    (var_read three) (by decide) eq (nat_fits (room.down (by unfold grand;omega)))

theorem rankAt (front tail : List Code) (space : Small b (front.length+5))
    (h : Closed T sc u s X H name Q V M m R w K t)
    (hi : labelAt σ (.reg (header T))=physical u.n) (g : labelAt σ (.reg 16)=grand u)
    (room : Small b (2*grand u)) (valid : Small b 64) :
    ∃B, Native.Run C I (front++rankCode T++tail)
      (atPC σ H front.length) (.step (atPC σ B (front.length+6))) 22 ∧
      Closed T sc u s X B name Q V M m R w K t ∧ atReg B.env .hit u.m ∧ B.main=H.main := by
  let A:=save H .hit (physical u.n)
  let B:=save A .ti (grand u)
  let D:=save B .inner 64
  let E:=save D .old (-1)
  let J:=save E .terms 3
  let Z:=save J .hit u.m
  have f64 : Fits b 64:=valid
  have f3 : Fits b 3:=valid.down (by decide)
  have fn : Fits b (-1):=valid.down (by decide)
  have ent (i : Nat) (lt : i<6):=WordBootCell.embedded front (rankCode T) tail i lt
  have ok (i : Nat) (lt : i≤5):=space.down (show front.length+i≤front.length+5 by omega)
  have t₀:=captureAt (C:=C) (I:=I) (σ:=σ) (H:=H) (dst:=.hit) (a:=.reg (header T))
    (ok 0 (by decide)) (ent 0 (by decide))
  rw [hi] at t₀
  have t₁:=captureAt (C:=C) (I:=I) (σ:=σ) (H:=A) (dst:=.ti) (a:=.reg 16)
    (ok 1 (by decide)) (ent 1 (by decide))
  rw [g] at t₁
  have t₂:=litAt (C:=C) (I:=I) (σ:=σ) (H:=B) (dst:=.inner)
    (ok 2 (by decide)) (ent 2 (by decide)) f64
  have t₃:=litAt (C:=C) (I:=I) (σ:=σ) (H:=D) (dst:=.old)
    (ok 3 (by decide)) (ent 3 (by decide)) fn
  have t₄:=litAt (C:=C) (I:=I) (σ:=σ) (H:=E) (dst:=.terms)
    (ok 4 (by decide)) (ent 4 (by decide)) f3
  obtain ⟨en,_⟩:=h.roster
  have proof0:=rankEval (ρ:=J.env) (a:=J.main) en.even
    (ownEnv H .hit (hi ▸ captured σ (.reg (header T))))
    (ownEnv A .ti (g ▸ captured σ (.reg 16))) (ownEnv B .inner f64) (ownEnv D .old fn)
    (ownEnv E .terms f3) room
  have t₅:=compAt (C:=C) (I:=I) (σ:=σ) (H:=J) (r:=.hit)
    (ok 5 (by decide)) (ent 5 (by decide)) proof0 proof0.fits
  exact ⟨Z,.more t₀ (.more t₁ (.more t₂ (.more t₃ (.more t₄ (.one t₅))))),
    ⟨h.ready,h.touch,h.table,h.bound,h.dim,h.archive,h.origin,h.sizeAt,h.width,h.cap,
      ⟨h.tab.br,h.tab.bw,h.tab.aux,h.tab.main,h.tab.norm,h.tab.size⟩,h.roster⟩,
    ownEnv J .hit proof0.fits,rfl⟩

#print axioms rankAt
end WordRAM.FieldCPU.Gift

