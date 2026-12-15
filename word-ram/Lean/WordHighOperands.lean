import WordHighPlan
namespace WordRAM.Native.Centers
open Lean.Grind ParityCode ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open WordRelative.Source
open WordWide (lit)
open Ordinary WordGram
open WordBootAuxCPU (atPC)
open WordBootGate (save ownEnv)
open FieldCPU.Gift (Charged)
open Low32 (Const)
open WordRoll.Buckets (shiftEnd shiftStart)
open Low32.Salary.Carry (remaining)
set_option linter.unusedSectionVars false
set_option maxRecDepth 6400
set_option maxHeartbeats 1500000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {r w b m k K : Nat}
  {c : Cursor sc u} {T : TensorBlocks.Table}
  {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {prog : List Code}
  {V : Store} {M : Nat→Int} {A B G : File b} {L : Nat→Nat→Int}


open Reopen
open Reopen.Gauge (Docket)
open Reopen.Gauge.Spine (depths)
open Low32.Flat (top key_mem paid pay prior)
open WordOrbit.Address (axes)
open WordOrbit.Raw (relPrice)
open WordOrbit.Raw.Affine (charge)
open WordRelative.Signed (Tiny)
open WordAudit.Anchor (ascend atChild Tight)
open WordRelative (Tagged)
variable {i j p q t : Nat} {W : Books P} {x : Sheet F P}



open Alarm (Label Ground)
open Stitch (Resident putAt before)
open Linear (Rule RoomFor)
open WordSize (mainAxis maxPrice)
open WordOrbit.Address (axes)
open ParityPrice
variable {X Y Z U:ParityPrice.Lex P} {dec:Coord→Option Nat} {a:Bool} {n:Nat}


open Low32.Flat (atAxis key_mem)
open Low32.Ingest (dir)
open WordRAM.Native.Dynamic (Feed Exact Same)
open Reentry (Chart)
variable {base start N : Nat} {D E : File b} {e e' : Expr} {z : Int}

def decParent (e:Expr) : Expr:=
  .test e .zero (.add (.reg .seen) (.quot
    (.add (.add e (.mul (.reg .scale) (.reg .outer))) (.reg .scale))
    (.add (.reg .labels) (.reg .labels))))
def sourceRow (e:Expr):Expr:=.load .gram (lit 13) e .zero
def ifLive (parent e:Expr):Expr:=.test parent .zero e
def roleSign (a:Bool):Reg:=if a then .scale else .labels
def recipe (a:Bool) (parent mid last:Expr):List (Expr×Expr):=
  [(decParent parent,.reg .labels),
   (ifLive parent (sourceRow mid),.reg (roleSign a)),(last,.reg .scale)]

def Reads (D:File b) (e:Expr) (n k:Nat) :=
  ∀E,Same D E → Eval E.main E.env e n k

theorem operands
    (cn:Const D.env) (reg:atReg D.env .outer r) (pos:atReg D.env .seen start)
    (handle:Low32.Flat.Handle r t p)
    (cap:Small b (start+t)) (a:Bool)
    {mid last:Expr} {d l:Nat}
    (node:Reads D e p d) (vale:Reads D mid i l)
    (rd:get D.main .gram 13 i 0=j)
    (endPt:Exact D last k)
    (cost:d+l≤43):
    Feed D (recipe a e mid last) (legs a (labelKey start r p) (billed j p) k) := by
  have left:Exact D (decParent e) (labelKey start r p):=by
    intro E h
    have n:=node E h
    rcases handle with rfl|⟨v,mv,rfl⟩
    · rw [labelKey,ite_eq_left rfl]
      exact ⟨_,.yes n .zero,by omega⟩
    have cc:=h.const cn
    have v₀:atReg E.env .seen start:=(h.env _ (by decide) (by decide)).trans pos
    have l₀:atReg E.env .outer r:=(h.env _ (by decide) (by decide)).trans reg
    have z₁:=Eval.mul (h:=E.main) (var_read cc.neg) (var_read l₀) (reg.small.down (by omega))
    have s:Small b (r+2*v+1):=n.fits
    have z₂:=Eval.add n z₁ (s.down (by omega))
    have z₃:=Eval.add z₂ (var_read cc.neg) (s.down (by omega))
    have half:=Eval.quot (z:=(v:Int)) z₃ (Eval.add (var_read cc.one) (var_read cc.one) (cc.fits (by decide)))
      (by decide) (by omega) (nat_fits (cap.down (by omega)))
    have z₄:=Eval.add (var_read v₀) half (cap.down (by omega))
    rw [atSlot,Int.natCast_add]
    exact ⟨_,.no n (by omega) z₄,by omega⟩
  have right:Exact D (ifLive e (sourceRow mid)) (billed j p):=by
    intro E h
    have n:=node E h
    unfold billed;split
    next eq=>subst p;exact ⟨_,.yes n .zero,by omega⟩
    have get':get E.main .gram 13 i 0=j:=by unfold get;rw [h.tape];exact rd
    rw [←get']
    exact ⟨_,.no n (by omega)
      (.load ((h.const cn).literal 13 (by decide)) (vale _ h) zero_read),by omega⟩
  have unit:Exact D (.reg .labels) 1:=fun _ h=>⟨_,var_read (h.const cn).one,by decide⟩
  have neg:Exact D (.reg .scale) (-1):=fun _ h=>⟨_,var_read (h.const cn).neg,by decide⟩
  exact .cons left unit (.cons right (by cases a;exact unit;exact neg) (.cons endPt neg .nil))

#print axioms operands
end WordRAM.Native.Centers
