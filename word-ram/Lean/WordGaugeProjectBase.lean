import WordGaugeAlumniMap
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7600
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat→Nat} {g : Birth F P}

namespace Tint
open Ordinary WordRelative.Source WordOrbit.Stamp.Color
variable {f₀ : Nat} {codec : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code} {T : TensorBlocks.Table}
    {G : Book P} {s : Frontline F P}
    {e e₁ e₂ : Expr} {x₁ x₂ z₁ z₂ : Int}


namespace Alumni
open Salary.Roster
open WordOrbit.Packed (previous back)
open PortBill (physical)
open Flat (atAxis baseBook fromAxis fromCut)
open Ingest (Same)
variable {c:Cursor sc u} {U:Harvest F P} {B H:File b} {L₀:Nat→Nat→Int} {K R₀ w₀:Nat}
variable {xs:List Nat}

open WordRAM.Native.Low32.Chrono.Tint.Archive (count size)
local notation "totalC" => WordRAM.Native.Low32.Chrono.Tint.Archive.count
local notation "totalT" => WordRAM.Native.Low32.Chrono.Tint.Archive.size
open Ingest (addr sw)

def realE:=Expr.add (.reg .ti) (.mul (.reg .scale) (.mul (lit 2) (.reg .tj)))
def startE (r:Bool):=Expr.add (.add realE (.mul (lit 2) (.reg .outer))) (lit (r.toNat+1))
def baseE:=Expr.load .gram (lit 15) (addr .outer 5) .zero
def swE (r:Bool):=if r then Ingest.other else addr .outer 7
def aliasE (r:Bool):=Expr.test baseE (.load .gram (lit 5) (startE r) .zero)
  (.add baseE (swE r))
def entry (r:Bool):=Cmd.store .gram (lit 8) (lit 27) (startE r) (aliasE r)
def realCmd := Cmd.store .gram (lit 8) (lit 27) (inc .outer) (inc .outer)
def body := Cmd.both (entry false) (entry true)
def project := Cmd.both (.loop .outer realE realCmd) (.loop .outer (.reg .tj) body)
def mapped (h:Mem b) (c:Cursor sc u) (n:Nat):=
  ∀i<n,get h .gram 8 27 (dir i)=dir (fromAxis c i)

structure Plan (ρ:Env b) (c:Cursor sc u) : Prop extends Const ρ where
  size:atReg ρ .ti (totalT c)
  cuts:atReg ρ .tj (totalC c)
  wide:Small b (physical u.n)

theorem Plan.real (p:Plan ρ c) : Eval h ρ realE (span u) 11:=by
  have e:span u+2*totalC c=totalT c:=rfl
  have l:=p.size.small
  unfold Small at l
  have v:=Eval.add (var_read (h:=h) p.size)
    (Eval.mul (var_read p.neg) (Eval.mul (p.literal 2 (by decide)) (var_read p.cuts)
      (by unfold Fits;omega)) (by unfold Fits;omega)) (by unfold Fits;omega)
  rw [show (totalT c:Int)+ -1*((2:Int)*(totalC c:Int))=span u by omega] at v
  exact v

theorem Plan.place (p:Plan ρ c) (idx:atReg ρ .outer j) (mj:j<totalC c) (r:Bool) :
    Reads h ρ (startE r) (dir (side c j r)):=by
  have e:span u+2*totalC c=totalT c:=rfl
  have l:=p.size.small
  have small:r.toNat+1≤2:=by cases r <;>decide
  have bound:Small b (span u+2*j+(r.toNat+1)):=l.down (by omega)
  unfold Small at l
  have left:=Eval.add (p.real (h:=h)) (Eval.mul (p.literal 2 (by decide)) (var_read idx)
      (by unfold Fits;omega)) (by unfold Fits;omega)
  have x:=Eval.add left (p.literal (r.toNat+1) (by omega)) (by unfold Fits;omega)
  rw [show (span u:Int)+(2:Int)*(j:Int)+(↑r.toNat+1)=dir (side c j r) by unfold dir side;omega] at x
  refine .raw x ?_
  cases r <;>decide

theorem Plan.offset (p:Plan ρ c) (idx:atReg ρ .outer j) (mj:j<totalC c)
    (found:Found h c) (r:Bool) :
    Reads h ρ (swE r) (shift c j r):=by
  have l:=Ingest.addrAt (h:=h) p.toConst _ idx (p.cuts.small.down mj) 7 (by decide)
  rw [found.turn _ mj] at l
  cases r
  · exact .raw l (by decide)
  have b:sw (src c) j≤1:=by unfold sw;cases WordOrbit.Packed.flip (src c) (WordOrbit.Packed.old (src c) j) <;>decide
  have u:=p.space
  unfold Small at u
  have v:=Eval.add (var_read p.one) (Eval.mul (var_read p.neg) l
    (by unfold Fits;omega)) (by unfold Fits;omega)
  rw [show (1:Int)+ -1*↑(sw (src c) j)=↑(shift c j true) by simp [shift];omega] at v
  exact .raw v (by decide)

theorem Plan.link (p:Plan ρ c) (idx:atReg ρ .outer j) (mj:j<totalC c)
    (found:Found h c) (legal:u.Legal) (re:Reach T sc u (contactAt c).x) (r:Bool) :
    Reads h ρ (aliasE r) (dir (fromAxis c (side c j r))):=by
  have e:span u+2*totalC c=totalT c:=rfl
  have small:r.toNat+1≤2:=by cases r <;>decide
  have room:side c j r<totalT c:=by unfold side;omega
  have key:=Ingest.addrAt (h:=h) p.toConst _ idx (p.cuts.small.down mj) 5 (by decide)
  rw [found.key _ mj] at key
  have base:=Eval.load (a:=.gram) (p.literal 15 (by decide)) key zero_read
  rw [found.anchors _ mj] at base
  have rb:Reads h ρ baseE (baseRow c j):=.raw base (by decide)
  have sb:Small b (dir (fromAxis c (side c j r))):=p.wide.down (high legal re room)
  rw [combine mj r] at sb ⊢
  split
  next none=>
    rw [none,Int.natCast_zero] at rb
    obtain ⟨_,q,f⟩:=p.place (h:=h) idx mj r
    have v:=Eval.load (a:=.gram) (p.literal 5 (by decide)) q zero_read
    rw [dir,found.copy _ room] at v
    apply rb.yes
    refine .raw v ?_
    change 11+_+1+1≤11+load (startE r)+1+1
    omega
  next ne=>
    rw [ite_eq_right ne] at sb
    rw [Int.natCast_add]
    exact rb.no (by omega) (rb.added (p.offset idx mj found r) (by rw [←Int.natCast_add];exact nat_fits sb))

#print axioms Plan.link
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
