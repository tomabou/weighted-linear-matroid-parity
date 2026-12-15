import WordGaugeDeckApply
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

open Reopen Reopen.Gauge Reopen.Gauge.Heritage
open WordRAM.FieldCPU.DonorScan.Deck (read Site Pad Stable)
open WordBootGate (save)
open WordBootAuxCPU (atPC)
open WordRAM.Native.Low32.Chrono.Tint.Archive (Stationary apexE)

open WordRAM.FieldCPU.DonorScan.Deck.Issue (cmds len putIx Provides perform frame)
open WordRAM.FieldCPU.DonorScan.Deck (Ink compute)
open WordBootCursor (write write_read write_other)
variable {d₀ M:Nat} {τ:Ordinary.State b f₀}

def rowCount (c:Cursor sc u):=(rack (src c).board).rows.length
def boundary (c:Cursor sc u) (p:Nat):=p+4*rowCount c
def finish (c:Cursor sc u) (p:Nat):=p+4*totalT c
def beginAt (c:Cursor sc u) (p j:Nat):=if reverseAt c j then p else boundary c p
def endAt (c:Cursor sc u) (p j:Nat):=if reverseAt c j then boundary c p else finish c p

structure Boot (ρ:Env b) (c:Cursor sc u) (p M:Nat):Prop extends Seed ρ (physical u.n) M where
  start:atReg ρ .blk p
  mid:atReg ρ .blocks (boundary c p)
  last:atReg ρ .width (finish c p)
  size:atReg ρ .dig (totalT c)
  class_:atReg ρ .seen 22
  begin:37≤p
  bounds:finish c p≤M
  split:boundary c p≤finish c p
  reach:Small b (totalT c+totalC c)

theorem Boot.same (r:Boot ρ c p M) {δ:Env b}
    (keep:∀i:Reg,i≠.inner→i≠.hit→δ i=ρ i) : Boot δ c p M:=by
  have k (i:Reg) (a:i≠.inner) (b:i≠.hit) {x:Int} (p:atReg ρ i x):
      atReg δ i x:=by unfold atReg;rw [keep _ a b];exact p
  exact ⟨⟨⟨k _ (by decide) (by decide) r.one,k _ (by decide) (by decide) r.neg,r.space⟩,
    k _ (by decide) (by decide) r.terms,k _ (by decide) (by decide) r.base,r.low,r.fit⟩,
    k _ (by decide) (by decide) r.start,k _ (by decide) (by decide) r.mid,
    k _ (by decide) (by decide) r.last,k _ (by decide) (by decide) r.size,
    k _ (by decide) (by decide) r.class_,r.begin,r.bounds,r.split,r.reach⟩

def startPick:=Expr.test orientE (.reg .blk) (.reg .blocks)
def stopPick:=Expr.test orientE (.reg .blocks) (.reg .width)
def classPick:=Expr.add (.reg .dig) (.reg .ti)
def loadHead:List Ink:=[(24,rawE),(25,classPick),(28,revE),(30,startPick),(36,stopPick)]
def values (c:Cursor sc u) (p j:Nat):List (Nat×Nat):=
  [(24,tip (baseBook c) (fromCut c j)),(25,totalT c+j),(28,(reverseAt c j).toNat),
    (30,beginAt c p j),(36,endAt c p j)]

theorem choices (s:Boot file.env c p M) (f:Panel file.main c j)
    (slot:atReg file.env .ti j) (legal:u.Legal) (re:Reach T sc u (contactAt c).x) :
    ∃t, Provides file loadHead (values c p j) t ∧ t≤240+13*(physical u.n+(totalT c+j)+2*M):=by
  obtain ⟨v,cap⟩:=f.raw s.toConst slot legal re s.terms.small
  have size:Small b (totalT c+j):=s.reach.down (Nat.add_le_add_left (Nat.le_of_lt f.on) _)
  have cls:Eval file.main file.env classPick (totalT c+j:Nat) 3:=by
    rw [Int.natCast_add]
    exact .add (var_read s.size) (var_read slot) (by rw [←Int.natCast_add];exact nat_fits size)
  have orient:=f.flags s.toConst slot
  have rev:=orient.neg s.toConst
  have l:Reads file.main file.env startPick (beginAt c p j):=by
    unfold beginAt reverseAt
    cases e:Reopen.Gauge.row (baseBook c) (fromCut c j) <;>rw [e] at orient
    · exact orient.yes (.reg s.start)
    exact orient.no (by decide) (.reg s.mid)
  have r:Reads file.main file.env stopPick (endAt c p j):=by
    unfold endAt reverseAt
    cases e:Reopen.Gauge.row (baseBook c) (fromCut c j) <;>rw [e] at orient
    · exact orient.yes (.reg s.mid)
    exact orient.no (by decide) (.reg s.last)
  have vz:Reads file.main file.env revE (reverseAt c j).toNat:=by
    unfold reverseAt;cases e:Reopen.Gauge.row (baseBook c) (fromCut c j) <;>rw [e] at rev <;>exact rev
  have x:beginAt c p j≤M:=by
    have e:=s.bounds;have a:=s.split
    unfold beginAt;split <;>unfold finish at e a <;>omega
  have y:endAt c p j≤M:=by
    have e:=s.bounds;have a:=s.split
    unfold endAt;split <;>omega
  obtain ⟨_,l,l₀⟩:=l
  obtain ⟨_,r,r₀⟩:=r
  obtain ⟨_,z,z₀⟩:=vz
  have tiny: (reverseAt c j).toNat≤1:=Bool.toNat_le _
  refine ⟨_,.cons v (s.terms.small.down (Nat.le_of_lt cap)) (.cons cls size
    (.cons z (s.space.down (by omega)) (.cons l (s.base.small.down x)
    (.cons r (s.base.small.down y) .nil)))),?_⟩
  have fee: load startPick+load stopPick+load revE≤95:=by decide
  omega
#print axioms choices
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
