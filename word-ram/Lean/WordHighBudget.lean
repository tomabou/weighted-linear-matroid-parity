import WordHighRenew
import WordFieldBirthStart
namespace WordRAM.Native
open Ordinary WordGram ParityCode ParityPrice Lean.Grind WordPairMachine
  WordForest25 ForestLine.Executable WordRelative WordRelative.Signed
open PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordOrbit WordRelative.Source WordRadixTrace WordTags 
open PortController (grand)
set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {T : TensorBlocks.Table} {a : Sheet F P}
  {b f m r w W : Nat} {H : File b} {σ : State b f}
  {C : Codec F f} {I : InputROM b f} {code : List Code}
  {V : Store} {M : Nat → Int} {dec : Coord→Option Nat}
  {h : Enabled T sc u a} {x : a.line.desk.s.Sender}
  {o y : Nat→Int} {i j k : Nat}



namespace Bias.Pay
open Alarm (bias halfTag Label Ground)
open Stitch (putAt before Resident)
open Linear (Rule RoomFor)
open WordClockMin (hgt role)
open WordSize (mainAxis maxPrice)
open WordBootAuxCPU (atPC)
open WordOrbit.Address (axes)
open Low32.Salary (parent)
open Reopen (tip)
variable {K n d : Nat} {D : File b}
  {post' : Sheet F P} {ok : Ready sc u a} {G E:PortLedger.Record} {bill:Bill}


open WordRelative.Signed (rawSource)
open Low32.Salary (amount cent formula)
variable {a₁:Sheet F P}



open Low32 (Const)
open Low32.Chrono (tracks)
open Low32.Chrono.Tint (number Reads load)
open Low32.Chrono.Relay (Live)
open Low32.Chrono.Tint.Photo (Archive shows)
open Low32.Ingest (bit dir)
open Account.Rise (see cursor seeRead prior readSame shown)
open WordWide (lit)
variable {N : Nat} {ρ:Env b} {h₀:Mem b}

open Low32.Chrono.Tint (iteE andE notE)
open Low32.Chrono (Present)
open Low32.Chrono.Tint.Photo (Taken)
open Raw.Affine (boss)
open Account.Rise (waiting same)
variable {final:Bool} {old now:Sheet F P}

open WordBootGate (save ownEnv)
open WordBootWeightAbs (compAt)
open Low32.Chrono.Tint.Station (access)
open Low32.Chrono.Double (read)

variable {V':Store} {M':Nat→Int} {J:File b} {l:Nat} {A:Nat→Nat}

namespace Cycle
open WordBootGate (captureAt)
open WordBootAuxCPU (jumpAt)
open Probe (index)
open Centers (Intact)
variable {op:Expr} {body:List Code} {pc dest header fee:Nat}


variable {Q:Inv b} {work:Nat→Bool} {L:Nat}



variable {start slot:Nat} {h₁:Mem b} {Y:Target} {V₀:Store} {M₀:Nat→Int}

variable {base:Nat} {initial:Sheet F P} {buf:Nat→Nat→Int}
open Centers (Bank Archived Offset)

open WordBootWeightInit (litAt)
variable {begin_:Bool} {tag ctr:Nat→Nat}

open WordAudit (blockCount blockWidth blockDims)
open PortBill (physical)
open Virtual.Feed (quoteBill)
variable {c:Cursor sc u} {ls:List (Invoice F P)} {p:Nat}

namespace Spend

/-- Exact additive envelope of every refresh, allowing a fresh clock-origin
append even on steps which did not move the origin. -/
def advance (e:Sheet F P×Sheet F P):=1+addRows e.1 e.2

theorem byEdges (u:Input F P) (a:Sheet F P) (ls:List (Invoice F P)):
    ((Raw.edges a ls).map advance).sum=
      2*ls.length+2*((Raw.edges a ls).flatMap (fun p=>Raw.birth p.1 p.2)).length+
        2*(Raw.refreshes a ls).length ∧
    ((Raw.edges a ls).map (refreshFee u)).sum=
      ((Raw.edges a ls).map (Account.Rise.perEvent u)).sum+
      ls.length*(200000*grand u)+2*(Raw.refreshes a ls).length*single (grand u):=by
  unfold Raw.refreshes
  induction ls with
  | nil=>simp [Raw.edges]
  | cons x ls ih=>
    simp only [Raw.edges,List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append,List.length_cons]
    rw [ih.1,ih.2]
    rw [Nat.succ_mul ls.length]
    simp only [advance,addRows,refreshFee,Nat.mul_add 2,Nat.add_mul]
    constructor <;> omega

def stageFee (c:Cursor sc u) (ls:List (Invoice F P)):=
  ((Raw.edges (contactAt c).x ls).map (refreshFee u)).sum +
  (44+rawBill true (contactAt c).x (contactAt c).x (physical u.n)
    (blockCount (grand u)) (blockWidth (grand u)) (2000*grand u+10))

def extraRows (c:Cursor sc u) (ls:List (Invoice F P)):=
  ((Raw.edges (contactAt c).x ls).map advance).sum+closeCount (contactAt c).x (physical u.n)

theorem stage (p:Phase c ls) (legal:u.Legal):
    stageFee c ls ≤ 3500000000*(grand u*(grand u*blockWidth (grand u))) ∧
    extraRows c ls≤894*grand u:=by
  obtain ⟨pos,_,sz⟩:=WordAudit.sizes legal
  have l:=p.bound.1
  have s:=(Raw.phase p).2.1
  have k:=Low32.Salary.Tariff.room (contactAt c)
  have ⟨growth,fee⟩:=byEdges u (contactAt c).x ls
  have a:=(Account.reserved p).1
  unfold Account.roster at a
  rw [List.length_append] at a
  have z:=Account.Rise.posted p legal
  have cst:=onClose pos (Nat.le_refl _) sz (contactAt c).x
  refine ⟨?_,?_⟩
  · have lo:=Nat.le_mul_of_pos_right (grand u) (blockDims pos).1
    have m₁:=Nat.mul_le_mul l (Nat.mul_le_mul_left 200000 lo)
    have m₂:=Nat.mul_le_mul_right (single (grand u)) (Nat.mul_le_mul_left 2 s)
    have m₃:=Nat.mul_le_mul_right (single (grand u)) k
    have m₅:=lo.trans (Nat.le_mul_of_pos_left _ pos)
    unfold stageFee
    rw [fee]
    unfold single at m₂ m₃ cst ⊢
    unfold Account.Rise.phaseUnit at z
    simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at m₁ m₂ m₃ m₅ cst z ⊢
    omega
  unfold extraRows
  rw [growth]
  have :=closeLe (contactAt c).x (physical u.n)
  omega

theorem fits (p:Phase c ls) (legal:u.Legal) (old:m≤46*grand u+2):
    m+extraRows c ls≤940*grand u+2 ∧
    m+extraRows c ls≤45*physical u.n ∧ m+extraRows c ls≤2000*grand u+10:=by
  have h:=(stage p legal).2
  have ⟨pos,cap,_⟩:=WordAudit.sizes legal
  omega

#print axioms stage
#print axioms fits
end Spend
end Cycle
end Bias.Pay
end WordRAM.Native
