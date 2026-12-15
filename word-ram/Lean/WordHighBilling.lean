import WordHighServe
import WordFieldDirectBill
import WordSalaryTariff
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
def single (n:Nat):=4000000*(n*blockWidth n)
def lookup (n:Nat):=3000000*n

theorem rate (pos:1≤n) (bound:L≤2000*n+10):
    paidRate (blockCount n) (blockWidth n) L≤single n ∧
    pairRate (blockCount n) (blockWidth n) L≤single n:=by
  obtain ⟨a,_,p⟩:=Account.one _ _ pos bound
  have s:=Nat.mul_le_mul pos (blockDims pos).1
  unfold paidRate pairRate single
  unfold Bias.fee at a
  omega

theorem query (legal:u.Legal) (hi:p≤52*physical u.n) (lo:m≤p):
    quoteBill m p (physical u.n)+ (21+1200*physical u.n)≤lookup (grand u):=by
  have ⟨pos,_,sz⟩:=WordAudit.sizes legal
  unfold quoteBill Virtual.Feed.rows lookup
  omega

theorem onChange (pos:1≤n) (bound:L≤2000*n+10) (size:N≤128*n)
    (initial old now:Sheet F P):
    freshBill initial old now N (blockCount n) (blockWidth n) L≤
      200000*n+2*(Raw.changed old now).length*single n:=by
  have a:=Nat.mul_le_mul (paidLe old now N) (rate pos bound).1
  have b:=Nat.mul_le_mul (groupedLe initial old now N) (rate pos bound).2
  unfold groupCount at b
  unfold freshBill rawBill groupBill tariff
  rw [show load (choose false)=625 by decide,show load (pairSel false)=668 by decide,
    Nat.mul_assoc 2]
  omega

theorem onClose (pos:1≤n) (bound:L≤2000*n+10) (size:N≤128*n) (a:Sheet F P):
    rawBill true a a N (blockCount n) (blockWidth n) L≤
      200000*n+(axes a).length*single n:=by
  have h:=Nat.mul_le_mul (closeLe a N) (rate pos bound).1
  unfold closeCount at h
  unfold rawBill tariff
  rw [show load (choose true)=374 by decide]
  omega

def ticks (initial last:Sheet F P) (ls:List (Invoice F P)) (N n L:Nat):=
  ((Raw.edges last ls).map fun e=>freshBill initial e.1 e.2 N (blockCount n) (blockWidth n) L).sum
def growth (initial last:Sheet F P) (ls:List (Invoice F P)) (N:Nat):=
  ((Raw.edges last ls).map fun e=>freshCount initial e.1 e.2 N).sum

theorem edges (pos:1≤n) (bound:L≤2000*n+10) (size:N≤128*n)
    (initial last:Sheet F P) (ls:List (Invoice F P)):
    ticks initial last ls N n L ≤ ls.length*(200000*n)+2*(Raw.refreshes last ls).length*single n ∧
    growth initial last ls N≤2*(Raw.refreshes last ls).length:=by
  unfold ticks growth Raw.refreshes
  induction ls with
  | nil=>simp [Raw.edges]
  | cons a ls ih=>
    have e:=onChange pos bound size initial a.tick.base (Raw.head last ls)
    have u:=freshLe initial a.tick.base (Raw.head last ls) N
    rw [Raw.edges,List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append,
      List.length_cons,List.map_cons,List.sum_cons,Nat.succ_mul,Nat.mul_add 2,Nat.add_mul]
    dsimp only
    omega

/-- The alias+snapshot budget permits every event to force rebuilding the directory, even
on a hit with no clock, plus one more at the eventual contact. -/
def total (c:Cursor sc u) (ls:List (Invoice F P)) (L:Nat):=
  ticks c.x (contactAt c).x ls (physical u.n) (grand u) L+
  rawBill true (contactAt c).x (contactAt c).x (physical u.n)
    (blockCount (grand u)) (blockWidth (grand u)) L+
  (ls.length+1)*lookup (grand u)

theorem phase (p:Phase c ls) (legal:u.Legal) (bound:L≤2000*grand u+10):
    total c ls L ≤ 3200000000*(grand u*(grand u*blockWidth (grand u))) ∧
    growth c.x (contactAt c).x ls (physical u.n) + closeCount (contactAt c).x (physical u.n)≤754*grand u:=by
  have ⟨pos,_,sz⟩:=WordAudit.sizes legal
  have l:=p.bound.1
  have s:=(Raw.phase p).2.1
  have k:=Low32.Salary.Tariff.room (contactAt c)
  have ⟨cost,g⟩:=edges pos bound sz c.x (contactAt c).x ls
  have cst:=onClose pos bound sz (contactAt c).x
  refine ⟨?_,by have:=closeLe (contactAt c).x (physical u.n);omega⟩
  have lo:=Nat.le_mul_of_pos_right (grand u) (blockDims pos).1
  have m₁:=Nat.mul_le_mul l (Nat.mul_le_mul_left 200000 lo)
  have m₂:=Nat.mul_le_mul_right (single (grand u)) (Nat.mul_le_mul_left 2 s)
  have m₃:=Nat.mul_le_mul_right (single (grand u)) k
  have m₄:=Nat.mul_le_mul (show ls.length+1≤33*grand u by omega) (Nat.mul_le_mul_left 3000000 lo)
  have m₅:=lo.trans (Nat.le_mul_of_pos_left _ pos)
  have tot:=Nat.add_le_add cost cst
  unfold total lookup
  unfold single at m₂ m₃ tot
  simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at m₁ m₂ m₃ m₄ m₅ tot ⊢
  omega

#print axioms query
#print axioms phase
end Spend
end Cycle
end Bias.Pay
end WordRAM.Native
