import WordGaugePathNative
import WordAuditTick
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
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat→Nat} {g : Birth F P}

namespace Trail
open WordOrbit.Parent Double BoardCalendar BoardWalk
open Relay (key parent Table putKey)
variable {q₀ : Tiles} {t₀ v e z : Nat} {G : ParityBR.Graph Nat} {pool : Nat→Roster} {xs : Legs}

open WordAudit
open Reopen.Gauge.Heritage (Child)
open Doorway (Sites)
variable {a₀ : Ready sc u x.pre} {D E : PortLedger.Record} {bill : Bill} {s : WordAudit.Tick F P} {δ : Lex P}
local notation "Q" => (qtile u x k)

theorem small (c : Sites a₀.state k) (m : i∈(Q).units) (low : i<grand u) :
    (Q).base i=2*i ∧ (Q).port i=2*i+1:=by
  have z:(Q).base i=2*i:=by
    change (Station.splitPool u x.book k x.routes i).stem=_
    rw [Station.splitPool,ite_eq_left low]
    rfl
  obtain ⟨mem,nt,id,ne⟩:=c.lay.portKey m
  change (Q).port i≠(Q).base i at ne
  rw [z] at ne
  change (Q).key ((Q).port i)=i at id
  rcases c.classify mem nt with ⟨_,eq⟩|⟨j,_,_,eq⟩
  · change (Q).key ((Q).port i)=(Q).port i/2 at eq
    exact ⟨z,by omega⟩
  · change (Q).key ((Q).port i)=grand u+j at eq
    omega

theorem big (c : Sites a₀.state k) (m : grand u+j∈(Q).units) :
    Child x.book j k ∧ (Q).base (grand u+j)=x.book.stalk j := by
  refine ⟨?_,c.anchor j⟩
  obtain ⟨mem,nt,id,_⟩:=c.lay.portKey m
  rcases c.classify mem nt with ⟨flat,eq⟩|⟨l,child,_,eq⟩
  · have :=flat.small
    rw [eq] at id;omega
  · rw [eq] at id;exact Nat.add_left_cancel id ▸ child

def reply (u:Input F P) (x:Sheet F P) (j k:Nat) (t:WordAudit.Tick F P) (name:Nat→Nat) :=
  if grand u+j∈t.units then some (name ((qtile u x k).port (grand u+j))) else none

theorem pairData (c : Sites a₀.state k) (m : i∈(Q).units)
    (iss : Issued u x bill D E s) (due : s.key=some (k,δ)) (name : Nat→Nat) :
    ((Q).base i=2*i ∧ (Q).port i=2*i+1) ∨
    (∃j∈s.children,i=grand u+j ∧ (Q).base i=x.book.stalk j ∧
      reply u x j k s name=some (name ((Q).port i))) := by
  by_cases lo:i<grand u
  · exact .inl (small (a₀:=a₀) c m lo)
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (Nat.le_of_not_lt lo)
  obtain ⟨child,base⟩:=big (a₀:=a₀) c m
  right
  rcases iss.origin with ⟨rfl,_⟩|⟨l,z,rfl,_,_,_,ask⟩
  · contradiction
  cases Option.some.inj due
  exact ⟨j,List.mem_filter.mpr ⟨List.mem_reverse.mpr child.key,(ask j child.key).mpr child⟩,
    rfl,base,ite_eq_left m⟩

#print axioms pairData
end Trail
end WordRAM.Native.Low32.Chrono
