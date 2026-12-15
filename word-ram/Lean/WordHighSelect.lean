import WordHighPhoto
import WordGaugeStation
import WordHighLead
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

def rec0:=see 3 cursor
def oldHot:=andE same (notE waiting)
def obtainE (final:Bool):Expr:=.test rec0 (if final then .zero else .reg .labels) oldHot

def isHot (old:Sheet F P) (i:Nat):=decide (WordOrbit.raw old.line i≠.idle)
def alter (final:Bool) (old:Sheet F P) (i:Nat):= if i∈axes old then isHot old i else !final

theorem hot_eq (old:Sheet F P) (i:Nat):
    isHot old i=(decide (i=boss old i) && !decide (role old i=.idle)):=by
  unfold isHot boss role WordOrbit.raw
  cases e:old.line.mark (old.line.desk.s.g.block i) with
  | none=>simp
  | some d=>by_cases eq:i=d
            · subst d;simp
            simp [eq]

theorem beforeAt (cn:Const ρ) (idx:atReg ρ .old (i+1:Nat))
    (book:Taken H.main old N) (lim:i<N) (final:Bool):
    Reads H.main ρ (obtainE final) (bit (alter final old i)):=by
  have z:=seeRead (H:=H) cn (slot:=3) (by decide) (prior cn (.reg idx))
  rw [book.present i lim] at z
  unfold alter
  by_cases mi:i∈axes old
  · rw [ite_eq_left mi,hot_eq]
    rw [ite_eq_left mi] at z
    apply z.no (by decide)
    have v:=seeRead (H:=H) cn (slot:=16) (by decide) (prior cn (.reg idx))
    rw [book.idle _ mi] at v
    exact (readSame cn idx book.toArchive mi).conj (v.neg cn)
  rw [ite_eq_right mi]
  rw [ite_eq_right mi] at z
  apply z.yes
  cases final
  · exact .reg cn.one
  exact .zero

def nowPresent:=Low32.Chrono.Double.read 3 cursor
def nowMark:=Low32.Chrono.Double.read 18 (Low32.Chrono.Double.read 0 cursor)
def nowBoss:=Expr.test nowMark (.reg .old) nowMark
def sameNow:=Low32.Chrono.Tint.eq (.reg .old) nowBoss
def nowIdle:=Expr.test nowPresent .zero (.test sameNow (.reg .labels) (Low32.Chrono.Double.read 16 cursor))
def latent (now:Sheet F P) (i:Nat):=decide (i∈axes now ∧ raw now.line i=.idle)

structure Current (h:Mem b) (N:Nat) (now:Sheet F P):Prop where
  active:Present h N (axes now)
  pin:tracks h 0 N (number now.line.desk)
  marks:Low32.Chrono.Tint.Marker.Stored h now.line
  idle:∀i∈axes now,get h .gram 8 16 i=bit (decide (role now i=.idle))

theorem readCurrent (cn:Const ρ) (idx:atReg ρ .old (i+1:Nat))
    (s:Current H.main N now) (lim:i<N):
    Reads H.main ρ nowIdle (bit (latent now i)):=by
  have r:=prior (H:=H) cn (.reg idx)
  have z:=Low32.Chrono.Tint.Station.access cn (j:=3) (by decide) r
  rw [s.active i lim] at z
  by_cases mi:i∈axes now
  · rw [ite_eq_left mi] at z
    apply z.no (by decide)
    have v:=Low32.Chrono.Tint.Station.access cn (j:=0) (by decide) r
    rw [s.pin _ lim,number,ite_eq_left mi] at v
    have tag:=Low32.Chrono.Tint.Station.access cn (j:=18) (by decide) v
    rw [s.marks _ mi] at tag
    have bossRead:Reads H.main ρ nowBoss (boss now i+1:Nat):=by
      unfold boss
      cases e:now.line.mark (now.line.desk.s.g.block i) with
      | none=>rw [e] at tag;exact tag.yes (.reg idx)
      | some d=>
        rw [e] at tag
        change Reads H.main ρ nowMark (d+1:Nat) at tag
        exact tag.no (by omega) tag
    have sm:Small b (boss now i+1):=by obtain ⟨_,e,_⟩:=bossRead;exact e.fits
    have s₀:=Reads.equal cn (Reads.reg idx) bossRead idx.small sm
    have s₁:=Low32.Chrono.Tint.Station.access cn (j:=16) (by decide) r
    rw [s.idle _ mi] at s₁
    simp only [Nat.add_left_inj] at s₀
    have e:latent now i=(!isHot now i):=by simp [latent,isHot,mi]
    rw [e,hot_eq]
    by_cases eq:i=boss now i
    · rw [decide_eq_true eq] at s₀ ⊢
      simp only [Bool.true_and,Bool.not_not]
      exact s₀.no (by decide) s₁
    rw [decide_eq_false eq] at s₀ ⊢
    exact s₀.yes (.reg cn.one)
  rw [ite_eq_right mi] at z
  simp only [latent,mi,false_and,decide_false]
  exact z.yes .zero

def jobs (final:Bool) (old now:Sheet F P) (i:Nat):=
  if final then alter true old i else latent now i && alter false old i

def choose (final:Bool):=if final then obtainE true else andE nowIdle (obtainE false)

theorem selected (cn:Const ρ) (idx:atReg ρ .old (i+1:Nat))
    (book:Taken H.main old N) (s:Current H.main N now) (lim:i<N) (final:Bool):
    Reads H.main ρ (choose final) (bit (jobs final old now i)):=by
  cases final
  · exact (readCurrent cn idx s lim).conj (beforeAt cn idx book lim false)
  exact beforeAt cn idx book lim true

theorem normal (old now:Sheet F P) (i:Nat):
    jobs false old now i=true ↔ i∈Raw.changed old now ∧ raw now.line i=.idle:=by
  simp only [jobs,latent,alter,isHot,Raw.changed,List.mem_filter,decide_eq_true_eq,Bool.and_eq_true,
    Bool.false_eq_true,ite_false]
  split <;>grind

theorem terminal (old now:Sheet F P) (i:Nat):
    jobs true old now i=true ↔ i∈axes old ∧ raw old.line i≠.idle:=by
  simp only [jobs,alter,isHot,ite_true]
  split <;>simp_all

#print axioms selected
#print axioms normal
#print axioms terminal
end Bias.Pay
end WordRAM.Native
