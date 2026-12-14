import PortChartRoundRotor
import BoardChroniclePriced
/-!
Exact event receipts. The reference dispatcher below uses the vacant
logical names; the same receipt applies to fresh physical allocator
names, with the real used/final flags for a historical log.
-/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable
open ParityDefect (defect)
open ParityBridge (Basis)
open PortPivot (normalized)
open Reopen Reopen.Gauge Reopen.Gauge.Heritage Reopen.Gauge.Mixed
open PortController (span)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
set_option maxRecDepth 7000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w : Books P}
  {xs routes : Nat→List Nat} {h : Harvest F P} {i j : Nat} {storage : Nat→Nat→List Nat}
variable {z : Frontline F P} {b : Books P} {k t d : Nat} {δ : Lex P}
open ParityGuard (Closed)
open ParityGuard ParityBud ParitySenderTrack BoardCalendar
open Station (forgetKey)
variable {l : Log F P} {q : Pocket F P} {r : Nat} {c : Cutout}

open Sweeper (Pass Clear sweep order)
open Chronicle
open PortController (grand)
variable {L:List Nat} {D E:PortLedger.Record} {label tag:Nat→Nat}

namespace RoundState
namespace Rotor
variable {x y z₁:Sheet F P}


def Sheet.fuse (x:Sheet F P) (i j t d:Nat) : Sheet F P :=
  ⟨x.line.fuseAt i j t d,x.book.fuse x.line i j t d,
    Stack.update x.line x.book x.routes,writeVolume x.line x.book t x.pages⟩

def Sheet.rise (x:Sheet F P) (i j:Nat) : Sheet F P :=
  {x with line:=x.line.rising i j}

noncomputable def Sheet.valRank (u:Input F P) (x:Sheet F P) (D:PortLedger.Record) :=
  rank u x.line x.book D

structure Bill where
  edits : Nat
  ticks : Nat
  visits : Nat
  releases : Nat
  hot : Nat
  kids : Nat

def Bill.edit : Bill := ⟨1,0,0,0,0,0⟩
def Bill.pulse (x:Sheet F P) : Bill := ⟨0,1,(order x.line).length,0,0,0⟩
def Bill.expire (x:Sheet F P) (q:Pocket F P) : Bill :=
  ⟨0,1,(order x.line).length,1,q.result.spent.toNat,q.result.kids.length⟩

def Ready.spent (a:Ready sc u x) (closed:Closed x.line.desk.s.g x.line.desk.shelf.M)
    (l:Log F P) (δ:Lex P) (t:Nat) (q:Pocket F P) : Sheet F P :=
  x.pre.instead q ((a.before closed).state.mounted.st.refill l x.routes δ t x.pages)

inductive Event (a:Ready sc u x) (D:PortLedger.Record) :
    Sheet F P→PortLedger.Record→Bill→Prop where
  | edit {z:Frontline F P} {E:PortLedger.Record} (selected:x.line.next=some z)
      (paid:Priced x.line x.book (x.book.next x.line) D E) :
      Event a D (x.next z) E .edit
  | join {i j t d:Nat} {E:PortLedger.Record}
      (hit:x.line.desk.meet=some (i,j))
      (same:x.line.desk.ancestorAt i=x.line.desk.ancestorAt j)
      (fr:x.line.desk.shelf.Fresh (x.line.desk.tag (x.line.desk.indexedFork i j) t d))
      (paid:Priced x.line x.book (x.book.fuse x.line i j t d) D E) :
      Event a D (x.fuse i j t d) E .edit
  | rise {i j:Nat} (empty:x.line.desk.meet=none) (hit:x.line.desk.discover=some (i,j)) :
      Event a D (x.rise i j) D .edit
  | pulse {δ:Lex P} (closed:Closed x.line.desk.s.g x.line.desk.shelf.M)
      (trail:Pass sc u x.book x.line (order x.line) x.pre.line) (clean:Clear x.pre.line)
      (pay:Advance (a.before closed).state δ) :
      Event a D (x.pre.shift δ) D (.pulse x)
  | release {δ:Lex P} {l:Log F P} {q:Pocket F P} {t d k:Nat} {E:PortLedger.Record}
      (closed:Closed x.line.desk.s.g x.line.desk.shelf.M)
      (trail:Pass sc u x.book x.line (order x.line) x.pre.line) (clean:Clear x.pre.line)
      (same:l.desk=x.pre.line.desk) (names:q.result.spent=true→l.FreePair t d)
      (evt:Trigger (a.before closed).state δ)
      (cap:x.pre.cap=some (δ+δ)) (old:Release (a.before closed).state l δ t d k q)
      (paid:Finished sc u q (forgetKey (x.book.tick x.pre.line.desk x.pre.line.mark δ) k) t d D E) :
      Event a D (a.spent closed l δ t q) E (.expire x q)

structure Debit (a:Ready sc u x) (D:PortLedger.Record) (y:Sheet F P)
    (E:PortLedger.Record) (bill:Bill) : Prop where
  event : Event a D y E bill
  after : Ready sc u y
  next : Tracked u y E
  basis : y.line.desk.shelf.B=x.line.desk.shelf.B
  strict : y.valRank u E < x.valRank u D
  children : dust E+bill.kids≤dust D
  retires : removals E=removals D+bill.releases
  created : issuances D+bill.hot≤issuances E
  entries : E.out.length+issuances D ≤ D.out.length+issuances E+bill.releases

variable (a:Ready sc u x) (p:Active u x.line x.book D label)
include a p

theorem Ready.edited (step:x.line.next=some z) :
    ∃E,Debit a D (x.next z) E .edit := by
  obtain ⟨E,tag,act,level,ret,more,change,size,pay⟩:=p.nextPriced a.state step
  exact ⟨E,.edit step pay,⟨a.state.next step,a.shield.next a.state step⟩,
    ⟨tag,act⟩,a.state.nextBasis step,
    a.state.nextDebit step act.ceiling level more change,
    Nat.le_of_eq level,ret,more,by dsimp [Bill.edit];omega⟩

theorem Ready.joined (hit:x.line.desk.meet=some (i,j))
    (same:x.line.desk.ancestorAt i=x.line.desk.ancestorAt j)
    (fr:x.line.desk.shelf.Fresh (x.line.desk.tag (x.line.desk.indexedFork i j) t d)) :
    ∃E,Debit a D (x.fuse i j t d) E .edit := by
  obtain ⟨E,tag,act,level,ret,more,change,size,pay⟩:=p.fuseAtPriced a.state hit same fr
  obtain ⟨after,basis,_⟩:=a.state.fuseAt hit same fr
  exact ⟨E,.join hit same fr pay,⟨after,Defended.join a.state.mounted.st a.state.season hit same fr⟩,
    ⟨tag,act⟩,basis,a.state.joinDebit hit same fr act.ceiling level more change,
    Nat.le_of_eq level,ret,more,by dsimp [Bill.edit];omega⟩

theorem Ready.awake (no:x.line.desk.meet=none) (hit:x.line.desk.discover=some (i,j)) :
    Debit a D (x.rise i j) D .edit := by
  obtain ⟨after,basis,_⟩:=a.state.rise no hit
  exact ⟨.rise no hit,⟨after,a.shield.awake a.state.mounted.st hit⟩,
    ⟨label,p.wake a.state.mounted.st hit⟩,basis,
    a.state.growDebit no hit rfl (Nat.le_refl _),Nat.le_refl _,rfl,Nat.le_refl _,Nat.le_refl _⟩


theorem Ready.moved (closed:Closed x.line.desk.s.g x.line.desk.shelf.M)
    (pay:Advance (a.before closed).state δ) :
    Debit a D (x.pre.shift δ) D (.pulse x) := by
  obtain ⟨trail,clean,_,_,act,_,_,basis,eq⟩:=a.state.preparation p a.shield closed
  have step:=pay.debit (D:=D) clean
  refine ⟨.pulse closed trail clean pay,⟨pay.state,.inl pay.paid⟩,⟨label,act.shift δ⟩,
    pay.basis.trans basis,?_,Nat.le_refl _,rfl,Nat.le_refl _,Nat.le_refl _⟩
  exact Nat.lt_of_succ_le (Nat.le_of_eq (step.trans eq))

theorem Ready.released (closed:Closed x.line.desk.s.g x.line.desk.shelf.M)
    (same:l.desk=x.pre.line.desk) (names:q.result.spent=true→l.FreePair t d)
    (evt:Trigger (a.before closed).state δ)
    (cap:x.pre.cap=some (δ+δ)) (old:Release (a.before closed).state l δ t d k q) :
    ∃E, Debit a D (a.spent closed l δ t q) E (.expire x q) := by
  obtain ⟨trail,clean,_,_,act,_,_,basis,eq⟩:=a.state.preparation p a.shield closed
  obtain ⟨E,tag,post,level,ret,more,size,pay⟩:=act.expiredPriced old evt same names
  refine ⟨E,.release closed trail clean same names evt cap old pay,
    ⟨old.state,old.defended⟩,⟨tag,post⟩,old.sameBasis.trans basis,?_,level,ret,
    Nat.le_of_eq more.symm,?_⟩
  · exact Nat.lt_of_lt_of_eq (old.debit evt same names level (by omega)) eq
  · dsimp [Bill.expire];omega

theorem Ready.readClock (closed:Closed x.line.desk.s.g x.line.desk.shelf.M)
    (idle:x.line.next=none) (busy:0<x.debt u) :
    ∃y E bill,a.step=some y ∧ Debit a D y E bill := by
  obtain ⟨_,_,_,_,_,_,cleared,basis,_⟩:=a.state.preparation p a.shield closed
  have before:=a.before closed
  have busy':0<x.pre.debt u:=by
    unfold Sheet.debt
    change 0<defect (Sweeper.sweep x.line).desk.shelf.B (graph u)
    rw [basis];exact busy
  obtain ⟨δ,evt⟩:=before.state.choose busy' cleared
  rw [a.stepClosed idle closed evt.timed]
  unfold Ready.apply
  by_cases cap:x.pre.cap=some (δ+δ)
  · rw [ite_eq_left cap]
    have names:=freshQueue x.pre.line
    obtain ⟨k,q,old⟩:=before.state.releaseFresh rfl cleared evt.timed evt.pos cap names
    obtain ⟨E,debit⟩:=a.released p closed rfl (fun _=>names) evt cap old
    have eq:(a.before closed).take δ=some q:=old.cash
    rw [eq]
    exact ⟨_,E,_,rfl,debit⟩
  rw [ite_eq_right cap]
  exact ⟨_,D,_,rfl,a.moved p closed (before.state.advance evt cap)⟩

#print axioms Ready.edited
#print axioms Ready.joined
#print axioms Ready.awake
#print axioms Ready.moved
#print axioms Ready.released
#print axioms Ready.readClock
end Rotor
end RoundState
end PortChart.Exit
