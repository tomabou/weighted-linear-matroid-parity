import PortSignedCapActual

namespace PortSignedCap
open Lean.Grind ParityPrice ParityCode ParityMachine
open PortChart hiding key choose
open PortChart.Exit (Books)
open ForestLine.Executable (Desk)
open PortChart.PriceBank (regs)
set_option maxHeartbeats 5200000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] [OrderedAdd P] {sc : Scalars P} {u : Input F P} {x : Ctrl F P}

def passContact : Cmd := block [.lit 79 0]
def passCap : Cmd := block [.lit 79 1]
def discriminate : Cmd := fork (.le 78 79) passContact
  (PortChart.PriceBank.lex (regs 8) (regs 10) passCap passContact)
def chooseClock : Cmd := block [.lit 79 0] ;;ₚ discriminate

def attendCap (x : Ctrl F P) (contact : Lex P) : Bool :=
  match clockRead x with
  | none=>false
  | some q=>decide (q≤contact)

def contactTime (x : Ctrl F P) := PortChart.PriceBank.read x (regs 10)

theorem chooseClockRun :
    ∃ y,Runs sc u chooseClock x y 10 ∧
      y.index 79=(if attendCap x (contactTime x) then 1 else 0) ∧
      (∀ i,i≠79→y.index i=x.index i) ∧ y.value=x.value ∧ y.field=x.field ∧ y.result=x.result := by
  let z := setI x 79 0
  have K (j : Nat) (h : j≠79) : z.index j=x.index j := set_ne _ _ h
  have a : z.index 78=x.index 78 := K _ (by decide)
  have b : z.index 79=0 := by simp [z,setI,put]
  have tr := straight sc u x [.lit 79 0]
  have c₁ : PortChart.PriceBank.read z (regs 8)=PortChart.PriceBank.read x (regs 8) := rfl
  have c₂ : PortChart.PriceBank.read z (regs 10)=contactTime x := rfl
  by_cases h : x.index 78=0
  · have yes : test z (.le 78 79) := by simp [test,a,b,h]
    have run := tr.seq (Runs.yes yes (straight sc u z [.lit 79 0])
      (PortChart.PriceBank.lex (regs 8) (regs 10) passCap passContact))
    refine ⟨setI z 79 0,run.mono (by decide),?_,?_,rfl,rfl,rfl⟩
    · simp [setI,put,attendCap,clockRead,h]
    · intro j hi
      exact (set_ne _ _ hi).trans (K _ hi)
  have no : ¬test z (.le 78 79) := by simp [test,a,b,h]
  by_cases t : PortChart.PriceBank.read x (regs 8)≤contactTime x
  · have yes : PortChart.PriceBank.read z (regs 8)≤PortChart.PriceBank.read z (regs 10) := by rwa [c₁,c₂]
    have run := tr.seq (Runs.no no (PortChart.PriceBank.yes (R:=passContact)
      yes (straight sc u z [.lit 79 1])) passContact)
    refine ⟨setI z 79 1,run,?_,?_,rfl,rfl,rfl⟩
    · simp [setI,put,attendCap,clockRead,h,t]
    · intro j hi
      exact (set_ne _ _ hi).trans (K _ hi)
  have bad : ¬PortChart.PriceBank.read z (regs 8)≤PortChart.PriceBank.read z (regs 10) := by rwa [c₁,c₂]
  have run := tr.seq (Runs.no no (PortChart.PriceBank.no (L:=passCap)
    bad (straight sc u z [.lit 79 0])) passContact)
  refine ⟨setI z 79 0,run,?_,?_,rfl,rfl,rfl⟩
  · simp [setI,put,attendCap,clockRead,h,t]
  · intro j hi
    exact (set_ne _ _ hi).trans (K _ hi)

#print axioms chooseClockRun

variable {w : Books P} {a : Desk F P} {mark : Nat→Option Nat} {n R : Nat} {slot : Nat→Nat}

def takeBefore (v : Option (Lex P)) (contact : Lex P) : Bool :=
  match v with
  | none=>false
  | some q=>decide (q≤contact)

def signedRoute : Cmd := signedCap ;;ₚ chooseClock

theorem signedRouteRun (h : Pack x w a mark n R slot) (net : PortChart.Exit.Network u a mark w) :
    ∃ y,Runs sc u signedRoute x y (53*w.cs.length+21) ∧
      y.index 79=(if takeBefore (w.cap a mark) (contactTime x) then 1 else 0) ∧
      clockRead y=w.cap a mark ∧ contactTime y=contactTime x ∧
      (∀ k,w.winner a mark=some k→
        y.index (x.index 85)=slot k ∧ y.index (slot k+2)=k) ∧
      (∀ j,publicIndex x j→y.index j=x.index j) ∧
      (∀ j,j≠8→j≠9→y.value j=x.value j) ∧ y.field=x.field ∧ y.result=x.result := by
  obtain ⟨z,rs,cap,no,yes,frame,keep,F,T⟩ := signedCapRun (sc:=sc) h net
  obtain ⟨y,rr,ans,idx,val,fs,ts⟩ := chooseClockRun (sc:=sc) (u:=u) (x:=z)
  have time : contactTime z=contactTime x := by
    simp [contactTime,PortChart.PriceBank.read,regs,Adr.atReg,keep 10 (by decide) (by decide),keep 11 (by decide) (by decide)]
  have carry : clockRead y=clockRead z := by
    simp [clockRead,idx 78 (by decide),PortChart.PriceBank.read,regs,Adr.atReg,val]
  refine ⟨y,(rs.seq rr).mono (by omega),?_,carry.trans cap,?_,?_,
    fun j h=>(idx j (by have := h.1;omega)).trans (frame j h),
    fun j a b=>(congrFun val j).trans (keep j a b),fs.trans F,ts.trans T⟩
  · change _=(if (match w.cap a mark with | none=>false | some q=>decide (q≤contactTime x)) then 1 else 0)
    simpa [attendCap,cap,time] using ans
  · simp [contactTime,PortChart.PriceBank.read,regs,Adr.atReg,val,
      keep 10 (by decide) (by decide),keep 11 (by decide) (by decide)]
  · intro k win
    have p := yes k win
    have g := (h.slots k (w.won win).1).1
    exact ⟨(idx _ (by have := h.dest;omega)).trans p.1,(idx _ (by omega)).trans p.2⟩

#print axioms signedRouteRun
end PortSignedCap
