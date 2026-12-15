import WordGaugeStamp
import WordGaugeConnect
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

structure Frame (old out : Mem b) (p j : Nat) : Prop where
  gr : ∀x,Small b x→∀y,Small b y→x≠p ∨ y≠j→∀ z,get out .gram x y z=get old .gram x y z
  other : ∀a,a≠.gram→out a=old a

theorem Frame.id : Frame h h p j:=⟨fun _ _ _ _ _ _=>rfl,fun _ _=>rfl⟩
theorem Frame.trans (a : Frame old h p j) (c : Frame h out p j) : Frame old out p j:=
  ⟨fun _ u _ v g z=>(c.gr _ u _ v g z).trans (a.gr _ u _ v g z),fun _ e=>(c.other _ e).trans (a.other _ e)⟩
theorem Frame.put (a : Frame old h p j) (z : Nat) (v : Int) :
    Frame old (WordRAM.put h .gram p j z v) p j:=by
  apply a.trans
  constructor
  · intro x sx y sy ne t
    have e : ¬(x=p ∧ y=j ∧ (idx b t).val=z):=by omega
    simp [get,WordRAM.put,idx_eq sx,idx_eq sy,e]
  intro t ne;funext x y z;simp [WordRAM.put,ne]

def readAt (p : Nat) : Expr := .load .gram (lit 8) (lit p) (.reg .inner)
def label (p v : Nat) : Cmd := .store .gram (lit 8) (lit 1) (readAt p) (lit v)
def write (p v : Nat) (R : Reg) := Cmd.loop .inner (.reg R) (label p v)
def writes (p v n : Nat) := 4+n*(17+3+(17+(1+2*p)+1+1)+(1+2*v)+1+3)
def tracks (h : Mem b) (p n : Nat) (f : Nat→Nat) :=
    ∀i<n,get h .gram 8 p i=f i
theorem trackRead (c : Const ρ) (tr : tracks h p n f) (lt : i<n) (si : atReg ρ .inner i) (lp : p≤33) :
    Eval h ρ (readAt p) (f i) (17+(1+2*p)+1+1) ∧ Small b (f i) := by
  have e:=tr i lt
  have l : Eval h ρ (readAt p) (get h .gram 8 p i) (17+(1+2*p)+1+1):=
    .load (c.literal _ (by decide)) (c.literal _ (by omega)) (var_read si)
  rw [e] at l
  have m : Fits b (f i):=by rw [←e];exact Subtype.property _
  exact ⟨l,m⟩

def Seen (f : Nat→Nat) (n r : Nat) := ∃i<n,f i=r
structure Done (h out : Mem b) (f : Nat→Nat) (n v : Nat) : Prop extends Frame h out 8 1 where
  hit : ∀j, Seen f n j → get out .gram 8 1 j=v
  miss : ∀j,Small b j→¬Seen f n j→get out .gram 8 1 j=get h .gram 8 1 j

variable {v : Nat}
theorem through (c : Const ρ) (tr : tracks old p n f) (fr : Frame old h 8 1)
    (l : p≤33) (ne : p≠1) : tracks h p n f :=
  fun i m=>(fr.gr 8 (c.space.down (by decide)) p (c.space.down (by omega)) (.inr ne) i).trans (tr i m)

theorem walk (c : Const ρ) (tr : tracks h p n f) (l : p≤33) (ne : p≠1)
    (count : atReg ρ R n) (lv : v≤33) :
    ∃out,Exec h ρ (write p v R) out (writes p v n) ∧ Done h out f n v := by
  apply GaugeClass.loop count (fun j out=>Done h out f j v) ⟨.id,by simp [Seen],fun _ _ _=>rfl⟩
  intro i mi a done
  have cc : Const (bind ρ .inner i):=⟨c.one,c.neg,c.space⟩
  have si:=count.small.down (Nat.le_of_lt mi)
  have ss : Small b 8:=c.space.down (by decide)
  have sv : Fits b (v:Int):=c.fits (by omega)
  obtain ⟨e,sm⟩:=trackRead cc (through c tr done.toFrame l ne) mi (one_bound si) l
  refine ⟨_,.store (cc.literal _ (by decide)) (cc.literal _ (by decide)) e (cc.literal _ (by omega)),
    done.toFrame.put _ _,?_,?_⟩
  · rintro j ⟨k,m,rfl⟩
    by_cases eq : f k=f i
    · rw [eq];exact written ss (c.space.down (by decide)) sm sv
    have lt : k<i:=by have u:k≠i:=fun z=>eq (congrArg f z);omega
    have lt' : Small b (f k) := by
      have e:=tr k (Nat.lt_trans lt mi)
      have h : Fits b (f k):=by rw [←e];exact Subtype.property _
      exact h
    rw [read_put _ _ _ ss (c.space.down (by decide)) lt' _ _ _ sv,ite_eq_right (by simp [eq])]
    exact done.hit _ ⟨k,lt,rfl⟩
  intro j sj no
  rw [read_put _ _ _ ss (c.space.down (by decide)) sj _ _ _ sv,ite_eq_right (by
    rintro ⟨_,_,_,rfl⟩;exact no ⟨i,by omega,rfl⟩)]
  exact done.miss _ sj (fun ⟨k,m,e⟩=>no ⟨k,by omega,e⟩)

#print axioms walk
end WordRAM.Native.Low32.Chrono
