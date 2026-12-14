import PortDeadlineMerge
import PortChartMotionCap

/-! Compare real signed charge records in reverse ledger order.
The current entry is on the left of the min; hence equal prices
retain the earliest real cut in the ledger, as in Books.winner.
The driver reads actual index pointers and both components of q. -/
namespace PortSignedCap
open Lean.Grind ParityCode ParityPrice ParityMachine
open PortChart hiding choose key
open PortDeadlineMerge (key cell)
open PortDeadlineTree (Entry choose)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4600000
set_option maxRecDepth 6500

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y : Ctrl F P} {n : Nat}

def wire : List Atom := [.mov 76 85,.mov 77 83,.mov 78 85]
def turn : Cmd := block wire ;;ₚ PortDeadlineMerge.program ;;ₚ block [.inc 83]
def scan : Cmd := PortChart.loop (.le 84 83) turn

def reify (x : Ctrl F P) (p : Nat) : Option (Entry (Lex P)) :=
  if p=0 then none else some (key x p,p)

theorem readChoice (x : Ctrl F P) (a b : Nat) :
    reify x (PortDeadlineMerge.id (choose (cell x a) (cell x b)))=choose (cell x a) (cell x b) := by
  by_cases ha : x.index a=0 <;> by_cases hb : x.index b=0 <;>
    simp [reify,cell,ha,hb,choose,PortDeadlineMerge.id]
  split <;> simp [reify,PortDeadlineMerge.id,ha,hb]

structure Moved (x y : Ctrl F P) : Prop where
  i : y.index 83=x.index 83+1
  stop : y.index 84=x.index 84
  dst : y.index 85=x.index 85
  min : cell y (x.index 85)=choose (cell x (x.index 83)) (cell x (x.index 85))
  keep : ∀ j,j<75 ∨ 85<j → j≠x.index 85 → y.index j=x.index j
  value : y.value=x.value
  field : y.field=x.field
  res : y.result=x.result

theorem advance (lo : 100≤x.index 83) (dest : 100≤x.index 85) :
    ∃ z,Runs sc u turn x z 22 ∧ Moved x z := by
  let s := after sc x wire
  have k (j : Nat) (h : j≠76) (m : j≠77) (p : j≠78) : s.index j=x.index j := by
    simp [s,wire,after,act,setI,put,h,m,p]
  have a : s.index 77=x.index 83 := by simp [s,wire,after,act,setI,put]
  have b : s.index 78=x.index 85 := by simp [s,wire,after,act,setI,put]
  have d : s.index 76=x.index 85 := by simp [s,wire,after,act,setI,put]
  obtain ⟨m,r,v,f,res,_,fixed⟩ := PortDeadlineMerge.physical (sc:=sc) (u:=u)
    (a.symm ▸ lo) (b.symm ▸ dest)
  let z := setI m 83 (m.index 83+1)
  have same (j : Nat) (h : j≠83) : z.index j=m.index j := set_ne _ _ h
  have plain (j : Nat) (fr : j<75 ∨ 82<j) (apart : j≠x.index 85) : m.index j=s.index j := by
    rw [fixed j fr,d,ite_eq_right apart]
  have ptr : m.index (x.index 85)=
      PortDeadlineMerge.id (choose (cell x (x.index 83)) (cell x (x.index 85))) := by
    rw [fixed _ (.inr (by omega)),d,ite_eq_left rfl,a,b]
    have c₁ : cell s (x.index 83)=cell x (x.index 83) := by
      simp [cell,key,k (x.index 83) (by omega) (by omega) (by omega),show s.value=x.value from rfl]
    have c₂ : cell s (x.index 85)=cell x (x.index 85) := by
      simp [cell,key,k (x.index 85) (by omega) (by omega) (by omega),show s.value=x.value from rfl]
    rw [c₁,c₂]
  refine ⟨z,(straight sc u x wire).seq (r.seq (straight sc u m [.inc 83])),?_⟩
  refine ⟨?_,?_,?_,?_,?_,v,f,res⟩
  · change m.index 83+1=_
    rw [plain _ (.inr (by decide)) (by omega),k _ (by decide) (by decide) (by decide)]
  · rw [same _ (by decide),plain _ (.inr (by decide)) (by omega),k _ (by decide) (by decide) (by decide)]
  · rw [same _ (by decide),plain _ (.inr (by decide)) (by omega),k _ (by decide) (by decide) (by decide)]
  · rw [show cell z (x.index 85)=reify x (z.index (x.index 85)) from by simp [cell,reify,key,v,z,setI,show s.value=x.value from rfl]]
    rw [same _ (by omega),ptr,readChoice]
  intro j h apart
  rw [same _ (by omega),plain _ (h.imp_right (by omega)) apart,k _ (by omega) (by omega) (by omega)]

def stream (x : Ctrl F P) (start : Nat) : Nat→List (Option (Entry (Lex P)))
  | 0=>[]
  | n+1=>cell x start::stream x (start+1) n

def reduce : List (Option (Entry (Lex P)))→Option (Entry (Lex P))→Option (Entry (Lex P))
  | [],v=>v
  | x::xs,v=>reduce xs (choose x v)

theorem streamEq {a b : Ctrl F P} {p k : Nat}
    (h : ∀i,p≤i→i<p+k→cell a i=cell b i) :
    stream a p k=stream b p k := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [stream,stream,h _ (Nat.le_refl _) (by omega),ih]
    exact fun i lo hi=>h i (by omega) (by omega)

structure Done (x y : Ctrl F P) (n : Nat) : Prop where
  cursor : y.index 83=x.index 83+n
  dst : y.index 85=x.index 85
  result : cell y (x.index 85)=reduce (stream x (x.index 83) n) (cell x (x.index 85))
  keep : ∀ j,j<75 ∨ 85<j → j≠x.index 85 → y.index j=x.index j
  val : y.value=x.value
  field : y.field=x.field
  res : y.result=x.result

theorem run (inLo : 100≤x.index 83) (outLo : 100≤x.index 85)
    (endAt : x.index 84=x.index 83+n) (off : x.index 85<x.index 83 ∨ x.index 84≤x.index 85) :
    ∃ y,Runs sc u scan x y (24*n+1) ∧ Done x y n := by
  induction n generalizing x with
  | zero =>
    have stop : test x (.le 84 83) := by simp [test,endAt]
    exact ⟨x,Runs.stop sc u stop turn,by simp, rfl,rfl,fun _ _ _=>rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    have cont : ¬test x (.le 84 83) := by change ¬x.index 84≤x.index 83;omega
    obtain ⟨m,p,step⟩ := advance (sc:=sc) (u:=u) inLo outLo
    have next : m.index 84=m.index 83+n := by rw [step.stop,step.i,endAt];omega
    have within : m.index 85<m.index 83 ∨ m.index 84≤m.index 85 := by
      rw [step.dst,step.i,step.stop]
      omega
    obtain ⟨y,tail,done⟩ := ih (x:=m) (step.i ▸ Nat.le_succ_of_le inLo)
      (step.dst.symm ▸ outLo) next within
    refine ⟨y,(Runs.again cont p tail).mono (by omega),?_,?_,?_,?_,done.val.trans step.value,
      done.field.trans step.field,done.res.trans step.res⟩
    · rw [done.cursor,step.i]
      omega
    · exact done.dst.trans step.dst
    · have eq : stream m (x.index 83+1) n=stream x (x.index 83+1) n := by
        apply streamEq
        intro i l hi
        have same := step.keep i (.inr (by omega)) (by omega)
        simp [cell,key,step.value,same]
      rw [←step.dst,done.result,step.dst,step.min,step.i,eq,stream,reduce]
    · intro j range apart
      exact (done.keep j range (step.dst.symm ▸ apart)).trans (step.keep j range apart)

#print axioms run
end PortSignedCap
