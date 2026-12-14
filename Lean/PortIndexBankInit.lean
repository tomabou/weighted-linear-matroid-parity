import PortIndexBuild
/-! Convert a resident sorted array into alternating subtree/separator
slots. The initial subtrees are all physically null. -/
namespace PortIndexBankInit
open Lean.Grind PortChart ParityCode ParityMachine
set_option maxHeartbeats 1300000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

def body : List Atom := [.save 81 65,.inc 81,.get 82 80,.save 81 82,.inc 81,.inc 80]
def loop : Cmd := PortChart.loop (.le 87 80) (block body)
def last : List Atom := [.save 81 65]
def program : Cmd := loop ;;ₚ block last

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
   {sc : Scalars P} {u : Input F P} {x : Ctrl F P}

structure Wrote (x y : Ctrl F P) : Prop where
  source : y.index 80=x.index 80+1
  dest : y.index 81=x.index 81+2
  zero : y.index 65=0
  limit : y.index 87=x.index 87
  slot : y.index (x.index 81)=0
  label : y.index (x.index 81+1)=x.index (x.index 80)
  keep : ∀ i, 100≤i → i≠x.index 81 → i≠x.index 81+1 → y.index i=x.index i
  low : ∀ i, i<100 → i≠80 → i≠81 → i≠82 → y.index i=x.index i
  values : y.value=x.value
  field : y.field=x.field
  result : y.result=x.result

theorem wrote (inLo : 100≤x.index 80) (outLo : 100≤x.index 81) (z : x.index 65=0)
    (sep : x.index 80<x.index 81) :
    Wrote x (after sc x body) := by
  have a (i : Nat) (h : i<100) : i≠x.index 81 := by omega
  have b (i : Nat) (h : i<100) : i≠x.index 81+1 := by omega
  have c (i : Nat) (h : i<100) : x.index 81≠i := by omega
  have d (i : Nat) (h : i<100) : x.index 81+1≠i := by omega
  have e (i : Nat) (h : i<100) : x.index 80≠i := by omega
  have ne : x.index 80≠x.index 81 := by omega
  have n₀ : x.index 81≠x.index 81+1 := by omega
  have n₁ : x.index 81+1≠x.index 81 := by omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,rfl,rfl,rfl⟩
  all_goals try intro i i₀ i₁ i₂
  all_goals try intro i₃
  all_goals simp [body,after,act,setI,put,z,ne,n₀,n₁,
    a 80 (by decide),a 81 (by decide),a 65 (by decide),a 87 (by decide),
    b 80 (by decide),b 81 (by decide),b 65 (by decide),b 87 (by decide),
    c 80 (by decide),c 81 (by decide),c 82 (by decide),
    d 80 (by decide),d 81 (by decide),d 82 (by decide),e 81 (by decide), *]
  · have J (k : Nat) (h : k<100) : i≠k := by omega
    simp [J 80 (by decide),J 81 (by decide),J 82 (by decide), *]

theorem go {n : Nat} (inLo : 100≤x.index 80) (z : x.index 65=0)
    (sl : x.index 87=x.index 80+n) (sep : x.index 87≤x.index 81) :
    ∃ y, Runs sc u loop x y (8*n+1) ∧ y.index 81=x.index 81+2*n ∧ y.index 65=0 ∧
      (∀ i<n, y.index (x.index 81+2*i)=0 ∧ y.index (x.index 81+2*i+1)=x.index (x.index 80+i)) ∧
      (∀ i, 100≤i → i<x.index 81 ∨ x.index 81+2*n≤i → y.index i=x.index i) ∧
      y.value=x.value ∧ y.field=x.field ∧ y.result=x.result ∧
      (∀ i, i<100 → i≠80 → i≠81 → i≠82 → y.index i=x.index i) := by
  induction n generalizing x with
  | zero =>
    have e : test x (.le 87 80) := by simp [test,sl]
    exact ⟨x,Runs.stop sc u e (block body),by simp,z,
      fun _ h => False.elim (by omega),fun _ _ _ => rfl,rfl,rfl,rfl,fun _ _ _ _ _ => rfl⟩
  | succ n ih =>
    let a := after sc x body
    have w : Wrote x a := wrote inLo (by omega) z (by omega)
    have cont : ¬test x (.le 87 80) := by change ¬x.index 87≤x.index 80;omega
    obtain ⟨y,tail,dst,zero,slots,keep,v,f,r,low⟩ := ih (x:=a)
      (by rw [w.source];omega) w.zero (by rw [w.limit,w.source,sl];omega)
      (by rw [w.limit,w.dest];omega)
    refine ⟨y,(Runs.again cont (straight sc u x body) tail).mono (by simp [body];omega),?_,
      zero,?_,?_,v.trans w.values,f.trans w.field,r.trans w.result,
      fun i hi h1 h2 h3 => (low i hi h1 h2 h3).trans (w.low i hi h1 h2 h3)⟩
    · rw [dst,w.dest];omega
    · intro i hi
      cases i with
      | zero =>
        have f₀ := keep (x.index 81) (by omega) (.inl (by rw [w.dest];omega))
        have f₁ := keep (x.index 81+1) (by omega) (.inl (by rw [w.dest];omega))
        simp [f₀,f₁,w.slot,w.label]
      | succ j =>
        obtain ⟨p,q⟩ := slots j (by omega)
        rw [w.dest] at p q
        rw [w.source,w.keep _ (by omega) (by omega) (by omega)] at q
        refine ⟨?_,?_⟩
        · rw [show x.index 81+2*(j+1)=x.index 81+2+2*j by omega]; exact p
        · rw [show x.index 81+2*(j+1)+1=x.index 81+2+2*j+1 by omega,
            show x.index 80+(j+1)=x.index 80+1+j by omega];exact q
    · intro i lo out
      rw [keep i lo (by rw [w.dest];omega),w.keep i lo (by omega) (by omega)]

theorem runWithFrame {n : Nat} (inLo : 100≤x.index 80) (z : x.index 65=0)
    (sl : x.index 87=x.index 80+n) (sep : x.index 87≤x.index 81) :
    ∃ y, Runs sc u program x y (8*n+2) ∧
      y.index (x.index 81+2*n)=0 ∧
      (∀ i<n, y.index (x.index 81+2*i)=0 ∧ y.index (x.index 81+2*i+1)=x.index (x.index 80+i)) ∧
      (∀ i, 100≤i → i<x.index 81 ∨ x.index 81+2*n<i → y.index i=x.index i) ∧
      y.value=x.value ∧ y.field=x.field ∧ y.result=x.result ∧
      (∀ i, i<100 → i≠80 → i≠81 → i≠82 → y.index i=x.index i) := by
  obtain ⟨a,p,dst,zero,ordered,archive,value,field,result,low⟩ := go (sc:=sc) (u:=u) inLo z sl sep
  let y := after sc a last
  have eq (i : Nat) : y.index i=if i=x.index 81+2*n then 0 else a.index i := by
    simp [y,last,after,act,setI,put,dst,zero]
  refine ⟨y,p.seq (straight _ _ _ _),?_,?_,?_,value,field,result,?_⟩
  · simp [eq]
  · intro i h
    have p : x.index 81+2*i≠x.index 81+2*n := by omega
    have q : x.index 81+2*i+1≠x.index 81+2*n := by omega
    exact ⟨(eq _).trans ((ite_eq_right p).trans (ordered i h).1),
      (eq _).trans ((ite_eq_right q).trans (ordered i h).2)⟩
  · intro i hi edge
    simp [eq,show i≠x.index 81+2*n by omega,archive i hi (by omega)]
  · intro i hi a b c
    rw [eq,ite_eq_right (by omega)]
    exact low i hi a b c

theorem run {n : Nat} (inLo : 100≤x.index 80) (z : x.index 65=0)
    (sl : x.index 87=x.index 80+n) (sep : x.index 87≤x.index 81) :
    ∃ y, Runs sc u program x y (8*n+2) ∧
      y.index (x.index 81+2*n)=0 ∧
      (∀ i<n, y.index (x.index 81+2*i)=0 ∧ y.index (x.index 81+2*i+1)=x.index (x.index 80+i)) ∧
      (∀ i, 100≤i → i<x.index 81 ∨ x.index 81+2*n<i → y.index i=x.index i) ∧
      y.value=x.value ∧ y.field=x.field ∧ y.result=x.result := by
  obtain ⟨y,run,tail,arr,ar,v,f,r,_⟩ := runWithFrame (sc:=sc) (u:=u) inLo z sl sep
  exact ⟨y,run,tail,arr,ar,v,f,r⟩

#print axioms run
end PortIndexBankInit
