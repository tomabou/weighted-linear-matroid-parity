import PortDeadlinePack
/-! Stream a pair of consecutive records sharing one parent. A complete
heap writes its root record separately, then pairs of sibling records.
The parent-descriptor word advances by four after each pair. -/
namespace PortDeadlinePairs
open Lean.Grind PortChart PortDeadlinePack ParityCode ParityMachine
open PortDeadlineWalk (Job words)
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false

def hop : List Atom := [.inc 64,.inc 64,.inc 64,.inc 64]
def pair : Cmd := PortDeadlinePack.program ;;ₚ PortDeadlinePack.program ;;ₚ block hop
def loop : Cmd := PortChart.loop (.le 66 60) pair

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {x : Ctrl F P}

theorem jumped :
    let z := after sc x hop
    z.index 64=x.index 64+4 ∧ (∀ i, i≠64 → z.index i=x.index i) ∧
      z.value=x.value ∧ z.field=x.field ∧ z.result=x.result := by
  have k (n : Nat) : n+1+1+1+1=n+4 := by omega
  refine ⟨?_,?_,rfl,rfl,rfl⟩
  · simp [hop,after,act,setI,put,k]
  · intro i hi; simp [hop,after,act,setI,put,hi]

structure PairDone (x y : Ctrl F P) : Prop where
  first : words y (x.index 60)=⟨x.index 61,x.index 62,x.index 63,x.index 64⟩
  second : words y (x.index 60+4)=⟨x.index 61+1,x.index 62+2,x.index 63+2,x.index 64⟩
  tail : y.index 60=x.index 60+8
  dst : y.index 61=x.index 61+2
  left : y.index 62=x.index 62+4
  right : y.index 63=x.index 63+4
  up : y.index 64=x.index 64+4
  end' : y.index 66=x.index 66
  keep : ∀ i, 100≤i → (i<x.index 60 ∨ x.index 60+8≤i) → y.index i=x.index i
  scratch : ∀ i, 70≤i → i<100 → y.index i=x.index i
  val : y.value=x.value
  field : y.field=x.field
  result : y.result=x.result

theorem pairComplete (lo : 100≤x.index 60) :
    ∃ y, Runs sc u pair x y 38 ∧ PairDone x y ∧ (∀ i, i<60 → y.index i=x.index i) := by
  obtain ⟨a,ha,r1,d1,p1,l1,b1,t1,e1,k1,v1,f1,z1,s1⟩ :=
    packed (sc:=sc) (u:=u) lo
  obtain ⟨b,hb,r2,d2,p2,l2,b2,t2,e2,k2,v2,f2,z2,s2⟩ :=
    packed (sc:=sc) (u:=u) (x:=a) (by omega)
  let y := after sc b hop
  obtain ⟨t3,k3,v3,f3,z3⟩ := jumped (sc:=sc) (x:=b)
  have swap (n : Nat) (hi : 100≤n) : y.index n=b.index n := k3 n (by omega)
  have word (n : Nat) (hi : 100≤n) : words y n=words b n := by
    unfold words
    rw [swap n hi,swap (n+1) (by omega),swap (n+2) (by omega),swap (n+3) (by omega)]
  refine ⟨y,ha.seq (hb.seq (straight _ _ _ _)),
    ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,v3.trans (v2.trans v1),f3.trans (f2.trans f1),z3.trans (z2.trans z1)⟩,?_⟩
  · rw [word _ lo]
    unfold words at r1 ⊢
    rw [k2 _ lo (Or.inl (by omega)),
      k2 _ (by omega : 100≤x.index 60+1) (Or.inl (by omega)),
      k2 _ (by omega : 100≤x.index 60+2) (Or.inl (by omega)),
      k2 _ (by omega : 100≤x.index 60+3) (Or.inl (by omega))]
    exact r1
  · rw [word _ (by omega),←d1,r2,p1,l1,b1,t1]
  · rw [k3 _ (by decide),d2,d1 ] <;> omega
  · rw [k3 _ (by decide),p2,p1 ] <;> omega
  · rw [k3 _ (by decide),l2,l1 ] <;> omega
  · rw [k3 _ (by decide),b2,b1 ] <;> omega
  · rw [t3,t2,t1]
  · rw [k3 _ (by decide),e2,e1]
  · intro i hi room
    rw [swap _ hi,k2 _ hi (by omega),k1 _ hi (by omega)]
  · intro i low high
    exact (k3 i (by omega)).trans ((s2 i (.inr (by omega))).trans (s1 i (.inr (by omega))))

  · intro i lt
    exact (k3 i (by omega)).trans ((s2 i (.inl lt)).trans (s1 i (.inl lt)))

theorem pairRun (lo : 100≤x.index 60) :
    ∃ y, Runs sc u pair x y 38 ∧ PairDone x y := by
  obtain ⟨y,r,h,_⟩ := pairComplete (sc:=sc) (u:=u) lo
  exact ⟨y,r,h⟩

/-- After writing g blocks of two records, every descriptor in the run
has exactly its stamped addresses, and all disjoint memory is preserved. -/
theorem loopsComplete {g : Nat} (lo : 100≤x.index 60) (ending : x.index 66=x.index 60+8*g) :
    ∃ y, Runs sc u loop x y (40*g+1) ∧ y.index 60=x.index 66 ∧
      (∀ (q i : Nat), q<g → i<2 →
        words y (x.index 60+8*q+4*i) =
          ⟨x.index 61+2*q+i,x.index 62+4*q+2*i,x.index 63+4*q+2*i,x.index 64+4*q⟩) ∧
      (∀ i, 100≤i → (i<x.index 60 ∨ x.index 66≤i) → y.index i=x.index i) ∧
      y.value=x.value ∧ y.field=x.field ∧ y.result=x.result ∧
      (∀ i, 70≤i → i<100 → y.index i=x.index i) ∧ (∀ i, i<60 → y.index i=x.index i) := by
  induction g generalizing x with
  | zero =>
    refine ⟨x,Runs.stop _ _ (d:=.le 66 60) (by simp [test,ending]) pair,?_,?_,?_,rfl,rfl,rfl,fun _ _ _ => rfl,fun _ _ => rfl⟩
    · omega
    · intro q i hq _; omega
    · intros; rfl
  | succ g ih =>
    obtain ⟨a,ha,s,pre⟩ := pairComplete (sc:=sc) (u:=u) lo
    have cont : ¬test x (.le 66 60) := by change ¬x.index 66≤x.index 60; omega
    have low : 100≤a.index 60 := by rw [s.tail ] <;> omega
    have stop : a.index 66=a.index 60+8*g := by rw [s.end',s.tail,ending ] <;> omega
    obtain ⟨y,ry,dy,records,keep,val,field,res,scratch,prefixKeep⟩ := ih low stop
    refine ⟨y,(Runs.again cont ha ry).mono (by omega),dy.trans s.end',
      ?_,?_,val.trans s.val,field.trans s.field,res.trans s.result,
      (fun i lo high => (scratch i lo high).trans (s.scratch i lo high)),
      fun i small => (prefixKeep i small).trans (pre i small)⟩
    · intro q i bound small
      cases q with
      | zero =>
        have stable (k : Nat) (hk : k<8) : y.index (x.index 60+k)=a.index (x.index 60+k) := by
          apply keep _ (by omega)
          exact Or.inl (by rw [s.tail ] <;> omega)
        have inword (k : Nat) (hk : k≤4) :
            words y (x.index 60+k)=words a (x.index 60+k) := by
          unfold words
          have e₁ : x.index 60+k+1=x.index 60+(k+1) := by omega
          have e₂ : x.index 60+k+2=x.index 60+(k+2) := by omega
          have e₃ : x.index 60+k+3=x.index 60+(k+3) := by omega
          rw [stable _ (by omega),e₁,e₂,e₃,stable _ (by omega),stable _ (by omega),stable _ (by omega)]
        have i0 : i=0 ∨ i=1 := by omega
        rcases i0 with rfl | rfl
        · simpa using ((by simpa using inword 0 (by decide)) :
            words y (x.index 60)=words a (x.index 60)).trans s.first
        · simpa using (inword 4 (by decide)).trans s.second
      | succ q =>
        have e := records q i (by omega) small
        rw [s.tail,s.dst,s.left,s.right,s.up] at e
        have pos : x.index 60+8+8*q+4*i=x.index 60+8*(q+1)+4*i := by omega
        rw [pos] at e
        rw [e]
        congr 1 <;> omega
    · intro i high out
      rw [keep i high (by rw [s.end',s.tail];omega),s.keep i high (by omega)]

theorem loopsWithFrame {g : Nat} (lo : 100≤x.index 60) (ending : x.index 66=x.index 60+8*g) :
    ∃ y, Runs sc u loop x y (40*g+1) ∧ y.index 60=x.index 66 ∧
      (∀ (q i : Nat), q<g → i<2 →
        words y (x.index 60+8*q+4*i) =
          ⟨x.index 61+2*q+i,x.index 62+4*q+2*i,x.index 63+4*q+2*i,x.index 64+4*q⟩) ∧
      (∀ i, 100≤i → (i<x.index 60 ∨ x.index 66≤i) → y.index i=x.index i) ∧
      y.value=x.value ∧ y.field=x.field ∧ y.result=x.result ∧
      (∀ i, 70≤i → i<100 → y.index i=x.index i) := by
  obtain ⟨y,r,pc,ws,ar,v,f,a,work,_⟩ := loopsComplete (sc:=sc) (u:=u) lo ending
  exact ⟨y,r,pc,ws,ar,v,f,a,work⟩

theorem loops {g : Nat} (lo : 100≤x.index 60) (ending : x.index 66=x.index 60+8*g) :
    ∃ y, Runs sc u loop x y (40*g+1) ∧ y.index 60=x.index 66 ∧
      (∀ (q i : Nat), q<g → i<2 →
        words y (x.index 60+8*q+4*i) =
          ⟨x.index 61+2*q+i,x.index 62+4*q+2*i,x.index 63+4*q+2*i,x.index 64+4*q⟩) ∧
      (∀ i, 100≤i → (i<x.index 60 ∨ x.index 66≤i) → y.index i=x.index i) ∧
      y.value=x.value ∧ y.field=x.field ∧ y.result=x.result := by
  obtain ⟨y,r,pc,ws,ar,v,f,a,_⟩ := loopsWithFrame (sc:=sc) (u:=u) lo ending
  exact ⟨y,r,pc,ws,ar,v,f,a⟩

#print axioms pairComplete
#print axioms loopsComplete
#print axioms loopsWithFrame
#print axioms pairRun
#print axioms loops
end PortDeadlinePairs
