import WordFieldContactCopyMap
namespace WordRAM.FieldCPU.ContactSeed.CopyMap
open WordRAM Native
open WordRAM.Native.Low32 (Const)
open WordWide (lit)
open PortChart.Exit (Books)
set_option maxHeartbeats 1600000
set_option maxRecDepth 9300
set_option linter.unusedSectionVars false

def rosterKey := Expr.load .gram (lit 14) (lit 2) (.reg .inner)
def aliasVia (key : Expr) (side : Bool) :=
  Expr.add (.add (.reg .seen) (.mul (lit 2) key)) (if side then .reg .labels else .zero)
def donorVia (key : Expr) (side : Bool) :=
  Expr.load .gram (lit 2) key (if side then .reg .labels else .zero)
def scatterVia (key : Expr) (side : Bool) := Cmd.store .gram (lit 31) (lit 6) (aliasVia key side) (donorVia key side)
def scatterOne := scatterVia rosterKey
def scatterEach := Cmd.both (scatterOne false) (scatterOne true)
def scatterMap := Cmd.loop .inner (.reg .tj) scatterEach
def fullMap := Cmd.both initMap scatterMap

variable {P : Type} {b N g j k : Nat} {h z : Mem b} {ρ : Env b} {w : Books P}

theorem Keeps.source {a : Bank} {x y t : Nat} (f : Keeps h z)
    (sx : Small b x) (sy : Small b y) (ne : a≠.gram ∨ x≠31 ∨ y≠slot) :
    get z a x y t=get h a x y t := by
  apply congrArg (fun x : Word b=>x.val) (f.eq _ _ _ _ ?_)
  rwa [idx_eq sx,idx_eq sy]

def address (g k : Nat) (side : Bool) := 2*g+2*k+side.toNat

theorem writeAliasVia {key : Expr} {cost : Nat} (cfg : Const ρ) (dim : atReg ρ .terms N)
    (seen : atReg ρ .seen (2*g:Nat)) (ev : Eval h ρ key k cost) (side : Bool)
    (space : address g k side < N) (donor : (if side then (w.link k).2 else (w.link k).1) < N)
    (link : get h .gram 2 k (if side then 1 else 0)=
      ((if side then (w.link k).2 else (w.link k).1):Int)+1) :
    let a := address g k side
    let v := ((if side then (w.link k).2 else (w.link k).1):Int)+1
    Exec h ρ (scatterVia key side) (put h .gram 31 slot a v) (94+2*cost) := by
  intro a v
  let e:=ev
  have bound : 2*k≤N ∧ 2*g+2*k≤N := by unfold address at space;omega
  have one : Fits b (2*(k:Int)) := by
    rw [show (2:Int)*↑k=↑(2*k:Nat) by push_cast;ring]
    exact nat_fits (dim.small.down bound.1)
  have mulK := Eval.mul (cfg.literal 2 (by decide)) e one
  have mid : Fits b ((↑(2*g:Nat):Int)+2*(k:Int)) := by
    rw [show (↑(2*g:Nat):Int)+2*(k:Int)=↑(2*g+2*k:Nat) by push_cast;ring]
    exact nat_fits (dim.small.down bound.2)
  have sumK := Eval.add (var_read seen) mulK mid
  have fit : Fits b (a:Int) := nat_fits (dim.small.down (by omega))
  cases side
  · change get h .gram 2 k 0=v at link
    have p := Eval.load (a:=.gram) (cfg.literal (h:=h) 2 (by decide)) e zero_read
    rw [link] at p
    have eq : (↑(2*g:Nat):Int)+2*(k:Int)+0=(a:Int) := by unfold a address;push_cast;simp
    have a' := Eval.add sumK zero_read (eq.symm ▸ fit)
    change Eval h ρ (aliasVia key false) ((↑(2*g:Nat):Int)+2*(k:Int)+0) (1+(5+cost+1)+1+1+1) at a'
    rw [eq,show 1+(5+cost+1)+1+1+1=10+cost by omega] at a'
    rw [show 94+2*cost=63+13+(10+cost)+(5+cost+1+1)+1 by omega]
    exact .store (cfg.literal 31 (by decide)) (cfg.literal 6 (by decide)) a' p
  · change get h .gram 2 k 1=v at link
    have p := Eval.load (a:=.gram) (cfg.literal (h:=h) 2 (by decide)) e (var_read cfg.one)
    rw [link] at p
    have eq : (↑(2*g:Nat):Int)+2*(k:Int)+1=(a:Int) := by unfold a address;push_cast;simp
    have a' := Eval.add sumK (var_read cfg.one) (eq.symm ▸ fit)
    change Eval h ρ (aliasVia key true) ((↑(2*g:Nat):Int)+2*(k:Int)+1) (1+(5+cost+1)+1+1+1) at a'
    rw [eq,show 1+(5+cost+1)+1+1+1=10+cost by omega] at a'
    rw [show 94+2*cost=63+13+(10+cost)+(5+cost+1+1)+1 by omega]
    exact .store (cfg.literal 31 (by decide)) (cfg.literal 6 (by decide)) a' p

theorem writeAlias (cfg : Const ρ) (dim : atReg ρ .terms N)
    (seen : atReg ρ .seen (2*g:Nat)) (pos : atReg ρ .inner j)
    (key : get h .gram 14 2 j=k) (side : Bool)
    (space : address g k side < N) (donor : (if side then (w.link k).2 else (w.link k).1) < N)
    (link : get h .gram 2 k (if side then 1 else 0)=
      ((if side then (w.link k).2 else (w.link k).1):Int)+1) :
    let a := address g k side
    let v := ((if side then (w.link k).2 else (w.link k).1):Int)+1
    Exec h ρ (scatterOne side) (put h .gram 31 slot a v) 166 := by
  have e := Eval.load (a:=.gram) (cfg.literal (h:=h) 14 (by decide)) (cfg.literal 2 (by decide))
    (var_read pos)
  rw [key] at e
  exact writeAliasVia cfg dim seen e side space donor link

def prefixMap (w : Books P) (g i j : Nat) : Nat :=
  if j < 2*g then j else
  if (j/2-g) ∈ w.cs.take i then w.copied g j else 0

theorem justLeft (g k : Nat) : (address g k false)/2-g=k ∧ (address g k false)%2=0 := by
  unfold address; simp;omega
theorem justRight (g k : Nat) : (address g k true)/2-g=k ∧ (address g k true)%2=1 := by
  unfold address; simp;omega

theorem partialNext (hj : j<w.cs.length) (code : k=w.cs[j]) (a : Nat) :
    prefixMap w g (j+1) a =
      if a=address g k false then (w.link k).1
      else if a=address g k true then (w.link k).2 else prefixMap w g j a := by
  have h : w.cs.take (j+1)=w.cs.take j++[k] := by rw [List.take_succ_eq_append_getElem hj,code]
  have hh : ∀i, i∈w.cs.take (j+1) ↔ i∈w.cs.take j ∨ i=k := by
    intro d;rw [h,List.mem_append,List.mem_singleton]
  have low (a : Nat) : a<2*g ↔ a/2<g := by omega
  have left := justLeft g k
  have right := justRight g k
  by_cases al:a=address g k false
  · subst a
    have n : ¬address g k false<2*g := by unfold address; simp
    simp only [prefixMap,ite_eq_right n,left.1,hh,or_true,ite_true]
    unfold Books.copied
    rw [ite_eq_right (mt (low _).mpr n),ite_eq_left left.2,left.1]
  by_cases ar:a=address g k true
  · subst a
    have n : ¬address g k true<2*g := by unfold address; simp;omega
    simp only [prefixMap,ite_eq_right n,ite_eq_right al,right.1,hh,or_true,ite_true]
    unfold Books.copied
    rw [ite_eq_right (mt (low _).mpr n),ite_eq_right (by omega : (address g k true)%2≠0),right.1]
  rw [ite_eq_right al,ite_eq_right ar]
  by_cases obs:a<2*g
  · simp only [prefixMap,ite_eq_left obs]
  have ne : a/2-g≠k := by
    unfold address at al ar
    change a≠2*g+2*k at al
    change a≠2*g+2*k+1 at ar
    omega
  simp only [prefixMap,ite_eq_right obs,hh,ne,or_false]

structure Geometry (w : Books P) (g N : Nat) : Prop where
  first : 2*g≤N
  slots : ∀k∈w.cs,2*g+2*k+1<N
  members : ∀k∈w.cs,(w.link k).1<N ∧ (w.link k).2<N
  off : ∀k,k∉w.cs→w.link k=(0,0)

structure Roster (h : Mem b) (w : Books P) : Prop where
  keys : ∀j (hj : j<w.cs.length), get h .gram 14 2 j=w.cs[j]
  left : ∀k∈w.cs,get h .gram 2 k 0=((w.link k).1:Int)+1
  right : ∀k∈w.cs,get h .gram 2 k 1=((w.link k).2:Int)+1

theorem scatterRun (cfg : Const ρ) (dim : atReg ρ .terms N) (seen : atReg ρ .seen (2*g:Nat))
    (count : atReg ρ .tj w.cs.length) (geom : Geometry w g N) (r : Roster h w) :
    ∃z,Exec h ρ fullMap z ((4+N*82)+(4+(2*g)*84)+(4+w.cs.length*335)) ∧ Keeps h z ∧
      (∀j<N,get z .gram 31 slot j=(w.copied g j:Int)+1) := by
  obtain ⟨a,init,fr,ready⟩:=initializeRun (h:=h) cfg dim seen geom.first
  have zero (j : Nat) (hj : j<N) : get a .gram 31 slot j=(prefixMap w g 0 j:Int)+1 := by
    rw [ready _ hj]
    by_cases f:j<2*g <;> simp [prefixMap,f]
  obtain ⟨z,loop,kept,done⟩:=GaugeClass.loop (c:=332) (i:=.inner) (body:=scatterEach) (h:=a) count
    (fun i z=>Keeps h z ∧ ∀j<N,get z .gram 31 slot j=(prefixMap w g i j:Int)+1)
    ⟨fr,zero⟩ (by
    rintro i hi r₀ ⟨fr,old⟩
    let k:=w.cs[i]
    have hk:k∈w.cs := List.getElem_mem _
    let L:=address g k false
    let R:=address g k true
    have sr : R<N := geom.slots _ hk
    have sl : L<N := by change 2*g+2*k<N; change 2*g+2*k+1<N at sr;omega
    have lr : L≠R := by unfold L R address;simp
    have sz (j : Nat) (hj : j<N) := dim.small.down (show j≤N by omega)
    have c : Const (bind ρ .inner i) := ⟨cfg.one,cfg.neg,cfg.space⟩
    have pos : atReg (bind ρ .inner i) .inner i := one_bound (count.small.down (Nat.le_of_lt hi))
    have d : atReg (bind ρ .inner i) .terms N := dim
    have s : atReg (bind ρ .inner i) .seen (2*g:Nat) := seen
    have rk := cfg.space.down (show 14≤66 by decide)
    have sm2 := cfg.space.down (show 2≤66 by decide)
    have smk : Small b k := dim.small.down (show k≤N from by have := geom.slots _ hk;omega)
    have key₀ : get r₀ .gram 14 2 i=k := (fr.source rk sm2 (.inr (.inl (by decide)))).trans (r.keys _ hi)
    have link₀ : get r₀ .gram 2 k 0=((w.link k).1:Int)+1 :=
      (fr.source sm2 smk (.inr (.inl (by decide)))).trans (r.left _ hk)
    let a:=put r₀ .gram 31 slot L (((w.link k).1:Int)+1)
    let z:=put a .gram 31 slot R (((w.link k).2:Int)+1)
    have fa : Keeps r₀ a := putKeeps _ _
    have fz : Keeps a z := putKeeps _ _
    have key₁ : get a .gram 14 2 i=k := (fa.source rk sm2 (.inr (.inl (by decide)))).trans key₀
    have link₁ : get a .gram 2 k 1=((w.link k).2:Int)+1 :=
      ((fr.trans fa).source sm2 smk (.inr (.inl (by decide)))).trans (r.right _ hk)
    have v₀ : Fits b (((w.link k).1:Int)+1) := by
      rw [←Int.natCast_succ];exact nat_fits (dim.small.down (geom.members _ hk).1)
    have v₁ : Fits b (((w.link k).2:Int)+1) := by
      rw [←Int.natCast_succ];exact nat_fits (dim.small.down (geom.members _ hk).2)
    refine ⟨z,.both (writeAlias c d s pos key₀ false sl (geom.members _ hk).1 link₀)
      (writeAlias c d s pos key₁ true sr (geom.members _ hk).2 link₁),
      fr.trans (fa.trans fz),?_⟩
    intro j hj
    rw [partialNext hi (k:=k) rfl j]
    by_cases jl:j=L
    · subst j
      rw [ite_eq_left rfl]
      exact (readOther cfg (sz _ sl) lr v₁).trans (readOwn cfg (sz _ sl) v₀)
    by_cases jr:j=R
    · subst j
      rw [ite_eq_right jl,ite_eq_left rfl]
      exact readOwn cfg (sz _ sr) v₁
    rw [ite_eq_right jl,ite_eq_right jr]
    exact (readOther cfg (sz _ hj) jr v₁).trans ((readOther cfg (sz _ hj) jl v₀).trans (old _ hj)))
  refine ⟨z,.both init loop,kept,?_⟩
  intro j hj
  rw [done _ hj]
  have eq : prefixMap w g w.cs.length j=w.copied g j := by
    have gate : j<2*g↔j/2<g := by omega
    unfold prefixMap
    rw [List.take_length]
    by_cases old:j<2*g
    · rw [ite_eq_left old,Books.copied,ite_eq_left (gate.mp old)]
    rw [ite_eq_right old]
    by_cases mem:j/2-g∈w.cs
    · rw [ite_eq_left mem]
    rw [ite_eq_right mem,Books.copied,ite_eq_right (mt gate.mpr old),geom.off _ mem]
    split <;> rfl
  rw [eq]

#print axioms scatterRun
#print axioms writeAlias
end WordRAM.FieldCPU.ContactSeed.CopyMap
