import PortChartBearings

namespace PortChart.Exit.Reopen.Gauge
open Lean.Grind ParityCode ParityPrice ParityBud ParityBR ParityRoute ForestChain
  ParityShieldPort ParityConnectGate ParityPeelPass ParityLayout
  ForestLine.Executable PortChart.Street Heritage
open Spine (depths)
open PortController (grand)
open ForestLine (coeff)
open ParityPriceRead (Enc)
variable {F P : Type} [IntModule P]
  {u : Input F P} {s : Frontline F P} {w : Books P} {h : Harvest F P}
  {k i j l x y m n r : Nat} {b d : Bool} {g : Tray F}
  {routes : Nat→List Nat} {B : List Nat} {c : Wheel}


variable {z : Disc} [LE P] {sc : Scalars P}
open ParityPriceRead (Enc)
open ParityRoute (code)
open PortChartRebase (Thin)

def Identifies (sc : Scalars P) (u : Input F P) (B : List Nat) (w : Books P)
    (k : Nat) (z : Disc) (x j : Nat) (b : Bool) :=
  ∃ f,z.wheel.Trace (List.range (grand u)) (coeff B) (Ground u w k) j b f ∧
    Enc sc (H w x-start w k) (code f (List.range (grand u)))

theorem Bearings.back (v : Bearings sc u B w k z) (book : Docket w) (m : k∈w.cs)
    (use : z.wheel.use j) (fee : Charge u w k z sc j x)
    (level : depths w x=depths w (tip w k)) : Identifies sc u B w k z x j false := by
  let c := z.wheel
  let f := fun i=>c.total i - c.side j true i
  have p := v.chart.rule
  refine ⟨f,⟨use,?_,?_,by intro;contradiction,by intro;contradiction,?_⟩,?_⟩
  · intro i ne
    have e := p.sum _ use true i ne
    change c.side j true i+c.side j false i=c.total i at e
    change c.total i - c.side j true i=c.side j false i
    omega
  · intro i off
    have d : c.side j true i=0 := Classical.byContradiction
      (fun n=>off (p.digits _ use _ i n).1)
    change c.total i - c.side j true i = 0
    rw [d,Int.sub_zero]
    exact p.silent _ off
  · intro _ i t
    have d : c.side j true i=0 := p.blanks j use true i t
    change c.total i - c.side j true i = c.total i
    rw [d,Int.sub_zero]
  have a := ParityPriceRead.add sc v.total (ParityPriceRead.neg sc fee)
  have eq : H w x - start w k = -(w.p (tip w k)+w.p (tip w k)) + -(-w.p x-w.p (tip w k)) := by
    rw [←book.fromTip m]
    change w.p x-depths w x-(w.p (tip w k)-depths w (tip w k))=_
    grind only
  rw [eq,PortChartRebase.codeMinus,Int.sub_eq_add_neg]
  exact a

theorem Bearings.inward {f : Nat→Int} (v : Bearings sc u B w k z)
    (book : Docket w) (m : k∈w.cs) (use : z.wheel.use j)
    (fee : Charge u w k z sc j y)
    (ok : Good (List.range (grand u)) (coeff B) (z.wheel.Slot (Ground u w k) j) f)
    (price : Enc sc (H w x+w.p y+depths w (tip w k)) (code f (List.range (grand u)))) :
    Identifies sc u B w k z x j true := by
  let c := z.wheel
  let q := fun i=>c.side j true i+f i
  have p := v.chart.rule
  have own (i : Nat) (t : c.Slot (Ground u w k) j i) : q i=f i := by
    have d : c.side j true i=0 := p.blanks j use true i t
    exact (congrArg (fun n=>n+f i) d).trans (Int.zero_add _)
  refine ⟨q,⟨use,?_,?_,?_,?_,by intro;contradiction⟩,?_⟩
  · intro i ne
    have d : f i=0 := ok.zero (fun a=>ne a.2)
    change c.side j true i+f i=c.side j true i
    rw [d,Int.add_zero]
  · intro i off
    have d : c.side j true i=0 := Classical.byContradiction
      (fun n=>off (p.digits _ use _ i n).1)
    have e : f i=0 := ok.zero (fun a=>off a.1)
    change c.side j true i+f i=0
    rw [d,e,Int.add_zero]
  · intro _ i t nz
    rw [own _ t] at nz ⊢
    exact (ok.used _ nz).2.2
  · intro _
    obtain ⟨i,nz⟩ := ok.live
    have t := (ok.used _ nz).1
    exact ⟨i,t,by rw [own _ t];exact nz⟩
  have a := ParityPriceRead.add sc fee price
  have eq : H w x - start w k = -w.p y-w.p (tip w k)+(H w x+w.p y+depths w (tip w k)) := by
    rw [←book.fromTip m]
    change _-(w.p (tip w k)-depths w (tip w k))=_
    grind only
  rw [eq,ParityChain.code_add _ q (c.side j true) f (fun _ _=>rfl)]
  exact a

omit [IntModule P] [LE P] in
theorem groundLine (even : u.m%2=0) (m : i∈List.range (grand u)) :
    2*i∈ends (graph u) := (bothEnds (u:=u) (PortLaunch.fullPair even (List.mem_range.mp m))).1

theorem Bearings.markedAt (v : Bearings sc u B w k z)
    (book : Docket w) (m : k∈w.cs) (even : u.m%2=0)
    (d : Child w i k) (old : Local sc u B w routes i)
    (r : x∈routes i) : Identifies sc u B w k z x (2*i+1) true := by
  obtain ⟨use,loc,fee⟩ := v.marked i d
  obtain ⟨n,live,valid,price⟩ := old.node
  have o := (live x).mpr r
  have p := valid _ o
  apply v.inward book m use fee (f:=n.tag x)
  · refine ⟨p.live,?_,p.small⟩
    intro l nz
    obtain ⟨q,m,e⟩ := p.used _ nz
    exact ⟨(loc l).mpr ⟨groundLine even m,q⟩,m,e⟩
  have eq : H w x + w.p (bud w i) + depths w (tip w k)=H w x-start w i := by
    rw [←book.childDepth m d,start]
    change _ = _-(-(w.p (bud w i)-ancestorPay w i)-(ancestorPay w i+ancestorPay w i))
    grind only
  rw [eq]
  exact price x o

omit [IntModule P] [LE P] in
theorem smallCoeff (B : List Nat) : small (coeff B) := by
  intro i
  unfold coeff ParityGrowth.sign
  split <;> decide

omit [IntModule P] [LE P] in
theorem liveCoeff (B : List Nat) (i : Nat) : coeff B i≠0 := by
  unfold coeff ParityGrowth.sign
  split <;> decide

omit [IntModule P] [LE P] in
theorem realBound (even : u.m%2=0) (a : x∈ends (graph u)) : x/2<grand u := by
  rw [graph,PortController.fullLabels u even,←PortController.totalColumns u even,List.mem_range] at a
  omega

omit [IntModule P] [LE P] in
theorem division (x : Nat) (b : Bool) :
    (b=decide (x%2=0) ∧ point (x/2) (!b)=ForestLine.mate x) ∨
    (b≠decide (x%2=0) ∧ point (x/2) (!b)=x) := by
  cases b <;> by_cases e : x%2=0 <;>
    simp [point,e,ForestLine.mate] <;> omega

omit [IntModule P] [LE P] in
theorem digitWord (v : ∀ j,z.wheel.Slot (Ground u w k) (2*l) j ↔ j=l)
    (m : l<grand u) :
    Good (List.range (grand u)) (coeff B) (z.wheel.Slot (Ground u w k) (2*l))
      (ParityGrowth.digit l (coeff B l)) := by
  refine ⟨⟨l,by simpa [ParityGrowth.digit] using liveCoeff B l⟩,?_,?_⟩
  · intro i nz
    by_cases e : i=l
    · subst i
      exact ⟨(v l).mpr rfl,List.mem_range.mpr m,ite_eq_left rfl⟩
    exact False.elim (nz (ite_eq_right e))
  intro i
  unfold ParityGrowth.digit
  split
  · exact smallCoeff B l
  decide

variable [Field F] [DecidableEq F] [DecidableLE P] [DecidableEq P]
  [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]

omit [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P] in
theorem bareData (v : Vault sc u g w) (m : k∈w.cs) (even : u.m%2=0)
    (r : Heritage.Raw g w routes k x) (real : x∈ends (graph u))
    (no : ∀d,Child w d k → cabin w d x=false) : Plain u w k (x/2) := by
  have bound := realBound even real
  have pairOn : ParityCode.pair (x/2)∈graph u := PortLaunch.fullPair even bound
  have same (i : Nat) (mi : i∈w.cs) : w.sets i (2*(x/2)) = w.sets i x := by
    have z : x=2*(x/2) ∨ x=2*(x/2)+1 := by omega
    rcases z with z|z
    · exact congrArg _ z.symm
    exact (v.real _ mi _ pairOn).trans (congrArg (w.sets i) z.symm)
  refine ⟨⟨(bothEnds pairOn).1,(same _ m).trans r.2.1⟩,?_⟩
  intro d child
  rw [same _ child.key]
  exact Bool.eq_false_iff.mpr (fun inside=>Bool.false_ne_true
    ((no d child).symm.trans (cabin_iff.mpr (.inl inside))))

def Quiet (u : Input F P) (B : List Nat) (w : Books P) (k : Nat) :=
  ∀ l,Ground u w k l → ParityDefect.single B (pair l)=false

theorem Bearings.directAt (v : Bearings sc u g.B w k z)
    (book : Vault sc u g w) (m : k∈w.cs) (even : u.m%2=0)
    (idle : Quiet u g.B w k)
    (r : Heritage.Raw g w routes k x) (real : x∈ends (graph u))
    (no : ∀d,Child w d k → cabin w d x=false) :
    ∃ b,z.at u w k x (2*(x/2)) b ∧ Identifies sc u g.B w k z x (2*(x/2)) b := by
  have bound := realBound even real
  have a := Docket.vault book
  have level := a.flatDepth m r.2.1 (fun j y=>Bool.eq_false_iff.mpr (fun e=>
    Bool.false_ne_true ((no _ y).symm.trans (cabin_iff.mpr (.inl e)))))
  have f := bareData book m even r real no
  obtain ⟨use,loc,fee⟩ := v.plain _ f
  rcases division x (z.parity (x/2)) with ⟨same,eq⟩|⟨ne,eq⟩
  · refine ⟨true,?_,?_⟩
    · unfold Disc.at
      right
      refine ⟨real,no,rfl,?_⟩
      simp [same]
    rw [eq] at fee
    apply v.inward a m use fee (digitWord loc bound)
    have z := book.ordinary even bound (idle _ f.1)
    have val : H w x + w.p (ForestLine.mate x) + depths w (tip w k) =
        w.p x + w.p (ForestLine.mate x) := by
      change w.p x-depths w x+_+_ = _
      grind only
    rw [val]
    exact z
  refine ⟨false,?_,?_⟩
  · unfold Disc.at
    right
    refine ⟨real,no,rfl,?_⟩
    have z : (!z.parity (x/2))=decide (x%2=0) := by
      cases d : z.parity (x/2) <;> by_cases q : x%2=0 <;> simp_all
    simp [z]
  rw [eq] at fee
  exact v.back a m use fee level

theorem Bearings.address (v : Bearings sc u g.B w k z)
    (book : Vault sc u g w) (m : k∈w.cs) (even : u.m%2=0) (idle : Quiet u g.B w k)
    (sub : ∀ j,Child w j k → Local sc u g.B w routes j)
    (r : Heritage.Raw g w routes k x) :
    ∃ j b,z.at u w k x j b ∧ Identifies sc u g.B w k z x j b := by
  obtain ⟨j,b,face⟩ := rawFace book m r
  rcases face with ⟨i,child,rfl,side⟩|⟨real,no,_⟩
  · refine ⟨2*i+1,b,?_,?_⟩
    · unfold Disc.at
      rw [ite_eq_right (show ¬(2*i+1)%2=0 by omega)]
      exact .inl ⟨i,child,rfl,side⟩
    rcases side with ⟨rfl,on⟩|⟨rfl,rfl⟩
    · exact v.markedAt (Docket.vault book) m even child (sub i child) (r.2.2.2 _ child on)
    obtain ⟨use,_,fee⟩ := v.marked _ child
    exact v.back (Docket.vault book) m use fee ((Docket.vault book).childDepth m child)
  obtain ⟨d,t⟩ := v.directAt book m even idle r real no
  exact ⟨_,d,t⟩

theorem Bearings.registry (v : Bearings sc u g.B w k z)
    (book : Vault sc u g w) (m : k∈w.cs) (even : u.m%2=0) (idle : Quiet u g.B w k)
    (sub : ∀ j,Child w j k → Local sc u g.B w routes j) :
    z.wheel.Registry (List.range (grand u)) (coeff g.B) (Ground u w k)
      sc (Heritage.Raw g w routes k) (fun i=>H w i-start w k) (z.at u w k) := by
  refine ⟨v.chart,?_,?_⟩
  · intro x r
    obtain ⟨j,b,d,f,p,q⟩ := v.address book m even idle sub r
    exact ⟨j,b,f,d,p,q⟩
  intro x y rx ry j b fx fy eq
  change (H w x).aux-(start w k).aux=(H w y).aux-(start w k).aux at eq
  exact sameFace sub rx ry fx fy (by grind only)

#print axioms Bearings.back
#print axioms Bearings.inward
#print axioms groundLine
#print axioms Bearings.markedAt
#print axioms smallCoeff
#print axioms liveCoeff
#print axioms realBound
#print axioms division
#print axioms digitWord
#print axioms bareData
#print axioms Bearings.directAt
#print axioms Bearings.address
#print axioms Bearings.registry
end PortChart.Exit.Reopen.Gauge
