import PortPivotGoal

/-! A digit-independent semantic witness for the first native pivot.
The gate and earlier geometric-tag steps are not premises of minimum-minor
selection on the populated field matrix. -/
namespace WordBootPivotStart
open Lean.Grind ParityCode ParityMachine ParityRectRun PortPivot
open PortController (span Written grand)
open ParityPriceDigits (count)
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {u : Input F P} {sc : Scalars P} {x y : Ctrl F P}
variable (tail : Program)
theorem initialise (ep : x.pc=192)
    (height : x.index 0=u.m) (width : x.index 1=u.g)
    (zero : x.index 2=0) (bound : x.index 4=count u)
    (base : x.index 6=floor u) :
    ∃ y, Segment (live tail sc u) x y 11 ∧ Before u x y 0 := by
  let r1 := idx x 193 20 (x.index 6+1)
  let r2 := idx r1 194 21 (x.index 6+2)
  let r3 := idx r2 195 22 (x.index 6+3)
  let r4 := idx r3 196 23 (x.index 6+4)
  let r5 := idx r4 197 24 (x.index 6+5)
  let r6 := idx r5 198 25 0
  let r7 := idx r6 199 26 0
  let r8 := idx r7 200 27 1
  let r9 := idx r8 201 28 16
  let r10 := idx r9 202 29 0
  let r11 := idx r10 203 30 (x.index 4)
  have h1 : live tail sc u x = .step r1 := by
    rw [pc tail sc (n:=0) ep]
    change Op.step (idx x (x.pc+1) 20 (x.index 6+1)) = _
    rw [ep]
  have h2 : live tail sc u r1 = .step r2 := by rw [pc tail sc (n:=1) (y:=r1) rfl]; rfl
  have h3 : live tail sc u r2 = .step r3 := by rw [pc tail sc (n:=2) (y:=r2) rfl]; rfl
  have h4 : live tail sc u r3 = .step r4 := by rw [pc tail sc (n:=3) (y:=r3) rfl]; rfl
  have h5 : live tail sc u r4 = .step r5 := by rw [pc tail sc (n:=4) (y:=r4) rfl]; rfl
  have h6 : live tail sc u r5 = .step r6 := by rw [pc tail sc (n:=5) (y:=r5) rfl]; rfl
  have h7 : live tail sc u r6 = .step r7 := by rw [pc tail sc (n:=6) (y:=r6) rfl]; rfl
  have h8 : live tail sc u r7 = .step r8 := by rw [pc tail sc (n:=7) (y:=r7) rfl]; rfl
  have h9 : live tail sc u r8 = .step r9 := by rw [pc tail sc (n:=8) (y:=r8) rfl]; rfl
  have h10 : live tail sc u r9 = .step r10 := by rw [pc tail sc (n:=9) (y:=r9) rfl]; rfl
  have h11 : live tail sc u r10 = .step r11 := by rw [pc tail sc (n:=10) (y:=r10) rfl]; rfl
  have h : Protect u x r5 := by
    refine ⟨?_,rfl,fun _ _ => rfl,rfl,height,width,zero,bound,
      base,?_,?_,?_,?_,?_⟩
    · intro k hk
      simp only [r5,r4,r3,r2,r1,idx,ParityMachine.put,
        ite_eq_right (show k≠24 by omega),ite_eq_right (show k≠23 by omega),ite_eq_right (show k≠22 by omega),
        ite_eq_right (show k≠21 by omega),ite_eq_right (show k≠20 by omega)]
    · exact congrArg (·+1) base
    · exact congrArg (·+2) base
    · exact congrArg (·+3) base
    · exact congrArg (·+4) base
    · exact congrArg (·+5) base
  have p6 : Protect u x r6 := h.edit (by decide)
  have p7 : Protect u x r7 := p6.edit (by decide)
  have p8 : Protect u x r8 := p7.edit (by decide)
  have p9 : Protect u x r9 := p8.edit (by decide)
  have p10 : Protect u x r10 := p9.edit (by decide)
  have p11 : Protect u x r11 := p10.edit (by decide)
  exact ⟨_,.go h1 (.go h2 (.go h3 (.go h4 (.go h5 (.go h6 (.go h7 (.go h8 (.go h9 (.go h10 (.go h11 (.stay _))))))))))),rfl,
    ⟨p11,rfl,rfl,rfl,rfl,by change 0=2*(0-u.g);omega⟩,.inl ⟨bound,fun _ h => by omega⟩⟩

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem winner (ep : x.pc=192) (height : x.index 0=u.m) (width : x.index 1=u.g)
    (zero : x.index 2=0) (bound : x.index 4=count u)
    (base : x.index 6=floor u) (data : PortController.Fill u x.field u.m 0)
    (p : Written sc u x (grand u)) (legal : u.Legal) (even : u.m%2=0) :
    ∃ z t, Segment (live [] sc u) x z t ∧ t≤59*u.m*u.n ∧
      z.pc=257 ∧ Winner u x (record z) ∧
      z.value=x.value ∧ z.field=x.field ∧ z.result=x.result ∧ ∀ i<20,z.index i=x.index i := by
  obtain ⟨a,v,ha⟩ := initialise (sc:=sc) [] ep height width zero bound base
  obtain ⟨y,t,w,ht,hy⟩ := sweep [] sc ha p (count u) (Nat.zero_add _)
  obtain ⟨z,r,hz,c⟩ := PortPivot.clean [] sc hy
  have fields : z.field = x.field := c.restored data
    (by have := legal.1;unfold span;omega)
  have k := c.keep
  have old : Queue u x z (count u) :=
    hy.old.same (by rw [record,record,c.index]) (congrFun c.index _)
  exact ⟨z,_,PortController.join v (PortController.join w r),
    by have := budget legal.1 legal.2.1 even ht;omega,hz,old.win legal.1 even,
    k.vals,fields,k.result,k.saved⟩

#print axioms winner
end WordBootPivotStart
