import PortSignedCapLoad

namespace PortSignedCap
open Lean.Grind ParityPrice ParityCode ParityMachine
open PortChart hiding key choose
open PortChart.Exit (Books Network Ports velocity)
open ForestLine.Executable (Desk)
open PortDeadlineMerge (key cell)
open PortChart.PriceBank (regs ptrs)
open ParityGuard (Role move)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6000000
set_option maxRecDepth 6500

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] [OrderedAdd P] {sc : Scalars P} {u : Input F P}
  {x y : Ctrl F P} {w : Books P} {a : Desk F P} {mark : Nat→Option Nat} {δ : Lex P} {k : Nat}

def shift (r : Role) (q δ : Lex P) : Lex P :=
  match r with
  | .plus=>q-δ
  | .minus=>q+δ
  | .idle=>q

theorem shift_eq (r : Role) (q δ : Lex P) : q+move r 0 δ=shift r q δ := by
  cases r <;> simp [shift,move] <;> grind

theorem chargeMotion (h : Network u a mark w) (p : Ports a mark w) (m : k∈w.cs) :
    ∃ d,mark (a.s.g.block (w.link k).1)=some d ∧
      (w.tick a mark δ).q k=
        (if d=(w.link k).1 ∨ d=(w.link k).2 then shift (a.s.g.role d) (w.q k) δ else w.q k) := by
  obtain ⟨d,d'⟩ := p.cover _ m
  have d'' : mark (a.s.g.block (w.link k).2)=some d := by rw [←h.inner k m,d']
  have ne : (w.link k).1≠(w.link k).2 :=
    fun eq => (h.own k m k m).mpr rfl (congrArg _ eq)
  refine ⟨d,d',?_⟩
  change w.q k + (velocity a mark δ (w.link k).1+velocity a mark δ (w.link k).2)=_
  unfold velocity
  simp only [d',d'']
  by_cases dl : d=(w.link k).1
  · have dr : d≠(w.link k).2 := fun eq=>ne (dl.symm.trans eq)
    rw [ite_eq_left dl.symm,ite_eq_right (Ne.symm dr),ite_eq_left (.inl dl)]
    rw [←shift_eq]
    grind
  by_cases dr : d=(w.link k).2
  · rw [ite_eq_right (Ne.symm dl),ite_eq_left dr.symm,ite_eq_left (.inr dr)]
    rw [←shift_eq]
    grind
  rw [ite_eq_right (Ne.symm dl),ite_eq_right (Ne.symm dr),ite_eq_right (fun h=>h.elim dl dr)]
  grind

#print axioms chargeMotion

def moveCharge (falling : Bool) : Cmd :=
  block ([.mov 79 76,.inc 79] ++
    (if falling then PortChart.PriceBank.sub else PortChart.PriceBank.add)
      (ptrs 76 79) (ptrs 76 79) (regs 10))

def adjust : Cmd :=
  eqWord 81 82 (moveCharge true) (eqWord 81 77 (moveCharge false) PortChart.skip)
def renewCard : Cmd := block load ;;ₚ
  eqWord 78 79 adjust (eqWord 78 80 adjust PortChart.skip)

def update (x : Ctrl F P) (a : Nat) (q : Lex P) :=
  setV (setV x a q.main) (a+1) q.aux

def equalOrNil (x : Ctrl F P) :=
  if x.index (markPtr x)=1 then Role.plus else if x.index (markPtr x)=0 then .minus else .idle

def adjusted (x : Ctrl F P) : Lex P :=
  if (markPtr x=edge₁ x ∨ markPtr x=edge₂ x) then
    shift (equalOrNil x) (key x (charge x)) (key x 10)
  else key x (charge x)

theorem moveChargeRun (op : Bool) (hi : 100≤x.index 76) :
    ∃ y,Runs sc u (moveCharge op) x y 4 ∧
      y=(setI (update x (x.index 76)
        (if op then key x (x.index 76)-key x 10 else key x (x.index 76)+key x 10))
        79 (x.index 76+1)) := by
  have away : (11:Nat)≠x.index 76 := by omega
  have reduce : put (put x.index 79 (x.index 76)) 79 (x.index 76+1)=put x.index 79 (x.index 76+1) := by
    funext j
    by_cases h : j=79 <;> simp [put,h]
  cases op <;>
    refine ⟨_,straight sc u x _,?_⟩
  all_goals
    simp [moveCharge,after,act,setI,setV,put,PortChart.PriceBank.sub,PortChart.PriceBank.add,
      ptrs,regs,Adr.atReg,key,update,away,reduce]
  all_goals try rfl

#print axioms moveChargeRun

structure Renewed (x y : Ctrl F P) (p : Nat) (q : Lex P) : Prop where
  charge : key y p=q
  val : ∀ j,j≠p→j≠p+1→y.value j=x.value j
  idx : ∀ j,j<75 ∨ 82<j→y.index j=x.index j
  field : y.field=x.field
  result : y.result=x.result

theorem moved (b : Bool) (hi : 100≤x.index 76) :
    ∃ y,Runs sc u (moveCharge b) x y 4 ∧ Renewed x y (x.index 76)
      (if b then key x (x.index 76)-key x 10 else key x (x.index 76)+key x 10) := by
  obtain ⟨y,c,rfl⟩ := moveChargeRun (sc:=sc) (u:=u) b hi
  refine ⟨_,c,?_,?_,?_,rfl,rfl⟩
  · simp [key,update,setI,setV,put]
  · intro j h g
    simp [update,setI,setV,put,h,g]
  · intro j g
    have dj : j≠79 := by omega
    simp [update,setI,setV,put,dj]

theorem adjustRun (x : Ctrl F P) (hi : 100≤x.index 76) (one : x.index 82=1) (zero : x.index 77=0) :
    ∃ y,Runs sc u adjust x y 10 ∧ Renewed x y (x.index 76)
      (shift (if x.index 81=1 then .plus else if x.index 81=0 then .minus else .idle)
        (key x (x.index 76)) (key x 10)) := by
  by_cases a : x.index 81=1
  · have h : x.index 81=x.index 82 := a.trans one.symm
    obtain ⟨y,s,r⟩ := moved (sc:=sc) (u:=u) (x:=x) true hi
    refine ⟨y,(eqHit (no:=eqWord 81 77 (moveCharge false) PortChart.skip) h s).mono (by decide),?_⟩
    simpa [a,shift] using r
  have ne : x.index 81≠x.index 82 := by rwa [one]
  by_cases t : x.index 81=0
  · have h : x.index 81=x.index 77 := t.trans zero.symm
    obtain ⟨y,s,r⟩ := moved (sc:=sc) (u:=u) (x:=x) false hi
    refine ⟨y,eqMiss (yes:=moveCharge true) ne (eqHit (no:=PortChart.skip) h s),?_⟩
    simpa [a,t,shift] using r
  have nz : x.index 81≠x.index 77 := by rwa [zero]
  have s := eqMiss (yes:=moveCharge true) ne
    (eqMiss (yes:=moveCharge false) nz (Runs.skip sc u x))
  refine ⟨x,s.mono (by decide),?_⟩
  rw [ite_eq_right a,ite_eq_right t]
  exact ⟨rfl,fun _ _ _=>rfl,fun _ _=>rfl,rfl,rfl⟩

theorem renewCardRun (rec : 100≤x.index 86)
    (mk : 100≤x.index (x.index 86+1)) (pt : markPtr x<75 ∨ 82<markPtr x)
    (hi : 100≤charge x) :
    ∃ y,Runs sc u renewCard x y 28 ∧ Renewed x y (charge x) (adjusted x) := by
  let v := after sc x load
  have h : CardLoaded x v := loadedCard rec mk pt
  have ctl : 100≤v.index 76 := h.charge.symm ▸ hi
  obtain ⟨z,mv,ledger⟩ := adjustRun (sc:=sc) (u:=u) v ctl h.plus h.zero
  have L : v.index 78=v.index 79 ↔ markPtr x=edge₁ x := by rw [h.markRead,h.edge₁]
  have U : v.index 78=v.index 80 ↔ markPtr x=edge₂ x := by rw [h.markRead,h.edge₂]
  have active (yes : markPtr x=edge₁ x ∨ markPtr x=edge₂ x) :
      Renewed x z (charge x) (adjusted x) := by
    have r := ledger.charge
    change key z (v.index 76)=_ at r
    simp only [h.charge,h.role,key,h.value] at r
    refine ⟨?_,fun j l t => (ledger.val j (h.charge.symm ▸ l) (by rw [h.charge];exact t)).trans
      (congrFun h.value j),fun j p=>(ledger.idx j p).trans (h.keep j p),
      ledger.field.trans h.field,ledger.result.trans h.result⟩
    simpa [adjusted,yes,equalOrNil,key] using r
  by_cases hl : markPtr x=edge₁ x
  · have code := eqHit (no:=eqWord 78 80 adjust PortChart.skip) (L.mpr hl) mv
    exact ⟨z,((straight sc u x load).seq code).mono (by decide),active (.inl hl)⟩
  have mx : v.index 78≠v.index 79 := fun l=>hl (L.mp l)
  by_cases hr : markPtr x=edge₂ x
  · have code := eqMiss (yes:=adjust) mx (eqHit (no:=PortChart.skip) (U.mpr hr) mv)
    exact ⟨z,(straight sc u x load).seq code,active (.inr hr)⟩
  have nx : v.index 78≠v.index 80 := fun l=>hr (U.mp l)
  have code := eqMiss (yes:=adjust) mx (eqMiss (yes:=adjust) nx (Runs.skip sc u v))
  refine ⟨v,((straight sc u x load).seq code).mono (by decide),?_,?_,?_,?_,?_⟩
  · simp [adjusted,hl,hr,key,h.value]
  · intro j _ _
    exact congrFun h.value j
  · exact h.keep
  · exact h.field
  · exact h.result

#print axioms renewCardRun

theorem readRole (r : Role) :
    (if PortClockShift.code r=1 then .plus else if PortClockShift.code r=0 then .minus else Role.idle)=r := by
  cases r <;> decide

theorem Card.renew (n R p q : Nat) (h : Card x w a mark n R p q k)
    (pc : x.index 86=p) (hi : 100≤q) (old : key x q=w.q k) (amount : key x 10=δ)
    (role : PortRole.Words n R x a) (net : Network u a mark w) (ports : Ports a mark w)
    (mem : k∈w.cs) :
    ∃ y,Runs sc u renewCard x y 28 ∧ Renewed x y q ((w.tick a mark δ).q k) := by
  have A : 100≤x.index 86 := pc.symm ▸ h.low
  have B : 100≤x.index (x.index 86+1) := by rw [pc];exact h.markCell
  obtain ⟨d,M,U⟩ := chargeMotion (δ:=δ) net ports mem
  have D : markPtr x=roleAt n R d := by unfold markPtr;rw [pc,h.marked,M];rfl
  have L : edge₁ x=roleAt n R (w.link k).1 := by unfold edge₁;rw [pc,h.left]
  have E : edge₂ x=roleAt n R (w.link k).2 := by unfold edge₂;rw [pc,h.right]
  have PT : markPtr x<75 ∨ 82<markPtr x := by
    have gap := h.gap
    rw [D]
    unfold roleAt
    omega
  have Q : charge x=q := by unfold charge;rw [pc,h.price]
  have PP : 100≤charge x := Q.symm ▸ hi
  have DR : a.s.g.role d=equalOrNil x := by
    unfold equalOrNil
    have word : x.index (roleAt n R d) = PortClockShift.code (a.s.g.role d) :=
      role d (net.marks _ _ M).1
    rw [D,word,readRole]
  have eq : adjusted x=(w.tick a mark δ).q k := by
    rw [U]
    simp [adjusted,D,L,E,Q,old,amount,←DR,roleAt]
  obtain ⟨y,s,r⟩ := renewCardRun (sc:=sc) (u:=u) A B PT PP
  exact ⟨y,s,Q ▸ eq ▸ r⟩

#print axioms Card.renew
end PortSignedCap
