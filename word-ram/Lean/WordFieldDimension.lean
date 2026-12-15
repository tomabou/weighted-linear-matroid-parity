import WordFieldSeal
/-! Two dimensions at D+63N. Derive both from N and the initial first
missing slot. In particular, the pre-pivot input registers need not be
kept across field initialization. -/
namespace WordRAM.FieldCPU.Seal
open Lean.Grind StencilCode
open RollCode (Tape setI)
open PortBill (physical)
open ParityPriceDigits (count)
open StencilPort (header)
open StencilStartup (directory)
set_option maxHeartbeats 1050000
set_option maxRecDepth 7200
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {X Y Z : Tape F} {d p n k m N i j D a : Nat} {T : TensorBlocks.Table}
  {u : ParityCode.Input F P}


def slot (D N : Nat) := D+63*N

def kept (D N : Nat) (u : ParityCode.Input F P) (X : Tape F) :=
  X.ix (slot D N)=u.g ∧ X.ix (slot D N+1)=count u

def head (h : Nat) : List Atom :=
  [.set 10 (h+8),.set 11 (h+10),.mov 15 4]

def tail : List Atom :=
  [.save 10 13,.inc 10,.save 10 17,.mov 4 15]

def save (T : TensorBlocks.Table) :=
  let h:=header T
  block (head h) ;;ₜ .part (RollTally.tally 10 h 66) ;;ₜ
    .part (RollTally.tally 11 h 14) ;;ₜ divide h 12 13 128 ;;ₜ
    read h ;;ₜ .part (RollTally.tally 12 13 4) ;;ₜ divide 12 16 17 6 ;;ₜ block tail

theorem tally (x : X.ix i=n) (d k : Nat) (hd : d≠4) (hi : i≠4) (off : i≠d) :
    ∃ Y, Runs (.part (RollTally.tally d i k)) X Y (n*(k+3)+2) ∧
       RollTally.Tallying X d k n Y := by
  obtain ⟨Y,r,q⟩:=RollTally.run X hd hi off k
  rw [x] at r q
  exact ⟨Y,part r,q⟩

def fee (n : Nat) := 90*(physical n)+30

def Frame (D N : Nat) (X Y : Tape F) :=
  Y.mem=X.mem ∧ ∀ j,(j<10 ∨ 17<j) → j≠slot D N → j≠slot D N+1 → Y.ix j=X.ix j

theorem saveRun (legal : u.Legal) (even : u.m%2=0) (seed : X.ix (header T)=physical u.n)
    (l : labels (directory T u.n) (physical u.n) (PortController.span u) X) :
    ∃ Y, Runs (save T) X Y (fee u.n) ∧ Frame (directory T u.n) (physical u.n) X Y ∧
      kept (directory T u.n) (physical u.n) u Y := by
  let h:=header T
  let N:=physical u.n
  let D:=directory T u.n
  have hi : 22≤h:=by unfold h header;omega
  have pos : 22≤D := by change 22≤h+8+3*N;omega
  have high : 22≤slot D N:=by unfold slot;omega
  let M:=after X (head h)
  have mh : M.ix h=N := by
    apply Eq.trans _ seed
    change M.ix h=X.ix h
    simp only [M,head,after,act,setI,ParityMachine.put];grind only
  obtain ⟨A,ra,a⟩:=tally mh 10 66 (by decide) (by omega) (by omega)
  have ah : A.ix h=N:=(a.fixed _ (by omega) (by omega)).trans mh
  obtain ⟨B,rb,b⟩:=tally ah 11 14 (by decide) (by omega) (by omega)
  have bh : B.ix h=u.g*128:=by
    rw [b.fixed _ (by omega) (by omega),ah]
    unfold N physical ParityCode.Input.n;omega
  obtain ⟨C,rc,c⟩:=quotient (i:=12) (j:=13) bh (by decide) (by omega) (by omega) (by decide)
  have ch : C.ix h=N:=(c.frame _ (by omega) (by omega)).trans
     ((b.fixed _ (by omega) (by omega)).trans ah)
  have loc : C.ix 11=marker D N 0:=by
    rw [c.frame _ (by decide) (by decide),b.acc,a.fixed _ (by decide) (by decide)]
    change h+10+N*14=(h+8+3*N)+11*N+3*0+2
    omega
  have fixed (j : Nat) (hj : 22≤j) : C.ix j=X.ix j:=by
    rw [c.frame _ (by omega) (by omega),b.fixed _ (by omega) (by omega),
      a.fixed _ (by omega) (by omega)]
    simp only [M,head,after,act,setI,ParityMachine.put];grind only
  have lc : labels D N (PortController.span u) C := by
    constructor
    · intro i lt;rw [fixed _ (by unfold marker;omega)];exact l.1 _ lt
    rw [fixed _ (by unfold marker;omega)];exact l.2
  obtain ⟨E,re,e⟩:=active ch hi loc lc pos
  have eg:= (e.frame 13 (by decide) (by decide) (by decide)).trans c.value
  obtain ⟨G,rg,g⟩:=tally eg 12 4 (by decide) (by decide) (by decide)
  have gc : G.ix 12=count u*6:=by
    rw [g.acc,e.value];unfold count PortController.span ParityCode.Input.n;omega
  obtain ⟨W,rw',w⟩:=quotient (i:=16) (j:=17) gc (by decide) (by decide) (by decide) (by decide)
  have wf (j : Nat) (off : j≠4 ∧ j≠11 ∧ j≠12 ∧ j≠14 ∧ j≠16 ∧ j≠17) :
      W.ix j=C.ix j:=by
    rw [w.frame _ (by omega) (by omega),g.fixed _ (by omega) (by omega),
      e.frame _ (by omega) (by omega) (by omega)]
  have address : W.ix 10=slot D N:=by
    rw [wf _ (by decide),c.frame _ (by decide) (by decide),
      b.fixed _ (by decide) (by decide),a.acc]
    change h+8+N*66=h+8+3*N+63*N;omega
  have pairs : W.ix 13=u.g := (wf _ (by decide)).trans c.value
  have restore : W.ix 15=X.ix 4:=by
    rw [wf _ (by decide),c.frame _ (by decide) (by decide),
      b.fixed _ (by decide) (by decide),a.fixed _ (by decide) (by decide)]
    rfl
  have frame (j : Nat) (off : j<10 ∨ 17<j) (ne : j≠4) : W.ix j=X.ix j:=by
    rw [wf _ (by omega),c.frame _ (by omega) (by omega),
      b.fixed _ (by omega) (by omega),a.fixed _ (by omega) (by omega)]
    simp only [M,head,after,act,setI,ParityMachine.put];grind only
  have final (j : Nat) (ne : j≠10) :
      (after W tail).ix j = if j=4 then X.ix 4 else if j=slot D N+1 then count u
        else if j=slot D N then u.g else W.ix j := by
    have:=w.value
    simp only [tail,after,act,setI,ParityMachine.put];grind only
  refine ⟨_,((straight X (head h)).seq (ra.seq (rb.seq (rc.seq (re.seq (rg.seq
    (rw'.seq (straight W tail)))))))).mono ?_,⟨?_,?_⟩,?_,?_⟩
  · have size:=legal.2.1
    change 3+(N*(66+3)+2+(N*(14+3)+2+(u.g*(128+3)+3+(PortController.span u*7+3+(u.g*(4+3)+2+
      (count u*(6+3)+3+4))))))≤90*N+30
    unfold N physical count PortController.span ParityCode.Input.n
    unfold ParityCode.Input.n at size
    omega
  · exact w.same.trans (g.mem.trans (e.same.trans (c.same.trans (b.mem.trans a.mem))))
  · intro j lo x y
    change j≠slot D N at x
    change j≠slot D N+1 at y
    rw [final _ (by omega),ite_eq_right y,ite_eq_right x]
    split
    next h4 => exact congrArg X.ix h4.symm
    exact frame j lo (by assumption)
  · change (after W tail).ix (slot D N)=u.g
    rw [final _ (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left rfl]
  change (after W tail).ix (slot D N+1)=count u
  rw [final _ (by omega),ite_eq_right (by omega),ite_eq_left rfl]

#print axioms saveRun
end WordRAM.FieldCPU.Seal
