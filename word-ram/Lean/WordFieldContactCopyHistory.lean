import WordFieldContactCopyScatter
namespace WordRAM.FieldCPU.ContactSeed.CopyMap
open WordRAM Native
open WordRAM.Native.Low32 (Const)
open PortChart.Exit (Books)
set_option maxHeartbeats 1400000
set_option maxRecDepth 9400
set_option linter.unusedSectionVars false

/-- Retiring a cut removes its name from cs, not its logical link.
The two historical link cells remain actual data for the total
copied-label map; values are encoded with a positive offset. -/
structure History {P : Type} (h : Mem b) (w : Books P) (N : Nat) : Prop where
  left : ∀j<N,get h .gram 2 j 0=((w.link j).1:Int)+1
  right : ∀j<N,get h .gram 2 j 1=((w.link j).2:Int)+1
  bound : ∀j<N,(w.link j).1<N ∧ (w.link j).2<N

def directScatter := Cmd.both (scatterVia (.reg .inner) false) (scatterVia (.reg .inner) true)
def historyMap := Cmd.both initMap (.loop .inner (.reg .tj) directScatter)

variable {P : Type} {b N g M : Nat} {h : Mem b} {ρ : Env b} {w : Books P}

theorem historyRun (cfg : Const ρ) (dim : atReg ρ .terms N) (seen : atReg ρ .seen (2*g:Nat))
    (num : atReg ρ .tj M) (split : 2*g+2*M=N) (hist : History h w N) :
    ∃z,Exec h ρ historyMap z ((4+N*82)+(4+(2*g)*84)+(4+M*195)) ∧ Keeps h z ∧
      ∀i<N,get z .gram 31 slot i=(w.copied g i:Int)+1 := by
  obtain ⟨a,start,af,old⟩:=initializeRun (h:=h) cfg dim seen (by omega)
  let spec (j i : Nat) : Int := if i<2*g+2*j then (w.copied g i:Int)+1 else 1
  have begin (i : Nat) (hi : i<N) : get a .gram 31 slot i=spec 0 i := by
    rw [old _ hi]
    unfold spec
    by_cases bb:i<2*g
    · have q : w.copied g i=i := Books.here _ _ (by omega)
      simp only [Nat.mul_zero,Nat.add_zero,ite_eq_left bb,q]
    simp only [Nat.mul_zero,Nat.add_zero,ite_eq_right bb]
  obtain ⟨z,run,keep,done⟩:=GaugeClass.loop (c:=192) (i:=.inner) (body:=directScatter) (h:=a)
    num (fun j q=>Keeps h q ∧ ∀i<N,get q .gram 31 slot i=spec j i) ⟨af,begin⟩ (by
    rintro j hj q ⟨f,prior⟩
    let L:=address g j false
    let R:=address g j true
    have hl : L=2*g+2*j:=rfl
    have hr : R=L+1:=rfl
    have neq : L≠R := by omega
    have lj : L<N := by omega
    have rj : R<N := by omega
    have jn : j<N := by omega
    have sm := dim.small.down (Nat.le_of_lt jn)
    have c : Const (bind ρ .inner j) := ⟨cfg.one,cfg.neg,cfg.space⟩
    have d : atReg (bind ρ .inner j) .terms N := dim
    have l : atReg (bind ρ .inner j) .seen (2*g:Nat) := seen
    have ev : atReg (bind ρ .inner j) .inner j := one_bound sm
    have two := cfg.space.down (show 2≤66 by decide)
    have left : get q .gram 2 j 0=((w.link j).1:Int)+1 :=
      (f.source two sm (.inr (.inl (by decide)))).trans (hist.left _ jn)
    let Q:=put q .gram 31 slot L (((w.link j).1:Int)+1)
    let W:=put Q .gram 31 slot R (((w.link j).2:Int)+1)
    have fk : Keeps q Q := putKeeps _ _
    have fw : Keeps Q W := putKeeps _ _
    have right : get Q .gram 2 j 1=((w.link j).2:Int)+1 :=
      ((f.trans fk).source two sm (.inr (.inl (by decide)))).trans (hist.right _ jn)
    have v0 : Fits b (((w.link j).1:Int)+1) := by
      rw [←Int.natCast_succ];exact nat_fits (dim.small.down (hist.bound _ jn).1)
    have v1 : Fits b (((w.link j).2:Int)+1) := by
      rw [←Int.natCast_succ];exact nat_fits (dim.small.down (hist.bound _ jn).2)
    refine ⟨W,.both (writeAliasVia c d l (var_read ev) false lj (hist.bound _ jn).1 left)
      (writeAliasVia c d l (var_read ev) true rj (hist.bound _ jn).2 right),f.trans (fk.trans fw),?_⟩
    intro i hi
    have si := dim.small.down (Nat.le_of_lt hi)
    by_cases ia:i=L
    · subst i
      have x := (readOther cfg si neq v1).trans (readOwn cfg si v0 : get Q .gram 31 slot L=_)
      have cc := justLeft g j
      unfold spec
      rw [ite_eq_left (by omega : L<2*g+2*(j+1)),Books.copied,
        ite_eq_right (by omega : ¬L/2<g),ite_eq_left cc.2,cc.1]
      exact x
    by_cases ib:i=R
    · subst i
      have x := readOwn (h:=Q) cfg si v1
      have cc:=justRight g j
      unfold spec
      rw [ite_eq_left (by omega : R<2*g+2*(j+1)),Books.copied,
        ite_eq_right (by omega : ¬R/2<g),ite_eq_right (by omega : R%2≠0),cc.1]
      exact x
    have rr : get W .gram 31 slot i=get q .gram 31 slot i :=
      (readOther cfg si ib v1).trans (readOther cfg si ia v0)
    rw [rr,prior _ hi]
    unfold spec
    by_cases cut:i<2*g+2*j
    · rw [ite_eq_left cut,ite_eq_left (by omega)]
    rw [ite_eq_right cut,ite_eq_right (by omega)])
  refine ⟨z,.both start run,keep,?_⟩
  intro i hi
  rw [done _ hi]
  unfold spec
  rw [split,ite_eq_left hi]

#print axioms historyRun
end WordRAM.FieldCPU.ContactSeed.CopyMap
