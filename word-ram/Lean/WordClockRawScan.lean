import WordClockRawStep
namespace WordAudit.Clock.Raw
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
set_option maxHeartbeats 900000
set_option maxRecDepth 4400
variable {b f pc n D N i j k:Nat} {s t:Slots}
    {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {prog:List Code} {σ τ υ:State b f} {H:File b}
    {up lane:Bool} {a d:Nat}


variable {xs:List Nat} {mark addr value:Nat→Nat} {p q low cap key:Nat} {packed:Bool}
set_option linter.unusedSimpArgs false

theorem Table.tail (e:Table s (s 7) low (i::xs) addr value mark) (next:t 7=s 7+1)
    (same:∀j,24<j → j<low → t j=s j):
    Table t (t 7) low xs addr value mark:=by
  intro j y m
  obtain ⟨a,b,h,g,z,r,q,k,x⟩:=e (j+1) y (by simpa using m)
  rw [next,show s 7+1+j=s 7+(j+1) by omega,same _ a b,same _ (by omega) (by omega),
    same _ (by omega) z,same _ (by omega) k]
  exact ⟨a,b,h,g,z,r,q,k,x⟩

theorem loop (lane packed:Bool) (s:Slots) (lo:24<low)
    (e:Table s (s 7) low xs addr value mark) (small:low≤s 9)
    (z:s 2=0) (two:s 15=2) (eq:s 7+xs.length=s 8):
    ∃t,Paint (scan lane packed) s t (21*xs.length+1) ∧
      t 9=upto (s 9) packed (walk lane mark xs) ∧
      Rows t (s 9) packed addr value (s 13) (walk lane mark xs) ∧
      ∀j,fresh j → (j<s 9 ∨ t 9≤j) → t j=s j:=by
  induction xs generalizing s with
  | nil=>
    rw [List.length_nil,Nat.add_zero] at eq
    exact ⟨s,⟨_,.done (by omega),by decide⟩,by simp [upto,walk],
      by simp [Rows,walk],fun _ _ _=>rfl⟩
  | cons i xs ih=>
    rw [List.length_cons] at eq ⊢
    obtain ⟨u,a,h,r,g⟩:=first s lane packed e small z two
    have ge:s 9≤u 9:=by split at r <;>omega
    have fixed (j:Nat) (f:j=2 ∨ j=8 ∨ j=13 ∨ j=15):u j=s j:=
       g j (by unfold fresh;omega) (by omega)
    have table:=e.tail h (fun i hi h'=>g i (by unfold fresh;omega) (by omega))
    obtain ⟨t,m,k,l,f⟩:=ih u table (by omega) ((fixed _ (by decide)).trans z)
      ((fixed _ (by decide)).trans two) (by rw [fixed 8 (by decide)];omega)
    rw [fixed 13 (by decide)] at l
    refine ⟨t,(Paint.more (i:=7) (j:=8) (by omega) a m).le (by omega),?_,?_,?_⟩
    · unfold walk;rw [List.filter_cons]
      unfold upto walk at k
      split at r
      next yes=>rw [ite_eq_left yes,upto,List.length_cons,Nat.mul_succ];omega
      next no=>rw [ite_eq_right no,upto];omega
    · unfold walk;rw [List.filter_cons]
      split at r
      next yes=>
        rw [ite_eq_left yes]
        intro j y h
        cases j with
        | zero=>
          have eq:y=i:=(Option.some.inj h).symm
          rw [eq,Nat.mul_zero,Nat.add_zero]
          exact r.2.move (fun w hw y=>f _ (by unfold fresh;omega) (by omega))
        | succ j=>
          rw [Nat.mul_succ,show s 9+(stride packed*j+stride packed)=u 9+stride packed*j by omega]
          exact l j y (by simpa [walk] using h)
      next no=>
        rw [ite_eq_right no,←r];exact l
    intro j b e
    have q:u 9≤t 9:=by unfold upto at k;omega
    rw [f _ b (by omega),g _ b (by omega)]

def runPass (lane packed:Bool):=scan lane packed ⋈ₛ emitAt 9 2
theorem collect (lane packed:Bool) (s:Slots) (lo:24<low)
    (e:Table s (s 7) low xs addr value mark) (small:low≤s 9)
    (z:s 2=0) (two:s 15=2) (eq:s 7+xs.length=s 8):
    ∃t,Paint (runPass lane packed) s t (21*xs.length+2) ∧
      t 9=upto (s 9) packed (walk lane mark xs) ∧ t (t 9)=0 ∧
      Rows t (s 9) packed addr value (s 13) (walk lane mark xs) ∧
      ∀j,fresh j → (j<s 9 ∨ t 9<j) → t j=s j:=by
  obtain ⟨u,a,p,r,k⟩:=loop lane packed s lo e small z two eq
  have ge:s 9≤u 9:=by unfold upto at p;omega
  let t:=write u (u 9) (u 2)
  have h:Paint (emitAt 9 2) u t 1:=.act _ _
  have t9:t 9=u 9:=by simp [t,write,show 9≠u 9 by omega]
  refine ⟨t,a.join h,t9.trans p,?_,?_,?_⟩
  · rw [t9];simp [t,write,k 2 (by unfold fresh;decide) (by omega),z]
  · intro j i q
    have l:=(List.getElem?_eq_some_iff.mp q).choose
    have hi:=Nat.mul_le_mul_left (stride packed) (Nat.succ_le_of_lt l)
    rw [Nat.mul_succ] at hi
    unfold upto at p
    apply (r j i q).move
    intro i a b
    simp [t,write,show i≠u 9 by omega]
  intro j f e
  simp [t,write,show j≠u 9 by omega,k _ f (by omega)]
#print axioms collect
end WordAudit.Clock.Raw
