import WordClockRawPull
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

variable {h v a m:Nat}
theorem chooseAt (s:Slots) (lane packed e:Bool) (z:s 2=0) (two:s 15=2)
    (flag:e=if lane then decide (2<s 12) else decide (0<s 12 ∧ s 12≤2))
    (hi:24<s 9):
    ∃t,Paint (choose lane packed) s t 10 ∧
    (if e then t 9=s 9+stride packed ∧ At t (s 9) packed (s 11) (s 10) (s 13) else t=s) ∧
    ∀i,i≠9 → (i<s 9 ∨ s 9+stride packed≤i) → t i=s i:=by
  obtain ⟨t,g,u,w,r⟩:=writeSlot s packed hi
  cases lane
  · by_cases h:s 12≤s 15
    · by_cases x:s 12≤s 2
      · have zero:e=false:=by simp [flag,show s 12=0 by omega]
        rw [zero]
        exact ⟨s,(Paint.branch_yes (d':=skip) h
          (Paint.branch_yes (d':=record packed) x (pass s))).le (by decide),rfl,fun _ _ _=>rfl⟩
      have one:e=true:=by simp [flag];omega
      rw [one]
      exact ⟨t,(Paint.branch_yes (d':=skip) h
          (Paint.branch_no (c':=skip) (i:=12) (j:=2) (by omega) g)).le (by decide),⟨u,w⟩,r⟩
    have zero:e=false:=by simp [flag];omega
    rw [zero]
    exact ⟨s,(Paint.branch_no (c':=.test 12 2 skip (record packed)) (i:=12) (j:=15)
      (by omega) (pass s)).le (by decide),rfl,fun _ _ _=>rfl⟩
  by_cases h:s 12≤s 15
  · have zero:e=false:=by simp [flag];omega
    rw [zero]
    exact ⟨s,(Paint.branch_yes (d':=record packed) h (pass s)).le (by decide),rfl,fun _ _ _=>rfl⟩
  have one:e=true:=by simp [flag];omega
  rw [one]
  exact ⟨t,(Paint.branch_no (c':=skip) (i:=12) (j:=15) (by omega) g).le
    (by decide),⟨u,w⟩,r⟩

theorem At.move (w:At s p packed h v a)
    (eq:∀i,p≤i → i<p+stride packed → t i=s i):
    At t p packed h v a:=by
  cases packed<;>simp [At,stride] at w eq ⊢
  · rw [eq _ (by omega) (by omega)];exact w
  rw [eq _ (by omega) (by omega),eq _ (by omega) (by omega),eq _ (by omega) (by omega)]
  exact w

theorem first (s:Slots) (lane packed:Bool)
    (e:Table s (s 7) low (i::xs) addr value mark) (small:low≤s 9)
    (z:s 2=0) (two:s 15=2):
    ∃t,Paint (part lane packed) s t 19 ∧ t 7=s 7+1 ∧
    (if enough mark lane i then t 9=s 9+stride packed ∧ At t (s 9) packed (addr i) (value i) (s 13)
      else t 9=s 9) ∧
    ∀j,fresh j → (j<s 9 ∨ t 9≤j) → t j=s j:=by
  obtain ⟨l,lt,p,g,_,y,b,_,q⟩:=e 0 i rfl
  rw [Nat.add_zero] at l lt p
  obtain ⟨v,r,h,tag,ptr,keep⟩:=readSlot s (by omega) (by rw [p];exact b)
  rw [p] at h tag ptr
  rw [y] at tag
  rw [q] at ptr
  have same (i:Nat) (k:i<10 ∨ i=13 ∨ 14<i):v i=s i:=
    keep _ (by omega) (by omega) (by omega) (by omega)
  have s9:v 9=s 9:=same _ (by decide)
  obtain ⟨t,d,k,m⟩:=chooseAt v lane packed (enough mark lane i) ((same 2 (by decide)).trans z)
    ((same 15 (by decide)).trans two) (by rw [tag];rfl) (by omega)
  rw [s9,h,ptr,same 13 (by decide)] at k
  rw [s9] at m
  let a:=write t 7 (t 7+1)
  have j:Paint (inc 7) t a 1:=.act _ _
  have q7:t 7=s 7:=(m 7 (by decide) (by omega)).trans (same _ (by decide))
  have a9:a 9=t 9:=rfl
  refine ⟨a,r.join (d.join j),by simp [a,write,q7],?_,?_⟩
  · by_cases x:enough mark lane i=true
    · rw [ite_eq_left x] at k ⊢
      exact ⟨k.1,k.2.move (fun l h _=>by simp [a,write,show l≠7 by omega])⟩
    · rw [ite_eq_right x] at k ⊢
      exact a9.trans (by rw [k,s9])
  intro w hi e
  unfold fresh at hi
  simp only [a,write,ite_eq_right (show w≠7 by omega)]
  by_cases x:enough mark lane i=true
  · rw [ite_eq_left x] at k
    rw [m _ (by omega) (by omega)]
    exact keep _ (by omega) (by omega) (by omega) (by omega)
  rw [ite_eq_right x] at k
  rw [k];exact keep _ (by omega) (by omega) (by omega) (by omega)

#print axioms first
end WordAudit.Clock.Raw
