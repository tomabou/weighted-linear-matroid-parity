import WordBootPivotLayout
import WordBootPivotInvariant
import WordBootPivotStart

namespace WordBootPivotRun
set_option maxRecDepth 6800
set_option maxHeartbeats 1200000
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary ParityCode ParityMachine ParityRectRun
open WordBootAuxCPU (atPC)
open WordBootReloc (place)
open WordBootPivotInvariant (Safe)
open WordBootPivotLayout (codePC old)
open WordBootWeightSpec (weightsOK)
open PortController (Written grand slot)
open ParityPriceDigits (count)

variable {b f : Nat} {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {C : Codec F f} {x y : Ctrl F P}
  {weights : Ix b→Word b} {H : File b}

structure Dims (u : Input F P) (B : Nat) : Prop where
  m : u.m≤B
  g : u.g≤B
  n : u.n≤B
  fixed : 400≤B

omit [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem curr {r j : Nat} (S : Size b u x) (eq : x.index r=j) (rr : Small b r) :
    labelAt (lower b C x) (.reg r)=j :=
  WordBootStart.lower_reg eq rr (by rw [←eq]; exact S.indices r)

omit [Lean.Grind.Field F] [DecidableEq F] in
theorem cmp {j k : Nat} {w : Nat→Int} {W : Nat}
    (word : WordBootPanel.Main u H w) (weightsOK : weightsOK u sc w)
    (written : Written sc u x (grand u)) (hj : j<count u) (hk : k<count u)
    (bounded : ∀ i<u.g,(w i).natAbs≤W)
    (room : Small b (2*(2*(u.g*W)+W+1))) :
    (get H.main .digit j 0 0≤get H.main .digit k 0 0 ↔ x.value (slot j)≤x.value (slot k)) ∧
    Fits b (get H.main .digit j 0 0-get H.main .digit k 0 0) := by
  rw [word.correct _ hj,word.correct _ hk]
  have a := WordBootPanel.line_bound (u:=u) bounded j
  have z := WordBootPanel.line_bound (u:=u) bounded k
  exact ⟨WordBootWeightSpec.exact_order weightsOK written hj hk,by unfold Fits Small at *; omega⟩

theorem one (front tail : List Code) {B : Nat} (h : Safe u x) (hi : x.pc<257)
    (addr : Address.Bounded x B) (dims : Dims u B) (room : Small b B)
    (site : Small b (front.length+389)) {w : Nat→Int} {W : Nat}
    (word : WordBootPanel.Main u H w) (correct : weightsOK u sc w)
    (p : Written sc u x (grand u)) (bounded : ∀ i<u.g,(w i).natAbs≤W)
    (price : Small b (2*(2*(u.g*W)+W+1)))
    (e : PortPivot.live [] sc u x = .step y) :
    ∃ T q, Run C ⟨image b C u,weights⟩ (front++WordBootPivotLayout.code front.length++tail)
      (place (codePC front.length) C x H) (.step (place (codePC front.length) C y T)) q ∧ q≤29 ∧
      WordBootPanel.Main u T w := by
  let a := codePC front.length
  let σ := lower b C x
  let I : InputROM b f := ⟨image b C u,weights⟩
  have lo := h.1.1
  have o : decode sc u x (old x.pc) = .step y := by
    have hpc : x.pc=192+(x.pc-192) := by omega
    rwa [PortPivot.pc [] sc hpc] at e
  let S : Size b u x :=
    ⟨room.down dims.m,room.down dims.g,room.down dims.n,room.down addr.1,fun i => room.down (addr.2 i)⟩
  have qsafe : Small b (a x.pc+5) := site.down (by unfold a codePC; omega)
  by_cases L : x.pc=229
  · obtain ⟨jOk,kOk,jj,kk⟩ := WordBootPivotInvariant.compare_window h (.inl L)
    let j := x.index 25
    let k := x.index 30
    obtain ⟨sem,fit⟩ := cmp word correct p jOk kOk bounded price
    have c25 : labelAt σ (.reg 25)=j :=
      curr S rfl (room.down (by have := dims.fixed; omega))
    have c30 : labelAt σ (.reg 30)=k :=
      curr S rfl (room.down (by have := dims.fixed; omega))
    have lay := WordBootPivotLayout.left front tail
    obtain ⟨T,q,r,fee,bank,_,sf,ofr⟩ := WordBootPivotBlock.primary (C:=C) (I:=I) (σ:=σ) lay
      (by simpa only [L,a] using qsafe) c25 c30 word.scale fit
    let n := if x.value (slot j)≤x.value (slot k) then 231 else 230
    have old' : (Op.step (F:=F) (O:=Answer) (jump x n))=.step y := by
      rw [L] at o
      change Op.step (if x.value (x.index 28)≤x.value (x.index 33) then jump x 231 else jump x (x.pc+1)) = _ at o
      rw [jj,kk,L] at o
      by_cases b : x.value (slot j)≤x.value (slot k) <;> simp_all [n,j,k]
    have ey : jump x n=y := Op.step.inj old'
    have target : (if get H.main .digit j 0 0≤get H.main .digit k 0 0 then a 231 else a 230)=a n := by
      change (get H.main .digit j 0 0≤get H.main .digit k 0 0 ↔ x.value (slot j)≤x.value (slot k)) at sem
      by_cases hm : x.value (slot j)≤x.value (slot k)
      · simp only [n,ite_eq_left hm,ite_eq_left (sem.mpr hm)]
      · simp only [n,ite_eq_right hm,ite_eq_right (fun y => hm (sem.mp y))]
    change Run C I _ (atPC σ H (a 229)) (.step (atPC σ T (if _ then a 231 else a 230))) q at r
    rw [target] at r
    have r' : place a C y T=atPC σ T (a n) := by
      rw [←ey]
      rfl
    refine ⟨T,q,?_,fee,⟨?_,sf.trans word.scale,ofr.trans word.one⟩⟩
    · rw [r']
      unfold WordBootReloc.place
      rw [L]
      exact r
    · intro l h
      rw [bank]
      exact word.correct l h
  · by_cases R : x.pc=231
    · obtain ⟨jOk,kOk,jj,kk⟩ := WordBootPivotInvariant.compare_window h (.inr R)
      let j := x.index 25
      let k := x.index 30
      obtain ⟨sem,fit⟩ := cmp word correct p kOk jOk bounded price
      have c25 : labelAt σ (.reg 25)=j :=
        curr S rfl (room.down (by have := dims.fixed; omega))
      have c30 : labelAt σ (.reg 30)=k :=
        curr S rfl (room.down (by have := dims.fixed; omega))
      have lay := WordBootPivotLayout.right front tail
      obtain ⟨T,q,r,fee,bank,_,sf,ofr⟩ := WordBootPivotBlock.primary (C:=C) (I:=I) (σ:=σ) lay
        (by simpa only [R,a] using qsafe) c30 c25 word.scale fit
      let n := if x.value (slot k)≤x.value (slot j) then 233 else 232
      have old' : (Op.step (F:=F) (O:=Answer) (jump x n))=.step y := by
        rw [R] at o
        change Op.step (if x.value (x.index 33)≤x.value (x.index 28) then jump x 233 else jump x (x.pc+1)) = _ at o
        rw [jj,kk,R] at o
        by_cases b : x.value (slot k)≤x.value (slot j) <;> simp_all [n,j,k]
      have ey : jump x n=y := Op.step.inj old'
      have target : (if get H.main .digit k 0 0≤get H.main .digit j 0 0 then a 233 else a 232)=a n := by
        change (get H.main .digit k 0 0≤get H.main .digit j 0 0 ↔ x.value (slot k)≤x.value (slot j)) at sem
        by_cases hm : x.value (slot k)≤x.value (slot j)
        · simp only [n,ite_eq_left hm,ite_eq_left (sem.mpr hm)]
        · simp only [n,ite_eq_right hm,ite_eq_right (fun y => hm (sem.mp y))]
      change Run C I _ (atPC σ H (a 231)) (.step (atPC σ T (if _ then a 233 else a 232))) q at r
      rw [target] at r
      have r' : place a C y T=atPC σ T (a n) := by
        rw [←ey]
        rfl
      refine ⟨T,q,?_,fee,⟨?_,sf.trans word.scale,ofr.trans word.one⟩⟩
      · rw [r']
        unfold WordBootReloc.place
        rw [R]
        exact r
      · intro l h
        rw [bank]
        exact word.correct l h
    · have q1 : Small b (x.pc+1) := room.down (by have := dims.fixed; omega)
      have opB := WordBootPivotLayout.opSize lo hi
      have q2 : Small b (Address.span (old x.pc)) := room.down (by have := dims.fixed; omega)
      have r := WordBootPivotBlock.ordinary (C:=C) (H:=H) (weights:=weights)
        (WordBootPivotLayout.plainAt front tail lo hi L R) (qsafe.down (by unfold a; omega))
        S q1 q2 (WordBootPivotLayout.ordinaryAt lo hi L R) o
      exact ⟨H,2,r,by decide,word⟩
theorem trace (front tail : List Code) {t B : Nat} (s : Segment (PortPivot.live [] sc u) x y t)
    (h : Safe u x) (addr : Address.Bounded x B) (dims : Dims u B)
    (room : Small b (B+t)) (site : Small b (front.length+389))
    {w : Nat→Int} {W : Nat} (word : WordBootPanel.Main u H w) (correct : weightsOK u sc w)
    (p : Written sc u x (grand u)) (bounded : ∀ i<u.g,(w i).natAbs≤W)
    (price : Small b (2*(2*(u.g*W)+W+1))) :
    (t=0 ∧ x=y) ∨
    ∃ T q, Run C ⟨image b C u,weights⟩ (front++WordBootPivotLayout.code front.length++tail)
      (place (codePC front.length) C x H) (.step (place (codePC front.length) C y T)) q ∧ q≤29*t ∧
      WordBootPanel.Main u T w ∧ Address.Bounded y (B+t) := by
  induction s generalizing B H with
  | stay => exact .inl ⟨rfl,rfl⟩
  | @go x z y t act chain ih =>
    have low := h.1.1
    have hi : x.pc<257 := by
      by_cases e : x.pc=257
      · have ee : x.pc=192+65 := e
        rw [PortPivot.pc [] sc ee] at act
        contradiction
      · have hz := h.1.2
        omega
    have step := WordBootPivotInvariant.step h hi act
    obtain ⟨T,q,r,fee,panel⟩ := one (C:=C) (weights:=weights) front tail h hi addr dims
      (room.down (by omega)) site word correct p bounded price act
    have c : decode sc u x (old x.pc)=.step z := by
      have ep : x.pc=192+(x.pc-192) := by omega
      rwa [PortPivot.pc [] sc ep] at act
    have oldsize : Address.span (old x.pc)≤B :=
      Nat.le_trans (WordBootPivotLayout.opSize low hi) dims.fixed
    have grow := Address.growth addr oldsize c
    have dims' : Dims u (B+1) :=
      ⟨by have := dims.m; omega,by have := dims.g; omega,by have := dims.n; omega,
        by have := dims.fixed; omega⟩
    have pz : Written sc u z (grand u) := by
      intro j hj
      rw [step.2]
      exact p j hj
    have next := ih step.1 grow dims' (by rwa [show B+1+t=B+(t+1) by omega]) panel pz
    right
    rcases next with ⟨rfl,rfl⟩ | ⟨G,s,r',fee',panel',endBound⟩
    · exact ⟨T,q,r,by omega,panel,by simpa only [Nat.add_comm] using grow⟩
    · exact ⟨G,q+s,r.append r',by omega,panel',by
      simpa only [show B+1+t=B+(t+1) by omega] using endBound⟩

#print axioms one
#print axioms trace
end WordBootPivotRun
