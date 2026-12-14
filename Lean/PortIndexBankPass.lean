import PortIndexBankStep

/-! The fixed in-place pass halves the number of separators, implements
Forest.collapse, and appends exactly one physical node per eliminated
separator. The high region for the queue is disjoint from the tree arena. -/
namespace PortIndexBankPass
open Lean.Grind PortChart ParityCode
open PortIndexBuild (Forest collapse)
open PortIndexPhysical (Resident)
open PortIndexBankCarry (body copy loop flush pass)
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {F P : Type}

inductive Stored (cutoff : Nat) (f ix : Nat → Nat) : Forest Nat Nat → Nat → Prop where
  | endOf {t i} : Resident cutoff f ix t (ix i) → Stored cutoff f ix (.endOf t) i
  | more {l item r i} :
    Resident cutoff f ix l (ix i) → ix (i+1)=item →
    100≤item → item<cutoff → ix item=f item+1 →
    Stored cutoff f ix r (i+2) → Stored cutoff f ix (.more l item r) i

theorem Stored.move {cutoff cutoff' pos : Nat} {f a b : Nat → Nat} {forest : Forest Nat Nat}
    (h : Stored cutoff f a forest pos) (more : cutoff≤cutoff')
    (arena : ∀ i, 100≤i → i<cutoff → b i=a i) (buf : ∀ i≥pos, b i=a i) :
    Stored cutoff' f b forest pos := by
  induction h with
  | @endOf t i r =>
    exact .endOf ((buf i (Nat.le_refl _)) ▸
      PortIndexUnwind.Resident.extend more (r.transport arena))
  | @more l item r i a' label lo hi tag rs ih =>
    refine .more ((buf i (Nat.le_refl _)) ▸ PortIndexUnwind.Resident.extend more (a'.transport arena))
      ((buf _ (by omega)).trans label) lo (by omega) ((arena _ lo hi).trans tag)
      (ih (fun i h => buf i (by omega)))

def nodes (n : Nat) := (n+1)/2

structure Outcome (x y : Ctrl F P) (cutoff : Nat) (f : Nat → Nat) (r : Forest Nat Nat) : Prop where
  array : Stored (cutoff+4*nodes r.size) f y.index (collapse f r) (x.index 81)
  ptr : y.index 60=cutoff+4*nodes r.size
  base : y.index 96=x.index 96
  nextCount : y.index 99=x.index 99
  zero : y.index 84=x.index 84
  keep : ∀ i, 100≤i → i<cutoff ∨ (cutoff+4*nodes r.size≤i ∧ i<x.index 81) → y.index i=x.index i
  val : y.value=x.value
  field : y.field=x.field
  result : y.result=x.result

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {x : Ctrl F P}

/-- We expose the loop and flush separately so their actual physical
segments can be composed across the recursion. The final answer is the
same index tape and one fixed program for every forest size. -/
theorem goComplete {cutoff : Nat} {f : Nat → Nat} (x : Ctrl F P) (r : Forest Nat Nat)
    (lo : 100≤cutoff) (src : x.index 81≤x.index 80)
    (out : cutoff+4*nodes r.size≤x.index 81) (ptr : x.index 60=cutoff)
    (size : x.index 82=r.size) (trail : x.index 83=1) (zero : x.index 84=0)
    (tape : Stored cutoff f x.index r (x.index 80)) :
    ∃ a y i j, Runs sc u loop x a i ∧ Runs sc u flush a y j ∧
      i+j≤61*r.size+7 ∧ Outcome x y cutoff f r ∧ (∀ i, i<60 → y.index i=x.index i) := by
  cases r with
  | endOf t =>
    cases tape with
    | endOf ready =>
      have stay : PortChart.test x (.le 82 84) := by simp [PortChart.test,size,Forest.size,zero]
      have carry : ¬PortChart.test x (.le 83 84) := by simp [PortChart.test,trail,zero]
      let y := after sc x copy
      have g : PortIndexBankCarry.Copied x y :=
        PortIndexBankCarry.copied (sc:=sc) (x:=x) (by omega) (by omega)
      have keep (i : Nat) (hi : 100≤i) (h : i<x.index 81) : y.index i=x.index i := by
        exact g.low i (by simp;omega) (by omega)
      have ready' : Resident cutoff f y.index t (y.index (x.index 81)) :=
        g.word ▸ ready.transport (fun i hi lim => keep i hi (by omega))
      refine ⟨x,y,1,6,Runs.stop _ _ stay body,Runs.no carry (straight sc u x _) skip,?_,?_,fun i small => g.low i (by simp;omega) (by omega)⟩
      · simp [Forest.size,copy]
      · have b : 4*nodes (Forest.size (.endOf t))=0 := by simp [Forest.size,nodes]
        simpa [collapse,b] using
          (show Outcome x y cutoff f (.endOf t) from
            ⟨by simpa [collapse,b] using (Stored.endOf ready' : Stored cutoff f y.index (.endOf t) (x.index 81)),
             by rw [g.low _ (by decide) (by omega),ptr,b,Nat.add_zero],
             g.low _ (by decide) (by omega),g.low _ (by decide) (by omega),
             g.low _ (by decide) (by omega),
             fun i hi lim => keep i hi (by omega),g.val,g.field,g.res⟩)
  | more l item r =>
    cases tape with
    | more ll tag il ih bt rr =>
      have advance : ¬PortChart.test x (.le 82 84) := by simp [PortChart.test,size,Forest.size,zero]
      cases r with
      | endOf t =>
        cases rr with
        | endOf right =>
          have one : x.index 82=1 := by simpa [Forest.size] using size
          have room : cutoff+4≤x.index 81 := by simpa [Forest.size,nodes] using out
          obtain ⟨a,p,h,stable⟩ := PortIndexBankStep.lastComplete (sc:=sc) (u:=u) lo (by omega) room ptr zero
            one il ih bt rfl tag rfl ll right
          have stopNow : PortChart.test a (.le 82 84) := by simp [PortChart.test,h.count,h.zero,one]
          have flushNow : PortChart.test a (.le 83 84) := by simp [PortChart.test,h.trail,h.zero]
          have data : Stored (cutoff+4) f a.index (.endOf (FiveScanIndex.join f l item t)) (x.index 81) :=
            .endOf (h.slot ▸ h.root)
          refine ⟨a,a,54,1,Runs.again advance p (Runs.stop _ _ stopNow body),
            Runs.yes flushNow (Runs.skip sc u a) (block copy),by simp [Forest.size],?_,stable⟩
          have q : 4*nodes (Forest.size (.more l item (.endOf t)))=4 := by simp [Forest.size,nodes]
          exact ⟨by simpa only [collapse,q] using data,by rw [q];exact h.alloc,
            h.base,h.nextCount,h.zero.trans zero.symm,
            fun i hi lim => h.frame i hi (by omega) (by omega),h.val,h.field,h.res⟩
      | more r item' tail =>
        cases rr with
        | more rr label il' ih' block' rest =>
          have two : 2≤x.index 82 := by simp [size,Forest.size] <;> omega
          have nd : nodes (Forest.size (.more l item (.more r item' tail)))=1+nodes tail.size := by
            simp [Forest.size,nodes];omega
          have out₀ : cutoff+4≤x.index 81 := by rw [nd] at out;omega
          obtain ⟨b,p,h,stable⟩ := PortIndexBankStep.pairComplete (sc:=sc) (u:=u) lo (by omega) out₀ ptr zero
            two src il ih bt rfl tag rfl ll rr
          have keep (i : Nat) (hi : 100≤i) (ho : i<cutoff ∨ x.index 80+4≤i) : b.index i=x.index i :=
            h.frame i hi (by omega) (by omega) (by omega)
          have rest' : Stored (cutoff+4) f b.index tail (b.index 80) := by
            rw [h.source]
            exact rest.move (by omega) (fun i hi lim => keep i hi (.inl lim))
              (fun i m => keep i (by omega) (.inr m))
          obtain ⟨a,y,i,j,e,s,q,z,frame⟩ := goComplete (cutoff:=cutoff+4) b tail (by omega)
            (by rw [h.dest,h.source];omega)
            (by rw [h.dest];rw [nd] at out;omega)
            h.alloc (by rw [h.count,size];simp [Forest.size]) h.trail h.zero rest'
          have chamber (i : Nat) (hi : 100≤i) (room : i<cutoff+4 ∨
              ((cutoff+4)+4*nodes tail.size≤i ∧ i<b.index 81)) : y.index i=b.index i := z.keep i hi room
          have shape : (cutoff+4)+4*nodes tail.size=cutoff+4*nodes (Forest.size (.more l item (.more r item' tail))) := by
            rw [nd];omega
          have ofSrc : y.index (x.index 81)=cutoff := by
            rw [chamber _ (by omega) (.inr ⟨by rw [shape];exact out,by rw [h.dest];omega⟩),h.slot]
          have ofSep : y.index (x.index 81+1)=item' := by
            rw [chamber _ (by omega) (.inr ⟨by rw [shape];omega,by rw [h.dest];omega⟩),h.sep,label]
          have leaf : Resident (cutoff+4+4*nodes tail.size) f y.index (FiveScanIndex.join f l item r) cutoff :=
            PortIndexUnwind.Resident.extend (by omega)
              (h.root.transport (fun i high low => chamber i high (.inl low)))
          have vLive : y.index item'=f item'+1 := by
            rw [chamber _ il' (.inl (by omega)),h.frame _ il' (.inl ih') (by omega) (by omega),block']
          refine ⟨a,y,58+2+i,j,Runs.again advance p e,s,?_,?_,
            fun i lt => (frame _ lt).trans (stable i lt)⟩
          · simp only [Forest.size];omega
          · refine ⟨?_,z.ptr.trans shape,z.base.trans h.base,z.nextCount.trans h.nextCount,
              z.zero.trans (h.zero.trans zero.symm),?_,z.val.trans h.val,z.field.trans h.field,z.result.trans h.res⟩
            · rw [←shape]
              have rest := z.array
              rw [h.dest] at rest
              exact .more (ofSrc ▸ leaf) ofSep il' (by omega) vLive rest
            · intro t high lim
              rw [chamber t high (by rw [shape,h.dest];omega)]
              exact h.frame t high (by omega) (by omega) (by omega)
termination_by structural r

theorem go {cutoff : Nat} {f : Nat → Nat} (x : Ctrl F P) (r : Forest Nat Nat)
    (lo : 100≤cutoff) (src : x.index 81≤x.index 80)
    (out : cutoff+4*nodes r.size≤x.index 81) (ptr : x.index 60=cutoff)
    (size : x.index 82=r.size) (trail : x.index 83=1) (zero : x.index 84=0)
    (tape : Stored cutoff f x.index r (x.index 80)) :
    ∃ a y i j, Runs sc u loop x a i ∧ Runs sc u flush a y j ∧
      i+j≤61*r.size+7 ∧ Outcome x y cutoff f r := by
  obtain ⟨a,y,i,j,e,s,q,z,_⟩ := goComplete (sc:=sc) (u:=u) x r lo src out ptr size trail zero tape
  exact ⟨a,y,i,j,e,s,q,z⟩

#print axioms goComplete
#print axioms go
end PortIndexBankPass
