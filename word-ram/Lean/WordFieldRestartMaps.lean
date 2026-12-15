import PortChartWords

namespace WordRAM.FieldCPU.Restart.Maps
open Lean.Grind ParityCode
open PortChart (Atom block after act setI set_eq set_ne fork test loop straight iterate)
set_option maxHeartbeats 1250000
set_option maxRecDepth 9400
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {u : Input F P} {sc : Scalars P} {X Y : Ctrl F P}
  {N B C p rows total i : Nat} {f : Nat→Nat}

inductive Kind | row | col | blank deriving DecidableEq
def leadAtoms : Kind → List Atom
  | .row => [.get 33 26,.save 27 33,.save 28 30]
  | .col => [.get 33 26,.save 27 30,.save 28 33]
  | .blank => [.save 27 30,.save 28 30]

def suffix : List Atom := [.inc 26,.inc 26,.inc 26,.inc 26,.inc 27,.inc 28,.inc 29]
def atoms (k : Kind) := leadAtoms k++suffix
def body := fork (.le 32 29) (block (atoms .blank))
  (fork (.le 31 29) (block (atoms .col)) (block (atoms .row)))
def scan := loop (.le 30 29) body

def rowVal (N rows : Nat) (f : Nat→Nat) (j : Nat) := if j<rows then f j else N
def colVal (N rows total : Nat) (f : Nat→Nat) (j : Nat) :=
  if rows≤j ∧ j<total then f j else N

structure Active (X₀ X : Ctrl F P) (N B C p rows total i : Nat) (f : Nat→Nat) : Prop where
  rowBase : X.index 24=B
  colBase : X.index 25=C
  raw : X.index 26=p+4*i
  rptr : X.index 27=B+i
  cptr : X.index 28=C+i
  cur : X.index 29=i
  limit : X.index 30=N
  rowsAt : X.index 31=rows
  totalAt : X.index 32=total
  data : ∀j<total, X.index (p+4*j)=f j
  row : ∀j<i, X.index (B+j)=rowVal N rows f j
  col : ∀j<i, X.index (C+j)=colVal N rows total f j
  other : ∀j,j<26∨33<j → (j<B∨B+i≤j) → (j<C∨C+i≤j) → X.index j=X₀.index j
  field : X.field=X₀.field
  value : X.value=X₀.value
  result : X.result=X₀.result

private theorem aggregate (x : Ctrl F P) (xs ys : List Atom) :
    after sc x (xs++ys)=after sc (after sc x xs) ys := by
  induction xs generalizing x with
  | nil => rfl
  | cons a xs ih => exact ih _

private theorem overwrite (x : Ctrl F P) (j a b : Nat) :
    setI (setI x j a) j b = setI x j b := by
  change {x with index:=fun k=>if k=j then b else if k=j then a else x.index k} =
     {x with index:=fun k=>if k=j then b else x.index k}
  congr 1
  funext k
  by_cases h:k=j <;> simp [h]

private theorem advance (x : Ctrl F P) :
    after sc x suffix =
      setI (setI (setI (setI x 26 (x.index 26+4)) 27 (x.index 27+1))
        28 (x.index 28+1)) 29 (x.index 29+1) := by
  simp only [suffix,after,act,set_eq,overwrite,set_ne _ _ (show 27≠26 by decide),
    set_ne _ _ (show 28≠26 by decide),set_ne _ _ (show 28≠27 by decide),
    set_ne _ _ (show 29≠26 by decide),set_ne _ _ (show 29≠27 by decide),
    set_ne _ _ (show 29≠28 by decide),Nat.add_assoc]

theorem lap {X₀:Ctrl F P} (state : Active X₀ X N B C p rows total i f)
    (lo : 34≤B) (rawLo : 34≤p) (sep : B+N≤C) (tot : rows≤total) (buf : total≤N) (hi : i<N)
    (preserve : p+4*total≤B∨C+N≤p) :
    ∃ Y,PortChart.Runs sc u body X Y 15 ∧ Active X₀ Y N B C p rows total (i+1) f := by
  let k:=if total≤i then Kind.blank else if rows≤i then Kind.col else Kind.row
  let Y:=after sc X (atoms k)
  have rowLo:33<B+i := by omega
  have colLo:33<C+i := by omega
  have rowCol:B+i≠C+i := by omega
  have z : Y=after sc (after sc X (leadAtoms k)) suffix := aggregate X _ _
  let P₀:=if i<total then setI X 33 (f i) else X
  let P₁:=setI (setI P₀ (B+i) (rowVal N rows f i)) (C+i) (colVal N rows total f i)
  have pre : after sc X (leadAtoms k)=P₁ := by
    by_cases hi':i<total
    · have h:¬total≤i:=by omega
      by_cases hr:i<rows
      · have tr:¬rows≤i:=by omega
        have tc:¬(rows≤i∧i<total):=by omega
        simp [k,h,tr,ite_eq_right,leadAtoms,after,act,P₁,P₀,hi',rowVal,colVal,hr,tc,
          ite_eq_left,state.raw,state.data _ hi',set_eq,set_ne _ _ (show 27≠33 by decide),
          set_ne _ _ (show 28≠33 by decide),set_ne _ _ (show 30≠33 by decide),state.rptr,
          set_ne _ _ (show 28≠B+i by omega),set_ne _ _ (show 30≠B+i by omega),state.cptr,state.limit]
      · have lr:rows≤i:=by omega
        have tc:rows≤i∧i<total:=⟨lr,hi'⟩
        simp [k,h,lr,ite_eq_right,leadAtoms,after,act,P₁,P₀,hi',rowVal,colVal,hr,tc,
          ite_eq_left,state.raw,state.data _ hi',set_eq,set_ne _ _ (show 27≠33 by decide),
          set_ne _ _ (show 28≠33 by decide),set_ne _ _ (show 30≠33 by decide),state.rptr,
          set_ne _ _ (show 28≠B+i by omega),set_ne _ _ (show 33≠B+i by omega),state.cptr,state.limit]
    have h:total≤i:=by omega
    have hr:¬i<rows:=by omega
    have tc:¬(rows≤i∧i<total):=by omega
    simp [k,h,ite_eq_right,leadAtoms,after,act,P₁,P₀,hi',rowVal,colVal,hr,tc,
      ite_eq_left,state.rptr,state.cptr,state.limit,
      set_ne _ _ (show 28≠B+i by omega),set_ne _ _ (show 30≠B+i by omega)]
  have yf : Y=setI (setI (setI (setI P₁ 26 (P₁.index 26+4)) 27 (P₁.index 27+1))
        28 (P₁.index 28+1)) 29 (P₁.index 29+1) := by rw [z,pre,advance]
  have pkeep (j:Nat) (a:j≠33) (d:j≠B+i) (e:j≠C+i) : P₁.index j=X.index j := by
    simp only [P₁,set_ne _ _ e,set_ne _ _ d,P₀]
    split
    · exact set_ne _ _ a
    rfl
  have frame (j:Nat) (low : j<26∨30≤j∧j≤32∨33<j) (ab : j≠B+i) (ac : j≠C+i) : Y.index j=X.index j := by
    rw [yf,set_ne _ _ (show j≠29 by omega),set_ne _ _ (show j≠28 by omega),
      set_ne _ _ (show j≠27 by omega),set_ne _ _ (show j≠26 by omega)]
    exact pkeep _ (by omega) ab ac
  have regs : Y.index 26=p+4*(i+1) ∧ Y.index 27=B+(i+1) ∧
      Y.index 28=C+(i+1) ∧ Y.index 29=i+1 := by
    have a:=pkeep 26 (by decide) (by omega) (by omega)
    have b:=pkeep 27 (by decide) (by omega) (by omega)
    have c:=pkeep 28 (by decide) (by omega) (by omega)
    have d:=pkeep 29 (by decide) (by omega) (by omega)
    refine ⟨?_,?_,?_,?_⟩
    · rw [yf,set_ne _ _ (show 26≠29 by decide),set_ne _ _ (show 26≠28 by decide),
        set_ne _ _ (show 26≠27 by decide),set_eq,a,state.raw]
      omega
    · rw [yf,set_ne _ _ (show 27≠29 by decide),set_ne _ _ (show 27≠28 by decide),
        set_eq,b,state.rptr]
      omega
    · rw [yf,set_ne _ _ (show 28≠29 by decide),set_eq,c,state.cptr]
      omega
    · rw [yf,set_eq,d,state.cur]
  have wr : Y.index (B+i)=rowVal N rows f i ∧ Y.index (C+i)=colVal N rows total f i := by
    simp only [yf,P₁,set_eq,set_ne _ _ rowCol,
      set_ne _ _ (show B+i≠26 by omega),set_ne _ _ (show B+i≠27 by omega),
      set_ne _ _ (show B+i≠28 by omega),set_ne _ _ (show B+i≠29 by omega),
      set_ne _ _ (show C+i≠26 by omega),set_ne _ _ (show C+i≠27 by omega),
      set_ne _ _ (show C+i≠28 by omega),set_ne _ _ (show C+i≠29 by omega),and_self]
  have data:∀j<total,Y.index (p+4*j)=f j:=by
    intro j hj
    rw [frame _ (by omega) (by omega) (by omega)]
    exact state.data _ hj
  have rstep : PortChart.Runs sc u body X Y 15 := by
    unfold body Y
    by_cases t:total≤i
    · rw [show k=Kind.blank from ite_eq_left t]
      have ht : test X (.le 32 29) := by rwa [test,state.totalAt,state.cur]
      have h := PortChart.Runs.yes ht (straight sc u X (atoms Kind.blank))
        (fork (.le 31 29) (block (atoms .col)) (block (atoms .row)))
      exact h.mono (by decide)
    have no : ¬test X (.le 32 29) := by rwa [test,state.totalAt,state.cur]
    by_cases r:rows≤i
    · rw [show k=Kind.col from by simp [k,t,r]]
      have hr : test X (.le 31 29) := by rwa [test,state.rowsAt,state.cur]
      have h:=PortChart.Runs.yes hr (straight sc u X (atoms Kind.col)) (block (atoms .row))
      exact (PortChart.Runs.no no h (block (atoms .blank))).mono (by decide)
    rw [show k=Kind.row from by simp [k,t,r]]
    have hr : ¬test X (.le 31 29) := by rwa [test,state.rowsAt,state.cur]
    have h:=PortChart.Runs.no hr (straight sc u X (atoms Kind.row)) (block (atoms .col))
    exact (PortChart.Runs.no no h (block (atoms .blank))).mono (by decide)
  have geometry : Y.field=X.field ∧ Y.value=X.value ∧ Y.result=X.result := by
    by_cases hi':i<total <;> simp [yf,P₁,P₀,hi',setI]
  refine ⟨Y,rstep,⟨(frame _ (.inl (by decide)) (by omega) (by omega)).trans state.rowBase,
    (frame _ (.inl (by decide)) (by omega) (by omega)).trans state.colBase,
    regs.1,regs.2.1,regs.2.2.1,regs.2.2.2,?_,?_,?_,data,?_,?_,?_,
    geometry.1.trans state.field,geometry.2.1.trans state.value,geometry.2.2.trans state.result⟩⟩
  · exact (frame 30 (by decide) (by omega) (by omega)).trans state.limit
  · exact (frame 31 (by decide) (by omega) (by omega)).trans state.rowsAt
  · exact (frame 32 (by decide) (by omega) (by omega)).trans state.totalAt
  · intro j hj
    by_cases e:j=i
    · simpa only [e] using wr.1
    rw [frame _ (by omega) (by omega) (by omega)]
    exact state.row _ (by omega)
  · intro j hj
    by_cases e:j=i
    · simpa only [e] using wr.2
    rw [frame _ (by omega) (by omega) (by omega)]
    exact state.col _ (by omega)
  · intro j l a b
    exact (frame _ (by omega) (by omega) (by omega)).trans (state.other _ l (by omega) (by omega))

theorem build (start : Active X X N B C p rows total 0 f) (lo : 34≤B) (rawLo : 34≤p)
    (sep : B+N≤C) (tot : rows≤total) (buf : total≤N)
    (preserve : p+4*total≤B∨C+N≤p) :
    ∃Y,PortChart.Runs sc u scan X Y (17*N+1) ∧ Active X Y N B C p rows total N f := by
  obtain ⟨Y,run,done⟩ := iterate (body:=body) (d:=.le 30 29) (k:=15)
    (fun i Z=>Active X Z N B C p rows total i f) start
    (fun i hi Z w=>⟨by rw [test,w.limit,w.cur];omega,lap w lo rawLo sep tot buf hi preserve⟩)
    (fun _ w=>by rw [test,w.limit,w.cur] <;> exact Nat.le_refl _)
  exact ⟨Y,run.mono (by omega),done⟩

#print axioms build
end WordRAM.FieldCPU.Restart.Maps
