import PortIndexHalf

/-! Complete physical ordered-height index build. Each pass reads actual
queue words, joins disjoint old subtrees, and produces a shorter queue.
The number of iterations is not provided to the controller. -/
namespace PortIndexBank
open Lean.Grind PortChart ParityCode ParityMachine
open PortIndexBuild (Forest collapse)
open PortIndexBankPass (nodes Stored)
open PortIndexPhysical (Resident)
open FiveScanIndex (Tree depth items Good)
set_option maxHeartbeats 2100000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

def rewind : List Atom := [.mov 80 96,.mov 81 96,.mov 82 99,.lit 83 1]
def step : Cmd := PortIndexHalf.program ;;ₚ PortIndexBankCarry.pass ;;ₚ block rewind
def program : Cmd := PortChart.loop (.le 82 84) step

variable {F P : Type}

structure Ready (x : Ctrl F P) (base cutoff : Nat) (f : Nat → Nat) (r : Forest Nat Nat) : Prop where
  arena : 100≤cutoff
  space : cutoff+4*r.size≤base
  alloc : x.index 60=cutoff
  source : x.index 80=base
  dest : x.index 81=base
  size : x.index 82=r.size
  scanBase : x.index 96=base
  trail : x.index 83=1
  zero : x.index 84=0
  data : Stored cutoff f x.index r base

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {x : Ctrl F P}

theorem reset (sc : Scalars P) (x : Ctrl F P) :
    let y := after sc x rewind
    y.index 80=x.index 96 ∧ y.index 81=x.index 96 ∧
      y.index 82=x.index 99 ∧ y.index 83=1 ∧
      (∀ i, i∉[80,81,82,83] → y.index i=x.index i) ∧
      y.value=x.value ∧ y.field=x.field ∧ y.result=x.result := by
  refine ⟨?_,?_,?_,?_,?_,rfl,rfl,rfl⟩
  all_goals try intro i no
  all_goals simp [rewind,after,act,setI,put]
  all_goals simp only [List.mem_cons,List.not_mem_nil,or_false,_root_.not_or] at no
  all_goals simp [*]

theorem oneComplete {base cutoff : Nat} {f : Nat → Nat} {r : Forest Nat Nat}
    (ready : Ready x base cutoff f r) (pos : 0<r.size) (wf : r.Valid f) :
    ∃ y, Runs sc u step x y (81*r.size) ∧
      Ready y base (cutoff+4*nodes r.size) f (collapse f r) ∧
      (∀ i, 100≤i → i<cutoff → y.index i=x.index i) ∧
      y.value=x.value ∧ y.field=x.field ∧ y.result=x.result ∧ (∀ i, i<60 → y.index i=x.index i) := by
  obtain ⟨a,ha,half,held,v,f₁,r₁⟩ := PortIndexHalf.run (sc:=sc) (u:=u) (x:=x)
  have unchanged (i : Nat) (hi : 100≤i) : a.index i=x.index i :=
    held i (by simp;omega)
  have src : a.index 80=base := (held _ (by decide)).trans ready.source
  have dst : a.index 81=base := (held _ (by decide)).trans ready.dest
  have rho : a.index 82=r.size := (held _ (by decide)).trans ready.size
  have room : cutoff+4*nodes r.size≤base := by
    have cap := ready.space
    have : nodes r.size≤r.size := by unfold nodes;omega
    omega
  have tape : Stored cutoff f a.index r (a.index 80) := by
    rw [src]
    exact ready.data.move (Nat.le_refl _) (fun i h _ => unchanged i h)
      (fun i h => unchanged i (by have := ready.space;have := ready.arena;omega))
  obtain ⟨b,c,i,j,p,q,lim,past,stable⟩ := PortIndexBankPass.goComplete (sc:=sc) (u:=u) a r ready.arena
    (by rw [src,dst];exact Nat.le_refl _) (by rwa [dst]) ((held _ (by decide)).trans ready.alloc)
    rho ((held _ (by decide)).trans ready.trail) ((held _ (by decide)).trans ready.zero) tape
  let y := after sc c rewind
  obtain ⟨yi,yo,yn,yt,clean,yv,yf,yr⟩ := reset sc c
  have sameBase : c.index 96=base := past.base.trans ((held _ (by decide)).trans ready.scanBase)
  have kept (i : Nat) (lo : 100≤i) : y.index i=c.index i := clean i (by simp;omega)
  have dec := (PortIndexBuild.collapse_model f r wf).2.2.1
  have nat : nodes r.size+(collapse f r).size=r.size := by rw [dec];unfold nodes;omega
  have footprint : cutoff+4*nodes r.size+4*(collapse f r).size≤base := by have := ready.space;omega
  have output : Stored (cutoff+4*nodes r.size) f y.index (collapse f r) base := by
    have array := past.array
    rw [dst] at array
    exact array.move (Nat.le_refl _) (fun i lo _ => kept i lo)
      (fun i lo => kept i (by have := ready.arena;have := ready.space;omega))
  have actual := ha.seq ((p.seq q).seq (straight sc u c rewind))
  refine ⟨y,actual.mono ?_,
    ⟨by have := ready.arena;omega,footprint,(clean _ (by decide)).trans past.ptr,yi.trans sameBase,
      yo.trans sameBase,?_,(clean _ (by decide)).trans sameBase,yt,
      (clean _ (by decide)).trans (past.zero.trans ((held _ (by decide)).trans ready.zero)),
      output⟩,?_,yv.trans (past.val.trans v),yf.trans (past.field.trans f₁),yr.trans (past.result.trans r₁),?_⟩
  · simp [rewind]
    rw [ready.size]
    omega
  · rw [yn,past.nextCount,half,ready.size,dec]
  · intro i lo hi
    exact (kept i lo).trans ((past.keep i lo (.inl hi)).trans (unchanged i lo))

  · intro i below
    exact (clean i (by simp;omega)).trans ((stable i below).trans (held i (by simp;omega)))

theorem runComplete {base cutoff : Nat} {f : Nat → Nat} {r : Forest Nat Nat}
    (d : Nat) (bound : r.size<2^d) (h : Ready x base cutoff f r) (wf : r.Valid f) :
    ∃ y t, Runs sc u program x y (166*r.size+1) ∧ y.index 60=cutoff+4*r.size ∧
      Resident (cutoff+4*r.size) f y.index t (y.index base) ∧
      Good f t ∧ items t=r.content ∧ depth t≤r.height+d ∧ (∀ i, i<60 ∨ 100≤i ∧ i<cutoff → y.index i=x.index i) ∧
      y.value=x.value ∧ y.field=x.field ∧ y.result=x.result := by
  induction d generalizing r x cutoff with
  | zero =>
    cases r with
    | endOf t =>
      cases h.data with
      | endOf image =>
        have term : test x (.le 82 84) := by simp [test,h.size,h.zero,Forest.size]
        exact ⟨x,t,(Runs.stop _ _ term step).mono (by simp [Forest.size]),
          by simpa [Forest.size] using h.alloc,by simpa [Forest.size] using image,
          wf,rfl,by simp [Forest.height],fun _ _ => rfl,rfl,rfl,rfl⟩
    | more _ _ rest => simp [Forest.size] at bound
  | succ d ih =>
    cases r with
    | endOf t =>
      cases h.data with
      | endOf image =>
        have term : test x (.le 82 84) := by simp [test,h.size,h.zero,Forest.size]
        exact ⟨x,t,(Runs.stop _ _ term step).mono (by simp [Forest.size]),
          by simpa [Forest.size] using h.alloc,by simpa [Forest.size] using image,
          wf,rfl,by simp [Forest.height],fun _ _ => rfl,rfl,rfl,rfl⟩
    | more l item rest =>
      let r := Forest.more l item rest
      have pos : 0<r.size := by simp [r,Forest.size]
      have g : ¬test x (.le 82 84) := by simpa [test,h.size,h.zero,r] using (show ¬r.size≤0 by omega)
      obtain ⟨a,p,ha,keep,v,f₁,r₁,low⟩ := oneComplete (sc:=sc) (u:=u) h pos wf
      obtain ⟨valid,content,dec,dep⟩ := PortIndexBuild.collapse_model f r wf
      have small : (collapse f r).size<2^d := by
        rw [dec]
        have e : r.size<2^d*2 := by simpa [Nat.pow_succ,r] using bound
        exact (Nat.div_lt_iff_lt_mul (by decide)).mpr e
      obtain ⟨y,t,tail,alloc,out,good,list,height,clean,v₂,f₂,r₂⟩ := ih small ha valid
      have eq : cutoff+4*nodes r.size+4*(collapse f r).size=cutoff+4*r.size := by
        rw [dec];unfold nodes;omega
      refine ⟨y,t,(Runs.again g p tail).mono ?_,alloc.trans eq,
        eq ▸ out,good,list.trans content,?_,?_,v₂.trans v,f₂.trans f₁,r₂.trans r₁⟩
      · change 81*r.size+2+(166*(collapse f r).size+1)≤166*r.size+1
        rw [dec]
        omega
      · change depth t≤r.height+(d+1)
        omega

      · intro i side
        refine (clean i (by omega)).trans ?_
        rcases side with h|⟨lo,hi⟩
        · exact low i h
        exact keep i lo hi

theorem one {base cutoff : Nat} {f : Nat → Nat} {r : Forest Nat Nat}
    (ready : Ready x base cutoff f r) (pos : 0<r.size) (wf : r.Valid f) :
    ∃ y, Runs sc u step x y (81*r.size) ∧
      Ready y base (cutoff+4*nodes r.size) f (collapse f r) ∧
      (∀ i, 100≤i → i<cutoff → y.index i=x.index i) ∧
      y.value=x.value ∧ y.field=x.field ∧ y.result=x.result := by
  obtain ⟨y,rn,out,k,v,fi,re,_⟩ := oneComplete (sc:=sc) (u:=u) ready pos wf
  exact ⟨y,rn,out,k,v,fi,re⟩

theorem run {base cutoff : Nat} {f : Nat → Nat} {r : Forest Nat Nat}
    (d : Nat) (bound : r.size<2^d) (h : Ready x base cutoff f r) (wf : r.Valid f) :
    ∃ y t, Runs sc u program x y (166*r.size+1) ∧ y.index 60=cutoff+4*r.size ∧
      Resident (cutoff+4*r.size) f y.index t (y.index base) ∧
      Good f t ∧ items t=r.content ∧ depth t≤r.height+d := by
  obtain ⟨y,t,rn,pt,out,good,ls,ht,_⟩ := runComplete (sc:=sc) (u:=u) d bound h wf
  exact ⟨y,t,rn,pt,out,good,ls,ht⟩

#print axioms runComplete
#print axioms oneComplete
#print axioms one
#print axioms run
end PortIndexBank
