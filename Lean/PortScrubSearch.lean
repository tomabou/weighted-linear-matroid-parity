import PortScrubStack

/-! Each mixed descending/ascending traversal terminates and every
pop retires a formerly pending job. The stack bound counts actual
jobs, not the unrelated numerical magnitude of the lane function. -/
namespace PortScrub
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortChart.Exit.Sweeper (Cue Plays stage deck card order lane Within)
open PortChart.Exit.Sweeper.Driver (words tag program price)
open TensorBlocks (Table)
open StencilPort (header)
open ForestLine.Executable (Desk Frontline)
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z w v : Ctrl F P} {u : Input F P} {t : Table}
  {a b e : Cue} {cs ds es ls rs ps qs : List Cue} {D : Nat→Nat}
  {N T M B A n R i j k l p q : Nat} {f : Frontline F P}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem dive (sc : Scalars P) (u : Input F P) (g : DAG N D es)
    (agenda : Agenda es cs ps) (h : Cursor N M k x cs ps)
    (r : Reading M i x) (label : i<N) (fit : k+budget D es i≤N) :
    ∃ v y ds qs n, Runs sc u down x v (6*n+1) ∧ Pops sc u v y n ∧ Stable N M k x y ∧
      Cursor N M k y ds qs ∧ Agenda es ds qs ∧ Done qs i ∧ qs⊆ps ∧
      (∀ b∈ps,b∈qs ∨ D b.target≤D i) ∧ ds.length=cs.length+n := by
  induction δ : budget D es i using Nat.strongRecOn generalizing i x k cs ps with
  | ind bound ih =>
    by_cases endNow : Done ps i
    · have halt : test x (.le 15 11) := by
        rw [test,r.next,h.sheet.drop i label endNow,h.zero];omega
      exact ⟨x,x,cs,ps,0,Runs.stop sc u halt _,.nil _,.refl,h,agenda,endNow,
        List.Subset.refl _,fun _ m=>.inl m,rfl⟩
    have enabled : ∃ b∈ps,b.target=i := by
      apply Classical.byContradiction
      intro no
      exact endNow (fun b m eq=>no ⟨b,m,eq⟩)
    obtain ⟨b,mem,eq⟩ := enabled
    subst i
    have inAll := agenda.pending mem
    have less := cheaper g inAll
    have lt := g.up b inAll
    have room : k<N := by omega
    obtain ⟨guard,w,pushRun,pushSafe,cur,read,head⟩ := push sc u g agenda h r mem room
    have parent := (g.legal b inAll).2.1
    obtain ⟨v,y,ds,qs,n,desc,pops,mid,s,ag,done,sub,new,num⟩ :=
      ih (budget D es b.stem) (by omega) agenda cur read parent (by omega) rfl
    have old := (new b mem).resolve_right (Nat.not_le_of_lt lt)
    have top : y.index (pad M N+k)=cell M b.target := by
      have low := h.origin
      rw [mid.keep _ (by unfold Outside pad;omega) (by omega),head]
    obtain ⟨popGuard,z,rs,out,frame,cursor,next,quiet,shrink,lost⟩ :=
      issue sc u g ag s old done room top
    refine ⟨v,z,ds++[b],rs,n+1,(Runs.again guard pushRun desc).mono (by omega),
      pops.snoc popGuard out,(pushSafe.chain mid (by omega)).chain frame (by omega),
      cursor,next,quiet,fun _ m=>sub (shrink m),?_,?_⟩
    · intro e me
      rcases new e me with m|l
      · rcases lost e m with eq|pin
        · exact .inr (by rw [eq];omega)
        exact .inl pin
      exact .inr (by omega)
    rw [List.length_append,List.length_singleton,num,Nat.add_assoc]

def visit := (block [.mov 14 16,.get 15 14] ;;ₚ down) ;;ₚ unwind

theorem visitRun (sc : Scalars P) (u : Input F P) (g : DAG N D es)
    (agenda : Agenda es cs ps) (h : Cursor N M 0 x cs ps)
    (r : x.index 16=cell M i) (label : i<N) :
    ∃ y ds qs n, Runs sc u visit x y (29*n+4) ∧ Stable N M 0 x y ∧
      Cursor N M 0 y ds qs ∧ Agenda es ds qs ∧ Done qs i ∧ qs⊆ps ∧
      ds.length=cs.length+n := by
  let v := setI x 14 (x.index 16)
  let w := setI v 15 (v.index (v.index 14))
  have r0 : Runs sc u (block [.mov 14 16,.get 15 14]) x w 2 := straight sc u x _
  have keep (i : Nat) (a : i≠14) (b : i≠15) : w.index i=x.index i :=
    (set_ne _ _ b).trans (set_ne _ _ a)
  have low := h.origin
  have prep : Cursor N M 0 w cs ps := by
    refine ⟨h.sheet.copy (agenda.stored g) (fun j l _=>keep _ (by omega) (by omega)),
      low,h.zero,h.floor,h.top,h.last,recordKeep h.text ?_⟩
    intro j l _
    unfold post at l
    exact keep _ (by omega) (by omega)
  have read : Reading M i w := by
    refine ⟨r,?_⟩
    change v.index (v.index 14)=_
    have ptr : v.index 14=cell M i := r
    rw [ptr,keep _ (by unfold cell;omega) (by unfold cell;omega)]
    exact set_ne _ _ (by unfold cell;omega)
  have safe : Stable N M 0 x w :=
    ⟨fun _ h _=>keep _ (by unfold Outside at h;omega) (by unfold Outside at h;omega),
      rfl,rfl,rfl⟩
  obtain ⟨p,y,ds,qs,n,g0,pops,stay,cur,endA,qt,sub,_,num⟩ :=
    dive sc u g agenda prep read label (by simpa using! affordable (i:=i) g)
  have stop : test y (.le 13 12) := by rw [test,cur.top,cur.floor];omega
  exact ⟨y,ds,qs,n,((r0.seq g0).seq (pops.run stop)).mono (by omega),
    safe.chain stay (by decide),cur,endA,qt,sub,num⟩

#print axioms dive
#print axioms visitRun

end PortScrub
