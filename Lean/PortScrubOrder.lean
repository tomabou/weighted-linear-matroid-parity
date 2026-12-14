import PortScrubSearch
/-! All N slots are visited, but a chain of length L costs only L
extra pushes and L extra pops globally. In particular, heavily
unbalanced branches do not introduce a hidden quadratic pass. -/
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

def advance : List Atom := [.inc 16,.inc 16,.inc 16,.inc 16,.inc 10]
def runAll := loop (.le 1 10) (visit ;;ₚ block advance)

structure Steady (N M : Nat) (x y : Ctrl F P) : Prop where
  keep : ∀ i,i<10 ∨ 26<i→i<M ∨ stop M N≤i→y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem Steady.refl : Steady N M x x := ⟨fun _ _ _=>rfl,rfl,rfl,rfl⟩
theorem Steady.seq (a : Steady N M x y) (b : Steady N M y z) : Steady N M x z :=
  ⟨fun _ l u=>(b.keep _ l u).trans (a.keep _ l u),b.field.trans a.field,
    b.val.trans a.val,b.res.trans a.res⟩

theorem Stable.steady (h : Stable N M k x y) : Steady N M x y :=
  ⟨fun _ l u=>h.keep _ (by unfold Outside;omega) (by omega),h.field,h.val,h.res⟩

structure Walk (N M i : Nat) (x : Ctrl F P) (cs ps : List Cue) : Prop where
  live : Cursor N M 0 x cs ps
  ran : ∀ a∈ps,i≤a.target
  dim : x.index 1=N
  here : x.index 10=i
  ptr : x.index 16=cell M i
  text : x.index 25=post M N

theorem Walk.next (sc : Scalars P) (g : DAG N D es) (h : Walk N M i x cs ps)
    (step : Stable N M 0 x y) (cur : Cursor N M 0 y ds qs)
    (ag : Agenda es ds qs) (done : Done qs i) (sub : qs⊆ps) :
    Steady N M x (after sc y advance) ∧ Walk N M (i+1) (after sc y advance) ds qs := by
  let z := after sc y advance
  have k (j : Nat) (r : j≠16) (s : j≠10) : z.index j=y.index j := by
    simp only [z,advance,after,act]
    repeat rw [set_ne _ _ (by omega)]
  have lo := cur.origin
  have live : Cursor N M 0 z ds qs := by
    refine ⟨cur.sheet.copy (ag.stored g) (fun _ l _=>k _ (by omega) (by omega)),lo,
      cur.zero,cur.floor,cur.top,cur.last,recordKeep cur.text ?_⟩
    intro j l _
    exact k _ (by unfold post at l;omega) (by unfold post at l;omega)
  refine ⟨step.steady.seq ⟨fun _ l _=>k _ (by omega) (by omega),rfl,rfl,rfl⟩,
    live,?_,(step.low lo (i:=1) (by unfold Outside;decide) (by decide)).trans h.dim,?_,?_,
    (step.low lo (i:=25) (by unfold Outside;decide) (by decide)).trans h.text⟩
  · intro a m
    have := done a m
    have := h.ran a (sub m)
    omega
  · change y.index 10+1=i+1
    rw [step.low lo (by unfold Outside;decide) (by decide),h.here]
  change y.index 16+1+1+1+1=cell M (i+1)
  rw [step.low lo (by unfold Outside;decide) (by decide),h.ptr]
  unfold cell
  omega

theorem full (sc : Scalars P) (u : Input F P) (g : DAG N D es)
    (agenda : Agenda es cs ps) (h : Walk N M i x cs ps) (left : i+k=N) :
    ∃ y ds,Runs sc u runAll x y (11*k+29*ps.length+1) ∧ Steady N M x y ∧
      Walk N M N y ds [] ∧ Agenda es ds [] := by
  induction k generalizing x i cs ps with
  | zero =>
    have eq : ps=[] := by
      cases ps with
      | nil => rfl
      | cons a ps =>
        have := h.ran a List.mem_cons_self
        have := agenda.stored g a List.mem_cons_self
        omega
    have di : i=N := left
    subst i ps
    exact ⟨x,cs,Runs.stop sc u (by rw [test,h.dim,h.here];omega) _,.refl,h,agenda⟩
  | succ k ih =>
    obtain ⟨y,ds,qs,n,run,stable,cursor,next,done,sub,pay⟩ :=
      visitRun sc u g agenda h.live h.ptr (by omega)
    obtain ⟨frame,w⟩ := h.next sc g stable cursor next done sub
    obtain ⟨z,final,res,stay,go,last⟩ := ih next w (by omega)
    have guarded : ¬test x (.le 1 10) := by rw [test,h.dim,h.here];omega
    have fee := Runs.again guarded (run.seq (straight sc u y advance)) res
    have a := agenda.items.length_eq
    have b := next.items.length_eq
    rw [List.length_append] at a b
    exact ⟨z,final,fee.mono (by change 29*n+4+5+2+_≤_;omega),frame.seq stay,go,last⟩

def begin : List Atom :=
  [.lit 10 0,.lit 11 0,.mov 13 12,.mov 26 25]
def sort := block begin ;;ₚ runAll

theorem sortRun (sc : Scalars P) (u : Input F P) (g : DAG N D es)
    (h : Sheet N M x es) (origin : 128≤M) (dim : x.index 1=N)
    (root : x.index 16=M) (stack : x.index 12=pad M N) (text : x.index 25=post M N) :
    ∃ y ds,Runs sc u sort x y (40*N+5) ∧ Steady N M x y ∧ ds.Perm es ∧
      ds.Pairwise (fun a b=>b.target≠a.stem) ∧ y.index 25=post M N ∧
      y.index 26=post M N+4*ds.length ∧ words (tape y) (post M N) ds := by
  let v := after sc x begin
  have keep (j : Nat) (l : j<10 ∨ 26<j) : v.index j=x.index j := by
    simp only [v,begin,after,act]
    repeat rw [set_ne _ _ (by omega)]
  have fixed : Steady N M x v := ⟨fun _ a _=>keep _ a,rfl,rfl,rfl⟩
  have st : Walk N M 0 v [] es :=
    ⟨⟨h.copy (fun _ a=>(g.legal _ a).2.2) (fun _ l _=>keep _ (by omega)),
      origin,rfl,stack,stack,text,True.intro⟩,fun _ _=>Nat.zero_le _,dim,rfl,root,text⟩
  obtain ⟨y,ds,run,s,w,ag⟩ := full sc u g (.begin _) st (Nat.zero_add N)
  have paid := g.room
  exact ⟨y,ds,((straight sc u x begin).seq run).mono (by change 4+_≤_;omega),
    fixed.seq s,by simpa using! ag.items,ag.ready,w.text,w.live.last,w.live.text⟩

#print axioms Steady.refl
#print axioms Steady.seq
#print axioms Stable.steady
#print axioms Walk.next
#print axioms full
#print axioms sortRun

end PortScrub
