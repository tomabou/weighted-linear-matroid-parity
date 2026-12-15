import WordThreadPick
import WordSpotVisit

/-! A 13-PC directed search for a matching partner: compare in both
directions at the pivot. A hit returns its two actual labels in reg 4
and ptr 3, a miss returns to the distinct leaf continuation. -/
namespace WordRAM.Native.Spot
open Mixed Ordinary ParityCode ParityPrice Lean.Grind Probe Dense Threaded WordPairMachine
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1700000

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {b f m t n pc done hit addr base x y l r : Nat}
  {H : File b} {σ τ : State b f} {v : Nat → ParityPrice.Lex P}
  {R w u A : Nat} {M : Nat → Int} {V : Store} {X : ParityPrice.Lex P}
  {C : Codec F f} {I : InputROM b f} {prog : List Code}


open WordFredman
open ParityGuard ForestLine.Executable PortChart.Exit.RoundState.Rotor
open Exact (look solves Solves scale opposite)
variable {a : Sheet F P} {inp : Input F P} {T : TensorBlocks.Table} {h : Enabled T sc inp a}
  {j d s t K : Nat} {role : Role} {xs : List Cell} {name : Cell → Nat}
  {dec : Coord → Option Nat}

def answer (τ : State b f) (done hit : Nat) : Option Cell → Prop
  | none => τ.pc.val=done
  | some (x,y) => found τ hit x y

theorem search {tree : Tree} (val : Nat × Nat → ParityPrice.Lex P) (C : Codec F f) (I : InputROM b f)
    (L : Placed b pc done hit prog) (entry : At σ pc addr)
    (mem : Wired σ base m addr tree) (z : index σ 2=0) (p : Panel H m R w K M V)
    (hu : index σ 5<m) (hv : index σ 6<m)
    (g : ∀ z ∈ keys tree, Joint sc inp a R w M V m z.2 (index σ 5) (index σ 6) (val z)) :
    ∃ τ J k, Run C I prog ⟨σ,H⟩ (.step ⟨τ,J⟩) k ∧ k ≤ tree.height*charge R w+1 ∧
    Keep σ τ ∧ Panel J m R w K M V ∧
    answer τ done hit (look val tree) := by
  have gen {sub : Tree} {i} (layout : Wired σ base m i sub) :
      (∀ z ∈ keys sub, Joint sc inp a R w M V m z.2 (index σ 5) (index σ 6) (val z)) →
      ∀ {s : State b f} {G}, Keep σ s → At s pc i → Panel G m R w K M V →
      ∃ τ J k, Run C I prog ⟨s,G⟩ (.step ⟨τ,J⟩) k ∧ k ≤ sub.height*charge R w+1 ∧
      Keep σ τ ∧ Panel J m R w K M V ∧
      answer τ done hit (look val sub) := by
    induction layout with
    | @stop j gap small leaf =>
      intro all s G keep pos panel
      have alive : index s 2=0 := (keep.cells 2 (L.room.down (by omega)) (by decide) (by decide)).trans z
      have flag := (keep.cells _ small (by omega) (by omega)).trans leaf
      have fin : Tick C I prog ⟨s,G⟩ (.step ⟨go s done,G⟩) 1 := by
        refine tick (j:=0) L (by decide) pos.pcAt (op:=.le (.ptr 3) (.reg 2) done) rfl ?_
        change Next.step (if labelAt s (.ptr 3) ≤ index s 2 then _ else _) = _
        rw [indirect pos.ptr,flag,alive,ite_eq_left (by decide)]
      exact ⟨_,_,1,.one fin,by simp [Tree.height],⟨keep.cells,keep.field,keep.out⟩,
        panel,idx_eq L.exit⟩
    | @node addr x y l r u rightTree q hx hy _ _ yes no =>
      intro all s G keep pos panel
      have eq5 := keep.cells 5 (L.room.down (by omega)) (by decide) (by decide)
      have eq6 := keep.cells 6 (L.room.down (by omega)) (by decide) (by decide)
      have eq2 := keep.cells 2 (L.room.down (by omega)) (by decide) (by decide)
      obtain ⟨a',J,k,front,bnd,mid,P',atNext⟩ := visit C I L pos (q.copy keep)
        (eq2.trans z) panel hx hy (by rwa [eq5]) (by rwa [eq6]) (X:=val (x,y)) (sc:=sc) (inp:=inp) (a:=a)
        (by rw [eq5,eq6];exact all (x,y) List.mem_cons_self)

      rw [Tree.height,look,Nat.succ_mul]
      by_cases stop : val (x,y)=0
      · rw [ite_eq_left stop] at atNext ⊢
        exact ⟨a',J,k,front,by omega,keep.trans mid,P',atNext⟩
      rw [ite_eq_right stop] at atNext ⊢
      split at atNext
      next e =>
        rw [ite_eq_left e]
        obtain ⟨τ,Q,c,run,budget,kept,doneP,found⟩ := yes (fun z mz => all z (List.mem_cons_of_mem _ (List.mem_append_left _ mz)))
          (keep.trans mid) atNext P'
        have := Nat.mul_le_mul_right (charge R w) (Nat.le_max_left u.height rightTree.height)
        exact ⟨τ,Q,_,front.append run,by omega,kept,doneP,found⟩
      next e =>
        rw [ite_eq_right e]
        obtain ⟨τ,Q,c,run,budget,kept,doneP,found⟩ := no (fun z mz => all z (List.mem_cons_of_mem _ (List.mem_append_right _ mz)))
          (keep.trans mid) atNext P'
        have := Nat.mul_le_mul_right (charge R w) (Nat.le_max_right u.height rightTree.height)
        exact ⟨τ,Q,_,front.append run,by omega,kept,doneP,found⟩
  exact gen mem g Keep.refl entry p




structure View (h:Enabled T sc inp a) (role:Role) (j:Nat) (xs:List Cell) (name:Cell→Nat)
    (_dec:Coord→Option Nat) (R w:Nat) (M:Nat→Int) (V:Store) (s t m:Nat): Prop where
  order : xs.Pairwise (fun x y => a.line.desk.s.g.h (name x) ≤ a.line.desk.s.g.h (name y))
  full : ∀ i, a.line.desk.s.g.role i=.plus → ∃ z ∈ xs, name z=i
  active : ∀ z ∈ xs, a.line.desk.s.g.role (name z)=.plus
  valid : ∀z∈xs,Joint sc inp a R w M V m z.2 s t (Mixed.cmp sc a role j name z)

theorem winner (view : View h role j xs name dec R w M V s t m)
    {result : Option Cell} (ok : Solves (Mixed.cmp sc a role j name) xs result) :
    result.map name = a.line.desk.sender j := by
  have live := h.reached.authorized.1.state.mounted.st.armed.ready.live
  cases result with
  | none =>
    symm
    apply List.find?_eq_none.mpr
    intro i _ e
    have p : a.line.desk.s.g.role i=.plus ∧ a.line.desk.s.g.h i= -a.line.desk.s.g.h j :=
      _root_.of_decide_eq_true e
    obtain ⟨z,m,q⟩ := view.full i p.1
    exact ok _ m ((opposite sc role _ _).mpr (by rw [q];exact p.2))
  | some z =>
    obtain ⟨m,g⟩ := ok
    have eq := (opposite sc role _ _).mp g
    have p := view.active _ m
    have key := (ParityGuard.covered live.injectivePrice [] a.line.desk.shelf.axes (by simp)).2
      _ (live.live p) p
    rw [Desk.sender,←eq,key]
    rfl

theorem returned (view : View h role j xs name dec R w M V (index σ 5) (index σ 6) m)
    (C : Codec F f) (I : InputROM b f) (L : Placed b pc done hit prog) (start : At σ pc addr)
    (size : xs.length < 2^d)
    (mem : Threaded.Wired σ base m addr (grow d 0 xs)) (z : index σ 2=0)
    (p : Panel H m R w K M V) (hu : index σ 5<m) (hv : index σ 6<m) :
    ∃ τ J k, Run C I prog ⟨σ,H⟩ (.step ⟨τ,J⟩) k ∧ k ≤ d*charge R w+1 ∧
      Keep σ τ ∧ Panel J m R w K M V ∧
      (a.line.desk.sender j = none → τ.pc.val=done) ∧
      (∀ i, a.line.desk.sender j = some i → τ.pc.val=hit ∧
        ∃ z∈xs, z.1=index τ 4 ∧ name z=i) := by
  let val := Mixed.cmp sc a role j name
  have sorted : xs.Pairwise (fun x y => val x ≤ val y) := by
    refine List.Pairwise.imp ?_ view.order
    intro x y e
    unfold val Mixed.cmp
    rw [scale]
    grind only
  have pre : prefixOK (before val) xs := by
    apply List.Pairwise.imp _ sorted
    intro x y e
    simp only [before,decide_eq_true_eq]
    exact Std.le_trans e
  obtain ⟨_,height,sub⟩ := balanced val size pre 0
  obtain ⟨τ,J,k,run,b,keep,panel,res⟩ :=
    search (inp:=inp) (a:=a) (sc:=sc) val C I L start mem z p hu hv (fun z m => view.valid _ (sub m))
  refine ⟨τ,J,k,run,Nat.le_trans b (Nat.succ_le_succ (Nat.mul_le_mul_right _ height)),
    keep,panel,?_⟩
  have sol := solves val size sorted 0
  have win := winner view sol
  rw [←win]
  cases state : look val (grow d 0 xs) with
  | none =>
    rw [state] at res
    exact ⟨fun _ => res,fun _ bad => nomatch bad⟩
  | some z =>
    obtain ⟨x,y⟩ := z
    rw [state] at res
    refine ⟨(fun bad => nomatch bad),fun i mi => ⟨res.1,?_⟩⟩
    rw [state] at sol
    exact ⟨(x,y),sol.1,res.2.1.symm,Option.some.inj mi⟩

#print axioms returned
end WordRAM.Native.Spot
