import WordThreadPick
import WordSpotExact

/-! Distinguish ordinary header addresses from the signed price-ID bound. -/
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


variable {mx:Nat}

theorem visitFree (C : Codec F f) (I : InputROM b f) (L : Placed b pc done hit prog)
    (entry : At σ pc addr) (q : Node σ addr x y l r) (z : index σ 2=0)
    (p : Panel H m R w K M V)
    (_hx : x<mx) (_hy : y<mx) (_hu : index σ 5<m) (_hv : index σ 6<m)
    (g : Joint sc inp a R w M V m y (index σ 5) (index σ 6) X) :
    ∃ τ J k, Run C I prog ⟨σ,H⟩ (.step ⟨τ,J⟩) k ∧ k ≤ charge R w ∧
    Keep σ τ ∧ Panel J m R w K M V ∧
    (if X=0 then found τ hit x y else At τ pc (if X≤0 then l else r)) := by
  obtain ⟨s,front,keep,a4,c,d⟩ := enterNode C I H L entry q z
  have p5 := pcPlus L 4 (by decide) a4.pcAt
  have p6 := pcPlus L 5 (by decide) p5
  have rev : fetch prog s = .prepare (Virtual.reverse3 (.ptr 3) (.reg 5) (.reg 6) (.reg 6)) := by
    unfold fetch;rw [a4.pcAt,L.code 4 (by decide)];rfl
  have br : fetch prog (next s) = .branch WordRAM.Alias.digitRow WordRAM.Alias.compareGram (pc+7) := by
    unfold fetch;rw [p5,L.code (4+1) (by decide)];rfl
  have e : labelAt s (.reg 5) = index σ 5 :=
    keep.cells 5 (L.room.down (by omega)) (by decide) (by decide)
  have h : labelAt s (.reg 6) = index σ 6 :=
    keep.cells 6 (L.room.down (by omega)) (by decide) (by decide)
  obtain ⟨Y,L₀,D,dec,q₀,ord,ok,ai,aj,focus,live,r₁,r₂⟩:=g
  obtain ⟨k,first,budget,panel⟩:=q₀.reverseOrigin (C:=C) (I:=I) p.table (.ptr 3) (.reg 5)
    (.reg 6) (pc+7) rev br ord ok (by rwa [d]) (by rwa [e]) (by rwa [h]) (by rwa [h]) p.size p.room
  simp only [r₂] at first
  by_cases neg : -X ≤ 0
  · rw [ite_eq_left neg] at first
    let v := go (next s) (pc+7)
    have p7 : v.pc.val=pc+7 := idx_eq (L.room.down (by omega))
    have p8 := pcPlus L 7 (by decide) p7
    have code : fetch prog v = .prepare (Virtual.triple (.ptr 3) (.reg 5) (.reg 6) (.reg 6)) := by
      unfold fetch;rw [p7,L.code 7 (by decide)];rfl
    have cont : fetch prog (next v) = .branch WordRAM.Alias.digitRow WordRAM.Alias.compareGram hit := by
      unfold fetch;rw [p8,L.code (7+1) (by decide)];rfl
    have eq (i) : labelAt v i=labelAt s i := rfl
    obtain ⟨j,second,fee,panel'⟩:=q₀.withOrigin (C:=C) (I:=I) panel (.ptr 3) (.reg 5)
      (.reg 6) hit code cont ord ok (by rwa [eq,d]) (by rwa [eq,e]) (by rwa [eq,h])
      (by rwa [eq,h]) p.size p.room
    simp only [r₁] at second
    by_cases pos : X≤0
    · have zero : X=0 := by grind
      rw [ite_eq_left pos] at second
      refine ⟨_,_,_,front.append (first.append second),by unfold charge;omega,
        ⟨keep.cells,keep.field,keep.out⟩,⟨panel',p.size,p.room⟩,?_⟩
      rw [ite_eq_left zero]
      exact ⟨idx_eq L.yes,c,d⟩
    have nz : X≠0 := by grind
    rw [ite_eq_right pos] at second
    obtain ⟨τ,jj,fin,bnd,kt,res⟩ := suffix C I _ L a4 (q.copy keep) False
    rw [ite_eq_right id] at fin res
    have eq9 : next (next v) = next (after4 s) := by
      have q9 := pcPlus L 8 (by decide) p8
      have r9 := after5 L a4.pcAt
      have hh : (next (next v)).pc = (next (after4 s)).pc := Fin.ext (q9.trans r9.symm)
      exact congrArg (fun a => {s with pc:=a}) hh
    rw [eq9] at second
    refine ⟨_,_,_,front.append (first.append (second.append fin)),by unfold charge;omega,
      keep.trans kt,⟨panel',p.size,p.room⟩,?_⟩
    rw [ite_eq_right nz,ite_eq_right pos];exact res
  have nz : X≠0 := by grind
  have pos : X≤0 := by grind
  rw [ite_eq_right neg] at first
  have jump : ∀ B, Tick C I prog ⟨next (next s),B⟩
      (.step ⟨go (after4 s) (pc+10),B⟩) 1 :=
    fun _ => tick (j:=6) L (by decide) p6 (op:=.jump (pc+10)) rfl rfl
  obtain ⟨τ,jj,fin,bnd,kt,res⟩ := suffix C I _ L a4 (q.copy keep) True
  rw [ite_eq_left trivial] at fin res
  refine ⟨_,_,_,front.append (first.append (.more (jump _) fin)),by unfold charge;omega,
    keep.trans kt,⟨panel,p.size,p.room⟩,?_⟩
  rw [ite_eq_right nz,ite_eq_left pos];exact res



theorem searchFree {tree : Tree} (val : Nat × Nat → ParityPrice.Lex P) (C : Codec F f) (I : InputROM b f)
    (L : Placed b pc done hit prog) (entry : At σ pc addr)
    (mem : Wired σ base mx addr tree) (z : index σ 2=0) (p : Panel H m R w K M V)
    (hu : index σ 5<m) (hv : index σ 6<m)
    (g : ∀ z ∈ keys tree, Joint sc inp a R w M V m z.2 (index σ 5) (index σ 6) (val z)) :
    ∃ τ J k, Run C I prog ⟨σ,H⟩ (.step ⟨τ,J⟩) k ∧ k ≤ tree.height*charge R w+1 ∧
    Keep σ τ ∧ Panel J m R w K M V ∧
    answer τ done hit (look val tree) := by
  have gen {sub : Tree} {i} (layout : Wired σ base mx i sub) :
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
      obtain ⟨a',J,k,front,bnd,mid,P',atNext⟩ := visitFree C I L pos (q.copy keep)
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





theorem returnedFree (view : View h role j xs name dec R w M V (index σ 5) (index σ 6) m)
    (C : Codec F f) (I : InputROM b f) (L : Placed b pc done hit prog) (start : At σ pc addr)
    (size : xs.length < 2^d)
    (mem : Threaded.Wired σ base mx addr (grow d 0 xs)) (z : index σ 2=0)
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
    searchFree (inp:=inp) (a:=a) (sc:=sc) val C I L start mem z p hu hv (fun z m => view.valid _ (sub m))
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

#print axioms returnedFree
end WordRAM.Native.Spot
