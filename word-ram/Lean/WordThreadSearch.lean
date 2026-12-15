import WordFredmanWalk
import WordThreadGram

/-! A fixed threaded Gram loop sharing the dense ABI of WordFredmanNative.
The three no-op jumps keep the child layout and PC suffix identical. -/
namespace WordRAM.Native.Mixed
open Ordinary ParityCode ParityPrice Lean.Grind Probe Dense Threaded WordPairMachine
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1700000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {b f m t n pc done addr base x y l r : Nat}
  {H : File b} {σ τ : State b f} {v : Nat → Lex P}
  {R w u A : Nat} {M : Nat → Int} {V : Store} {X : Lex P}
  {C : Codec F f} {I : InputROM b f} {prog : List Code}

def ins (pc done : Nat) : List Code :=
  [.ordinary (.le (.ptr 3) (.reg 2) done),
   .ordinary (.inc (.reg 3) (.reg 3)),
   .ordinary (.mov (.reg 4) (.ptr 3)),
   .ordinary (.inc (.reg 3) (.reg 3)),
   .ordinary (.jump (pc+5)),.ordinary (.jump (pc+6)),.ordinary (.jump (pc+7)),
   .prepare (pairTerms (.reg 4) (.ptr 3) (.reg 5) (.reg 6)),
   .branch digitRow compareGram (pc+10),
   .ordinary (.inc (.reg 3) (.reg 3)),
   .ordinary (.inc (.reg 3) (.reg 3)),
   .ordinary (.mov (.reg 3) (.ptr 3)),
   .ordinary (.jump pc)]

structure Placed (b pc done : Nat) (prog : List Code) : Prop where
  room : Small b (pc+12)
  exit : Small b done
  code : ∀ i < 13, prog.getD (pc+i) (.ordinary .abort) = (ins pc done).getD i (.ordinary .abort)

theorem placed {head tail : List Code} (len : head.length=pc)
    (room : Small b (pc+12)) (exit : Small b done) :
    Placed b pc done (head ++ (ins pc done ++ tail)) := by
  refine ⟨room,exit,?_⟩
  intro i hi
  have cap : (ins pc done).length=13 := rfl
  simp only [List.getD,List.getElem?_append_right (show head.length ≤ pc+i by omega),
    len,Nat.add_sub_cancel_left,List.getElem?_append_left (show i < (ins pc done).length by omega)]

theorem tick {j : Nat} (L : Placed b pc done prog) (hj : j<13)
    (p : σ.pc.val=pc+j) {op : Inst} (e : (ins pc done).getD j (.ordinary .abort) = .ordinary op)
    (a : dispatch C I.data σ op = .step τ) :
    Tick C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) 1 := by
  unfold Tick fetch
  dsimp only
  rw [p,L.code j hj,e]
  have h := Do.core (C:=C) (I:=I) (σ:=σ) (H:=H) op
  rw [a] at h
  exact h

theorem updateKeep (L : Placed b pc done prog) {j z : Nat} (hj : j=3 ∨ j=4) :
    Keep σ (Probe.set σ j z) :=
  ⟨fun _ s _ _ => set_index s (L.room.down (by omega)) (by omega),rfl,rfl⟩

theorem inc {j : Nat} (L : Placed b pc done prog) (hj : j<12)
    (p : At σ (pc+j) addr) (cap : Small b (addr+1))
    (e : (ins pc done).getD j (.ordinary .abort) = .ordinary (.inc (.reg 3) (.reg 3))) :
    Tick C I prog ⟨σ,H⟩ (.step ⟨Probe.set σ 3 (addr+1),H⟩) 1 ∧
    At (Probe.set σ 3 (addr+1)) (pc+(j+1)) (addr+1) := by
  refine ⟨tick L (by omega) p.pcAt e ?_,?_,set_ok cap⟩
  · change Next.step (Probe.set σ 3 (index σ 3+1)) = _
    rw [p.ptr]
  change (idx b (σ.pc.val+1)).val=_
  rw [p.pcAt,idx_eq (L.room.down (by omega)),Nat.add_assoc]

theorem takePtr {j : Nat} (L : Placed b pc done prog) (hj : j<12)
    (p : At σ (pc+j) addr) (z : Nat) (data : index σ addr=z)
    (e : (ins pc done).getD j (.ordinary .abort) = .ordinary (.mov (.reg 3) (.ptr 3))) :
    Tick C I prog ⟨σ,H⟩ (.step ⟨Probe.set σ 3 z,H⟩) 1 ∧
    At (Probe.set σ 3 z) (pc+(j+1)) z := by
  have fit : Small b z := by rw [←data];exact (slot σ addr).isLt
  refine ⟨tick L (by omega) p.pcAt e ?_,?_,set_ok fit⟩
  · change Next.step (Probe.set σ 3 (labelAt σ (.ptr 3))) = _
    rw [indirect p.ptr,data]
  change (idx b (σ.pc.val+1)).val=_
  rw [p.pcAt,idx_eq (L.room.down (by omega)),Nat.add_assoc]


theorem pcPlus (L : Placed b pc done prog) (j : Nat) (h : j < 12) (a : σ.pc.val=pc+j) :
    (next σ).pc.val = pc+(j+1) := by
  change (idx b (σ.pc.val+1)).val=_
  rw [a,idx_eq (L.room.down (by omega)),Nat.add_assoc]

theorem enterNode (C : Codec F f) (I : InputROM b f) (H : File b)
    (L : Placed b pc done prog) (a : At σ pc addr)
    (q : Node σ addr x y l r) (z : index σ 2=0) :
    ∃ τ, Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) 4 ∧ Keep σ τ ∧
    At τ (pc+4) (addr+2) ∧ labelAt τ (.reg 4)=x ∧ labelAt τ (.ptr 3)=y := by
  have t0 : Tick C I prog ⟨σ,H⟩ (.step ⟨next σ,H⟩) 1 := by
    refine tick (j:=0) L (by decide) a.pcAt (op:=.le (.ptr 3) (.reg 2) done) rfl ?_
    change Next.step (if labelAt σ (.ptr 3) ≤ index σ 2 then _ else _) = _
    rw [indirect a.ptr,z,ite_eq_right (show ¬index σ addr ≤ 0 from by have := q.flag;omega)]
  have a1 : At (next σ) (pc+1) addr := ⟨pcPlus L 0 (by decide) a.pcAt,a.ptr⟩
  obtain ⟨t1,a2⟩ := inc (C:=C) (I:=I) (H:=H) (j:=1) L (by decide) a1
    (q.cap.down (by omega)) rfl
  let s := Probe.set (next σ) 3 (addr+1)
  have ks : Keep σ s := (show Keep σ (next σ) from ⟨fun _ _ _ _ => rfl,rfl,rfl⟩).trans (updateKeep L (.inl rfl))
  have ds := q.copy ks
  have t2 : Tick C I prog ⟨s,H⟩ (.step ⟨Probe.set s 4 x,H⟩) 1 := by
    refine tick (j:=2) L (by decide) a2.pcAt (op:=.mov (.reg 4) (.ptr 3)) rfl ?_
    change Next.step (Probe.set s 4 (labelAt s (.ptr 3))) = _
    rw [indirect a2.ptr,ds.first]
  have a3 : At (Probe.set s 4 x) (pc+3) (addr+1) := by
    refine ⟨pcPlus (σ:=s) L 2 (by decide) a2.pcAt,?_⟩
    rw [set_index (L.room.down (by omega)) (L.room.down (by omega)) (by decide)]
    exact a2.ptr
  obtain ⟨t3,a4⟩ := inc (C:=C) (I:=I) (H:=H) (j:=3) L (by decide) a3
    (q.cap.down (by omega)) rfl
  let u := Probe.set (Probe.set s 4 x) 3 (addr+2)
  have ku : Keep σ u :=
    (ks.trans (updateKeep L (.inr rfl))).trans (updateKeep L (.inl rfl))
  refine ⟨u,.more t0 (.more t1 (.more t2 (.one t3))),ku,a4,?_,?_⟩
  · change index (Probe.set (Probe.set s 4 x) 3 (addr+2)) 4=x
    rw [set_index (L.room.down (by omega)) (L.room.down (by omega)) (by decide)]
    exact set_ok (by rw [←q.first];exact (slot σ _).isLt)
  rw [indirect a4.ptr]
  exact (q.copy ku).second

theorem after5 (L : Placed b pc done prog) (a : σ.pc.val=pc+4) :
    (next (after4 σ)).pc.val=pc+9 :=
  pcPlus L 8 (by decide) (pcPlus L 7 (by decide) (pcPlus L 6 (by decide)
    (pcPlus L 5 (by decide) (pcPlus L 4 (by decide) a))))

theorem advance (C : Codec F f) (I : InputROM b f) (H : File b)
    (L : Placed b pc done prog) (a : At σ (pc+10) addr)
    (cap : Small b (addr+1)) (z : Nat) (gap : 6 < addr) (h : index σ (addr+1)=z) :
    ∃ τ, Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) 3 ∧ Keep σ τ ∧ At τ pc z := by
  obtain ⟨t10,a11⟩ := inc (C:=C) (I:=I) (H:=H) (j:=10) L (by decide) a cap rfl
  let u := Probe.set σ 3 (addr+1)
  have e : index u (addr+1)=z := by
    have m : addr+1 ≠ 3 := by omega
    rw [show u=Probe.set σ 3 (addr+1) from rfl,set_index cap (L.room.down (by omega)) m,h]
  obtain ⟨t11,a12⟩ := takePtr (C:=C) (I:=I) (H:=H) (j:=11) L (by decide) a11 z e rfl
  let w := Probe.set u 3 z
  have t12 : Tick C I prog ⟨w,H⟩ (.step ⟨go w pc,H⟩) 1 :=
    tick (j:=12) L (by decide) a12.pcAt (op:=.jump pc) rfl rfl
  have k : Keep σ w := (updateKeep L (j:=3) (z:=addr+1) (.inl rfl)).trans (updateKeep L (.inl rfl))
  exact ⟨go w pc,.more t10 (.more t11 (.one t12)),⟨k.cells,k.field,k.out⟩,
    idx_eq (L.room.down (by omega)),a12.ptr⟩

theorem suffix (C : Codec F f) (I : InputROM b f) (H : File b)
    (L : Placed b pc done prog) (a : At σ (pc+4) (addr+2))
    (q : Node σ addr x y l r) (test : Prop) [Decidable test] :
    ∃ τ k, Run C I prog
      ⟨if test then go (after4 σ) (pc+10) else next (after4 σ),H⟩ (.step ⟨τ,H⟩) k ∧
      k ≤ 4 ∧ Keep σ τ ∧ At τ pc (if test then l else r) := by
  by_cases e : test
  · rw [ite_eq_left e,ite_eq_left e]
    let g := go (after4 σ) (pc+10)
    have a10 : At g (pc+10) (addr+2) := ⟨idx_eq (L.room.down (by omega)),a.ptr⟩
    obtain ⟨u,t,k,p⟩ := advance C I H L a10 (q.cap.down (by omega)) l (by have := q.gap;omega) q.yes
    exact ⟨u,3,t,by decide,⟨k.cells,k.field,k.out⟩,p⟩
  rw [ite_eq_right e,ite_eq_right e]
  let g := next (after4 σ)
  have a9 : At g (pc+9) (addr+2) := ⟨(after5 L a.pcAt),a.ptr⟩
  obtain ⟨t9,a10⟩ := inc (C:=C) (I:=I) (H:=H) (j:=9) L (by decide) a9 (q.cap.down (by omega)) rfl
  let u := Probe.set g 3 (addr+3)
  have keep : Keep σ u := (show Keep σ g from ⟨fun _ _ _ _ => rfl,rfl,rfl⟩).trans
    (updateKeep L (.inl rfl))
  obtain ⟨w,t,k,p⟩ := advance C I H L a10 q.cap r (by have := q.gap;omega) (q.copy keep).no
  exact ⟨w,4,.more t9 t,by decide,keep.trans k,p⟩



theorem noop {j : Nat} (L : Placed b pc done prog) (h : j < 12) (p : σ.pc.val=pc+j)
    (inst : (ins pc done).getD j (.ordinary .abort) = .ordinary (.jump (pc+(j+1)))) :
    Tick C I prog ⟨σ,H⟩ (.step ⟨next σ,H⟩) 1 := by
  refine tick L (by omega) p inst ?_
  change Next.step (go σ (pc+(j+1))) = Next.step (go σ (σ.pc.val+1))
  rw [p,Nat.add_assoc]

def fee (R w : Nat) := 123+387*R+77*w

theorem visit (C : Codec F f) (I : InputROM b f) (L : Placed b pc done prog)
    (a : At σ pc addr) (q : Node σ addr x y l r) (z : index σ 2=0)
    (p : Banks H m R w u A M V)
    (hx : x<m) (hy : y<m) (hu : index σ 5<m) (hv : index σ 6<m)
    (g : Match sc R w M V x y (index σ 5) (index σ 6) X) :
    ∃ τ J k, Run C I prog ⟨σ,H⟩ (.step ⟨τ,J⟩) k ∧ k ≤ fee R w ∧
    Keep σ τ ∧ Banks J m R w u A M V ∧
    At τ pc (if X≤0 then l else r) := by
  obtain ⟨s,front,keep,a4,c,d⟩ := enterNode C I H L a q z
  let v := next (next (next s))
  have p5 := pcPlus L 4 (by decide) a4.pcAt
  have p6 := pcPlus L 5 (by decide) p5
  have p7 := pcPlus L 6 (by decide) p6
  have p8 := pcPlus L 7 (by decide) p7
  have gap : Run C I prog ⟨s,H⟩ (.step ⟨v,H⟩) 3 :=
    .more (noop (j:=4) L (by decide) a4.pcAt rfl)
      (.more (noop (j:=5) L (by decide) p5 rfl) (.one (noop (j:=6) L (by decide) p6 rfl)))
  have code : fetch prog v = .prepare (pairTerms (.reg 4) (.ptr 3) (.reg 5) (.reg 6)) := by
    unfold fetch v;rw [p7,L.code (6+1) (by decide)];rfl
  have cont : fetch prog (next v) = .branch digitRow compareGram (pc+10) := by
    unfold fetch v;rw [p8,L.code (7+1) (by decide)];rfl
  have e : labelAt v (.reg 5) = index σ 5 :=
    keep.cells 5 (L.room.down (by omega)) (by decide) (by decide)
  have h : labelAt v (.reg 6) = index σ 6 :=
    keep.cells 6 (L.room.down (by omega)) (by decide) (by decide)
  change labelAt v (.reg 4)=x at c
  change labelAt v (.ptr 3)=y at d
  obtain ⟨k,mid,budget,panel⟩ := p.branch (sc:=sc) (X:=X) C I prog _ _ _ _ _ code cont
    (by simp [c,d,e,h,hx,hy,hu,hv]) (by rw [c,d,e,h];exact g)
  obtain ⟨τ,j,fin,bnd,kt,res⟩ := suffix C I _ L a4 (q.copy keep) (X≤0)
  exact ⟨τ,_,_,front.append (gap.append (mid.append fin)),by unfold fee;omega,
    keep.trans kt,panel,res⟩

def keys : Tree → List (Nat × Nat)
  | .leaf _ => []
  | .fork x y l r => (x,y)::(keys l ++ keys r)

def rank (val : Nat × Nat → Lex P) : Tree → Nat
  | .leaf j => j
  | .fork x y l r => if val (x,y) ≤ 0 then rank val l else rank val r

theorem search {tree : Tree} (val : Nat × Nat → Lex P) (C : Codec F f) (I : InputROM b f)
    (L : Placed b pc done prog) (a : At σ pc addr)
    (mem : Wired σ base m addr tree) (z : index σ 2=0) (p : Banks H m R w u A M V)
    (hu : index σ 5<m) (hv : index σ 6<m)
    (g : ∀ z ∈ keys tree, Match sc R w M V z.1 z.2 (index σ 5) (index σ 6) (val z)) :
    ∃ τ J k, Run C I prog ⟨σ,H⟩ (.step ⟨τ,J⟩) k ∧ k ≤ tree.height*fee R w+1 ∧
    Keep σ τ ∧ Banks J m R w u A M V ∧
    At τ done (base+rank val tree) := by
  have gen {sub : Tree} {i} (layout : Wired σ base m i sub) :
      (∀ z ∈ keys sub, Match sc R w M V z.1 z.2 (index σ 5) (index σ 6) (val z)) →
      ∀ {s : State b f} {G}, Keep σ s → At s pc i → Banks G m R w u A M V →
      ∃ τ J k, Run C I prog ⟨s,G⟩ (.step ⟨τ,J⟩) k ∧ k ≤ sub.height*fee R w+1 ∧
      Keep σ τ ∧ Banks J m R w u A M V ∧
      At τ done (base+rank val sub) := by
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
        panel,idx_eq L.exit,pos.ptr⟩
    | @node addr x y l r u rightTree q hx hy _ _ yes no =>
      intro all s G keep pos panel
      have eq5 := keep.cells 5 (L.room.down (by omega)) (by decide) (by decide)
      have eq6 := keep.cells 6 (L.room.down (by omega)) (by decide) (by decide)
      have eq2 := keep.cells 2 (L.room.down (by omega)) (by decide) (by decide)
      obtain ⟨a',J,k,front,bnd,mid,P',atNext⟩ := visit C I L pos (q.copy keep)
        (eq2.trans z) panel hx hy (by rwa [eq5]) (by rwa [eq6]) (X:=val (x,y)) (sc:=sc)
        (by rw [eq5,eq6];exact all (x,y) List.mem_cons_self)

      rw [Tree.height,rank,Nat.succ_mul]
      split at atNext
      next e =>
        rw [ite_eq_left e]
        obtain ⟨τ,Q,c,run,charge,kept,doneP,found⟩ := yes (fun z mz => all z (List.mem_cons_of_mem _ (List.mem_append_left _ mz)))
          (keep.trans mid) atNext P'
        have := Nat.mul_le_mul_right (fee R w) (Nat.le_max_left u.height rightTree.height)
        exact ⟨τ,Q,_,front.append run,by omega,kept,doneP,found⟩
      next e =>
        rw [ite_eq_right e]
        obtain ⟨τ,Q,c,run,charge,kept,doneP,found⟩ := no (fun z mz => all z (List.mem_cons_of_mem _ (List.mem_append_right _ mz)))
          (keep.trans mid) atNext P'
        have := Nat.mul_le_mul_right (fee R w) (Nat.le_max_right u.height rightTree.height)
        exact ⟨τ,Q,_,front.append run,by omega,kept,doneP,found⟩
  exact gen mem g Keep.refl a p


open WordFredman

/-- A size-driven layout. In-order leaves denote distinct half-open
ranks; a target can never influence the shape or pivot selection. -/
def grow : Nat → Nat → List Cell → Tree
  | 0,off,_ => .leaf off
  | d+1,off,xs =>
    let h := xs.length/2
    match xs.drop h with
    | [] => .leaf off
    | p::ys => .fork p.1 p.2 (grow d (off+h+1) ys) (grow d off (xs.take h))

def before (val : Cell → Lex P) (z : Cell) := decide (val z≤0)

theorem balanced (val : Cell → Lex P) {d : Nat} {xs : List Cell}
    (size : xs.length < 2^d) (sorted : prefixOK (before val) xs) (off : Nat) :
    rank val (grow d off xs) = off+(xs.filter (before val)).length ∧
    (grow d off xs).height ≤ d ∧ keys (grow d off xs) ⊆ xs := by
  induction d generalizing xs off with
  | zero =>
    have eq : xs=[] := List.length_eq_zero_iff.mp (by rw [Nat.pow_zero] at size;omega)
    simp [eq,grow,rank,Tree.height,keys]
  | succ d ih =>
    rw [Nat.pow_succ] at size
    let h := xs.length/2
    let left := xs.take h
    have len : left.length=h := by unfold left h;rw [List.length_take];omega
    have eq : left++xs.drop h=xs := List.take_append_drop _ _
    rw [grow]
    cases e : xs.drop h with
    | nil =>
      have len' := congrArg List.length e
      rw [List.length_drop,List.length_nil] at len'
      unfold h at len'
      have empty : xs=[] := List.length_eq_zero_iff.mp (by omega)
      simp [empty,rank,Tree.height,keys]
    | cons p ys =>
      rw [e] at eq
      have eqL := congrArg List.length eq
      rw [List.length_append,List.length_cons,len] at eqL
      have small : left.length < 2^d := by unfold h at len;omega
      have tail : ys.length < 2^d := by unfold h at eqL;omega
      have both : prefixOK (before val) (left++p::ys) := by rw [eq];exact sorted
      obtain ⟨a,b,c⟩ := List.pairwise_append.mp both
      obtain ⟨first,other⟩ := List.pairwise_cons.mp b
      obtain ⟨ll,lm,le⟩ := ih small a off
      obtain ⟨rl,rm,re⟩ := ih tail other (off+h+1)
      change rank val (.fork p.1 p.2 (grow d (off+h+1) ys) (grow d off left)) = _ ∧ _
      refine ⟨?_,Nat.succ_le_succ (Nat.max_le.mpr ⟨rm,lm⟩),?_⟩
      · rw [rank,rl,ll]
        conv => rhs;rw [←eq,List.filter_append,List.length_append,List.filter_cons]
        by_cases g : val p ≤ 0
        · have all : left.filter (before val)=left :=
            List.filter_eq_self.mpr (fun _ m => c _ m _ List.mem_cons_self (_root_.decide_eq_true g))
          rw [all,len];simp [before,g];omega
        have no : ¬before val p = true := by simp [before,g]
        have empty : ys.filter (before val)=[] :=
          List.filter_eq_nil_iff.mpr (fun _ m z => no (first _ m z))
        rw [ite_eq_right no]
        simp [g,empty]
      intro i m
      rw [←eq]
      rcases List.mem_cons.mp m with hit|k
      · exact List.mem_append_right _ (List.mem_cons.mpr (.inl (by simpa using hit)))
      rcases List.mem_append.mp k with m|m
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (re m))
      exact List.mem_append_left _ (le m)


theorem locate {d : Nat} {xs : List Cell} (val : Cell → Lex P)
    (C : Codec F f) (I : InputROM b f) (L : Placed b pc done prog) (a : At σ pc addr)
    (size : xs.length < 2^d) (sorted : prefixOK (before val) xs)
    (mem : Wired σ base m addr (grow d 0 xs)) (z : index σ 2=0) (p : Banks H m R w u A M V)
    (hu : index σ 5<m) (hv : index σ 6<m)
    (g : ∀ z ∈ xs, Match sc R w M V z.1 z.2 (index σ 5) (index σ 6) (val z)) :
    ∃ τ J k, Run C I prog ⟨σ,H⟩ (.step ⟨τ,J⟩) k ∧ k ≤ d*fee R w+1 ∧
      Keep σ τ ∧ Banks J m R w u A M V ∧
      At τ done (base+(xs.filter (before val)).length) := by
  obtain ⟨q,h,s⟩ := balanced val size sorted 0
  obtain ⟨τ,J,k,run,b,keep,panel,res⟩ :=
    search val C I L a mem z p hu hv (fun y e => g y (s e))
  rw [q,Nat.zero_add] at res
  exact ⟨τ,J,k,run,Nat.le_trans b (Nat.succ_le_succ (Nat.mul_le_mul_right _ h)),keep,panel,res⟩

#print axioms locate
#print axioms balanced
#print axioms search
#print axioms visit
end WordRAM.Native.Mixed
