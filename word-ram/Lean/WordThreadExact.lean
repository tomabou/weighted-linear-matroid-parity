import WordThreadSource

/-! A 13-PC directed search for a matching partner: compare in both
directions at the pivot. A hit returns its two actual labels in reg 4
and ptr 3, a miss returns to the distinct leaf continuation. -/
namespace WordRAM.Native.Exact
open Mixed Ordinary ParityCode ParityPrice Lean.Grind Probe Dense Threaded WordPairMachine
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1700000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {b f m t n pc done hit addr base x y l r : Nat}
  {H : File b} {σ τ : State b f} {v : Nat → Lex P}
  {R w u A : Nat} {M : Nat → Int} {V : Store} {X : Lex P}
  {C : Codec F f} {I : InputROM b f} {prog : List Code}

def ins (pc done hit : Nat) : List Code :=
  [.ordinary (.le (.ptr 3) (.reg 2) done),
   .ordinary (.inc (.reg 3) (.reg 3)),
   .ordinary (.mov (.reg 4) (.ptr 3)),
   .ordinary (.inc (.reg 3) (.reg 3)),
   .prepare (pairTerms (.reg 5) (.reg 6) (.reg 4) (.ptr 3)),
   .branch digitRow compareGram (pc+7),.ordinary (.jump (pc+10)),
   .prepare (pairTerms (.reg 4) (.ptr 3) (.reg 5) (.reg 6)),
   .branch digitRow compareGram hit,
   .ordinary (.inc (.reg 3) (.reg 3)),
   .ordinary (.inc (.reg 3) (.reg 3)),
   .ordinary (.mov (.reg 3) (.ptr 3)),
   .ordinary (.jump pc)]

structure Placed (b pc done hit : Nat) (prog : List Code) : Prop where
  room : Small b (pc+12)
  exit : Small b done
  yes : Small b hit
  code : ∀ i < 13, prog.getD (pc+i) (.ordinary .abort) = (ins pc done hit).getD i (.ordinary .abort)

theorem placed {head tail : List Code} (len : head.length=pc)
    (room : Small b (pc+12)) (exit : Small b done) (yes : Small b hit) :
    Placed b pc done hit (head ++ (ins pc done hit ++ tail)) := by
  refine ⟨room,exit,yes,?_⟩
  intro i hi
  have cap : (ins pc done hit).length=13 := rfl
  simp only [List.getD,List.getElem?_append_right (show head.length ≤ pc+i by omega),
    len,Nat.add_sub_cancel_left,List.getElem?_append_left (show i < (ins pc done hit).length by omega)]

theorem tick {j : Nat} (L : Placed b pc done hit prog) (hj : j<13)
    (p : σ.pc.val=pc+j) {op : Inst} (e : (ins pc done hit).getD j (.ordinary .abort) = .ordinary op)
    (a : dispatch C I.data σ op = .step τ) :
    Tick C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) 1 := by
  unfold Tick fetch
  dsimp only
  rw [p,L.code j hj,e]
  have h := Do.core (C:=C) (I:=I) (σ:=σ) (H:=H) op
  rw [a] at h
  exact h

theorem updateKeep (L : Placed b pc done hit prog) {j z : Nat} (hj : j=3 ∨ j=4) :
    Keep σ (Probe.set σ j z) :=
  ⟨fun _ s _ _ => set_index s (L.room.down (by omega)) (by omega),rfl,rfl⟩

theorem inc {j : Nat} (L : Placed b pc done hit prog) (hj : j<12)
    (p : At σ (pc+j) addr) (cap : Small b (addr+1))
    (e : (ins pc done hit).getD j (.ordinary .abort) = .ordinary (.inc (.reg 3) (.reg 3))) :
    Tick C I prog ⟨σ,H⟩ (.step ⟨Probe.set σ 3 (addr+1),H⟩) 1 ∧
    At (Probe.set σ 3 (addr+1)) (pc+(j+1)) (addr+1) := by
  refine ⟨tick L (by omega) p.pcAt e ?_,?_,set_ok cap⟩
  · change Next.step (Probe.set σ 3 (index σ 3+1)) = _
    rw [p.ptr]
  change (idx b (σ.pc.val+1)).val=_
  rw [p.pcAt,idx_eq (L.room.down (by omega)),Nat.add_assoc]

theorem takePtr {j : Nat} (L : Placed b pc done hit prog) (hj : j<12)
    (p : At σ (pc+j) addr) (z : Nat) (data : index σ addr=z)
    (e : (ins pc done hit).getD j (.ordinary .abort) = .ordinary (.mov (.reg 3) (.ptr 3))) :
    Tick C I prog ⟨σ,H⟩ (.step ⟨Probe.set σ 3 z,H⟩) 1 ∧
    At (Probe.set σ 3 z) (pc+(j+1)) z := by
  have fit : Small b z := by rw [←data];exact (slot σ addr).isLt
  refine ⟨tick L (by omega) p.pcAt e ?_,?_,set_ok fit⟩
  · change Next.step (Probe.set σ 3 (labelAt σ (.ptr 3))) = _
    rw [indirect p.ptr,data]
  change (idx b (σ.pc.val+1)).val=_
  rw [p.pcAt,idx_eq (L.room.down (by omega)),Nat.add_assoc]


theorem pcPlus (L : Placed b pc done hit prog) (j : Nat) (h : j < 12) (a : σ.pc.val=pc+j) :
    (next σ).pc.val = pc+(j+1) := by
  change (idx b (σ.pc.val+1)).val=_
  rw [a,idx_eq (L.room.down (by omega)),Nat.add_assoc]

theorem enterNode (C : Codec F f) (I : InputROM b f) (H : File b)
    (L : Placed b pc done hit prog) (a : At σ pc addr)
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

theorem after5 (L : Placed b pc done hit prog) (a : σ.pc.val=pc+4) :
    (next (after4 σ)).pc.val=pc+9 :=
  pcPlus L 8 (by decide) (pcPlus L 7 (by decide) (pcPlus L 6 (by decide)
    (pcPlus L 5 (by decide) (pcPlus L 4 (by decide) a))))

theorem advance (C : Codec F f) (I : InputROM b f) (H : File b)
    (L : Placed b pc done hit prog) (a : At σ (pc+10) addr)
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
    (L : Placed b pc done hit prog) (a : At σ (pc+4) (addr+2))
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




def charge (R w : Nat) := 232+774*R+154*w

def found (τ : State b f) (hit x y : Nat) := τ.pc.val=hit ∧ labelAt τ (.reg 4)=x ∧ labelAt τ (.ptr 3)=y

theorem visit (C : Codec F f) (I : InputROM b f) (L : Placed b pc done hit prog)
    (a : At σ pc addr) (q : Node σ addr x y l r) (z : index σ 2=0)
    (p : Banks H m R w u A M V)
    (hx : x<m) (hy : y<m) (hu : index σ 5<m) (hv : index σ 6<m)
    (g : Match sc R w M V x y (index σ 5) (index σ 6) X) :
    ∃ τ J k, Run C I prog ⟨σ,H⟩ (.step ⟨τ,J⟩) k ∧ k ≤ charge R w ∧
    Keep σ τ ∧ Banks J m R w u A M V ∧
    (if X=0 then found τ hit x y else At τ pc (if X≤0 then l else r)) := by
  obtain ⟨s,front,keep,a4,c,d⟩ := enterNode C I H L a q z
  have p5 := pcPlus L 4 (by decide) a4.pcAt
  have p6 := pcPlus L 5 (by decide) p5
  have rev : fetch prog s = .prepare (pairTerms (.reg 5) (.reg 6) (.reg 4) (.ptr 3)) := by
    unfold fetch;rw [a4.pcAt,L.code 4 (by decide)];rfl
  have br : fetch prog (next s) = .branch digitRow compareGram (pc+7) := by
    unfold fetch;rw [p5,L.code (4+1) (by decide)];rfl
  have e : labelAt s (.reg 5) = index σ 5 :=
    keep.cells 5 (L.room.down (by omega)) (by decide) (by decide)
  have h : labelAt s (.reg 6) = index σ 6 :=
    keep.cells 6 (L.room.down (by omega)) (by decide) (by decide)
  obtain ⟨k,first,budget,panel⟩ := p.branch (sc:=sc) (X:=-X) C I prog _ _ _ _ _ rev br
    (by simp [c,d,e,h,hx,hy,hu,hv]) (by rw [c,d,e,h];exact g.flip)
  by_cases neg : -X ≤ 0
  · rw [ite_eq_left neg] at first
    let v := go (next s) (pc+7)
    have p7 : v.pc.val=pc+7 := idx_eq (L.room.down (by omega))
    have p8 := pcPlus L 7 (by decide) p7
    have code : fetch prog v = .prepare (pairTerms (.reg 4) (.ptr 3) (.reg 5) (.reg 6)) := by
      unfold fetch;rw [p7,L.code 7 (by decide)];rfl
    have cont : fetch prog (next v) = .branch digitRow compareGram hit := by
      unfold fetch;rw [p8,L.code (7+1) (by decide)];rfl
    have eq (i) : labelAt v i=labelAt s i := rfl
    obtain ⟨j,second,fee,panel'⟩ := panel.branch (sc:=sc) (X:=X) C I prog _ _ _ _ _ code cont
      (by simp [eq,c,d,e,h,hx,hy,hu,hv]) (by simp only [eq,c,d,e,h];exact g)
    by_cases pos : X≤0
    · have zero : X=0 := by grind
      rw [ite_eq_left pos] at second
      refine ⟨_,_,_,front.append (first.append second),by unfold charge;omega,
        ⟨keep.cells,keep.field,keep.out⟩,panel',?_⟩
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
      keep.trans kt,panel',?_⟩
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
    keep.trans kt,panel,?_⟩
  rw [ite_eq_right nz,ite_eq_left pos];exact res


open WordFredman
def look (val : Cell → Lex P) : Tree → Option Cell
  | .leaf _ => none
  | .fork x y l r => if val (x,y)=0 then some (x,y) else
      if val (x,y)≤0 then look val l else look val r

def answer (τ : State b f) (done hit : Nat) : Option Cell → Prop
  | none => τ.pc.val=done
  | some (x,y) => found τ hit x y

theorem search {tree : Tree} (val : Nat × Nat → Lex P) (C : Codec F f) (I : InputROM b f)
    (L : Placed b pc done hit prog) (a : At σ pc addr)
    (mem : Wired σ base m addr tree) (z : index σ 2=0) (p : Banks H m R w u A M V)
    (hu : index σ 5<m) (hv : index σ 6<m)
    (g : ∀ z ∈ keys tree, Match sc R w M V z.1 z.2 (index σ 5) (index σ 6) (val z)) :
    ∃ τ J k, Run C I prog ⟨σ,H⟩ (.step ⟨τ,J⟩) k ∧ k ≤ tree.height*charge R w+1 ∧
    Keep σ τ ∧ Banks J m R w u A M V ∧
    answer τ done hit (look val tree) := by
  have gen {sub : Tree} {i} (layout : Wired σ base m i sub) :
      (∀ z ∈ keys sub, Match sc R w M V z.1 z.2 (index σ 5) (index σ 6) (val z)) →
      ∀ {s : State b f} {G}, Keep σ s → At s pc i → Banks G m R w u A M V →
      ∃ τ J k, Run C I prog ⟨s,G⟩ (.step ⟨τ,J⟩) k ∧ k ≤ sub.height*charge R w+1 ∧
      Keep σ τ ∧ Banks J m R w u A M V ∧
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
        (eq2.trans z) panel hx hy (by rwa [eq5]) (by rwa [eq6]) (X:=val (x,y)) (sc:=sc)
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
  exact gen mem g Keep.refl a p




def Solves (val : Cell → Lex P) (xs : List Cell) : Option Cell → Prop
  | none => ∀ z ∈ xs, val z ≠ 0
  | some z => z ∈ xs ∧ val z=0

theorem solves (val : Cell → Lex P) {d : Nat} {xs : List Cell}
    (size : xs.length < 2^d) (sorted : xs.Pairwise (fun x y => val x ≤ val y)) (off : Nat) :
    Solves val xs (look val (grow d off xs)) := by
  induction d generalizing xs off with
  | zero =>
    have eq : xs=[] := List.length_eq_zero_iff.mp (by rw [Nat.pow_zero] at size;omega)
    simp [eq,grow,look,Solves]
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
      simp [empty,look,Solves]
    | cons p ys =>
      rw [e] at eq
      have eqL := congrArg List.length eq
      rw [List.length_append,List.length_cons,len] at eqL
      have small : left.length < 2^d := by unfold h at len;omega
      have tail : ys.length < 2^d := by unfold h at eqL;omega
      rw [←eq] at sorted
      obtain ⟨a,b,c⟩ := List.pairwise_append.mp sorted
      obtain ⟨first,other⟩ := List.pairwise_cons.mp b
      change Solves val xs (look val (.fork p.1 p.2 (grow d (off+h+1) ys) (grow d off left)))
      rw [look,←eq]
      simp only [Prod.eta]
      by_cases zero : val p=0
      · simp [zero,Solves]
      rw [ite_eq_right zero]
      split
      next neg =>
        have ans := ih tail other (off+h+1)
        cases hit : look val (grow d (off+h+1) ys) with
        | none =>
          rw [hit] at ans
          intro z m
          rcases List.mem_append.mp m with ml|mr
          · have := c z ml p List.mem_cons_self;grind only
          rcases List.mem_cons.mp mr with rfl|mm
          · exact zero
          exact ans _ mm
        | some z =>
          rw [hit] at ans
          exact ⟨List.mem_append_right _ (List.mem_cons_of_mem _ ans.1),ans.2⟩
      next pos =>
        have ans := ih small a off
        cases hit : look val (grow d off left) with
        | none =>
          rw [hit] at ans
          intro z m
          rcases List.mem_append.mp m with ml|mr
          · exact ans _ ml
          rcases List.mem_cons.mp mr with rfl|mm
          · exact zero
          have := first z mm;grind only
        | some z =>
          rw [hit] at ans
          exact ⟨List.mem_append_left _ ans.1,ans.2⟩


open ParityGuard ForestLine.Executable PortChart.Exit.RoundState.Rotor
variable {a : Sheet F P} {inp : Input F P} {T : TensorBlocks.Table} {h : Enabled T sc inp a}
  {j d s t : Nat} {role : Role} {o vv : Nat → Int} {xs : List Cell} {name : Cell → Nat}
  {dec : Coord → Option Nat}

theorem scale (sc : Scalars P) (role : Role) (x y : Lex P) :
    unit sc role x ≤ unit sc role y ↔ x ≤ y := by
  unfold unit
  split
  · rw [ParityPrice.compare,ParityPrice.compare]
    change x.main≤y.main ∧ (y.main≤x.main → sc.half x.aux ≤ sc.half y.aux) ↔
      x.main≤y.main ∧ (y.main≤x.main → x.aux≤y.aux)
    have := sc.halves x.aux
    have := sc.halves y.aux
    grind
  rfl

theorem opposite (sc : Scalars P) (role : Role) (x y : Lex P) :
    unit sc role (x+y)=0 ↔ x = -y := by
  unfold unit
  split
  · constructor
    · intro e
      have m : (x+y).main=0 := congrArg Lex.main e
      have t : sc.half (x+y).aux=0 := congrArg Lex.aux e
      have aux := sc.halves (x+y).aux
      have g : x+y=0 := by
        have az : (x+y).aux=0 := by grind
        exact congr (congrArg Lex.mk m) az
      grind
    intro e
    rw [show x+y=0 by grind]
    have q := sc.halves 0
    have v : sc.half 0 = 0 := by grind
    exact congrArg (Lex.mk 0) v
  grind

theorem winner (view : View h role j o vv xs name dec R w M V s t)
    {result : Option Cell} (ok : Solves (cmp sc a role j name) xs result) :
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

theorem sender (view : View h role j o vv xs name dec R w M V (index σ 5) (index σ 6))
    (C : Codec F f) (I : InputROM b f) (L : Placed b pc done hit prog) (start : At σ pc addr)
    (size : xs.length < 2^d)
    (mem : Threaded.Wired σ base m addr (grow d 0 xs)) (z : index σ 2=0)
    (p : Banks H m R w u A M V) (hu : index σ 5<m) (hv : index σ 6<m) :
    ∃ τ J k, Run C I prog ⟨σ,H⟩ (.step ⟨τ,J⟩) k ∧ k ≤ d*charge R w+1 ∧
      Keep σ τ ∧ Banks J m R w u A M V ∧
      (a.line.desk.sender j = none → τ.pc.val=done) ∧
      (∀ i, a.line.desk.sender j = some i → τ.pc.val=hit ∧
        name (labelAt τ (.reg 4),labelAt τ (.ptr 3))=i) := by
  let val := cmp sc a role j name
  have sorted : xs.Pairwise (fun x y => val x ≤ val y) := by
    refine List.Pairwise.imp ?_ view.order
    intro x y e
    unfold val cmp
    rw [scale]
    grind only
  have pre : prefixOK (before val) xs := by
    apply List.Pairwise.imp _ sorted
    intro x y e
    simp only [before,decide_eq_true_eq]
    exact Std.le_trans e
  obtain ⟨_,height,sub⟩ := balanced val size pre 0
  obtain ⟨τ,J,k,run,b,keep,panel,res⟩ :=
    search val C I L start mem z p hu hv (fun z m => view.matches _ (sub m))
  refine ⟨τ,J,k,run,Nat.le_trans b (Nat.succ_le_succ (Nat.mul_le_mul_right _ height)),
    keep,panel,?_⟩
  have win := winner view (solves val size sorted 0)
  rw [←win]
  cases state : look val (grow d 0 xs) with
  | none =>
    rw [state] at res
    exact ⟨fun _ => res,fun _ bad => nomatch bad⟩
  | some z =>
    obtain ⟨x,y⟩ := z
    rw [state] at res
    refine ⟨(fun bad => nomatch bad),fun i mi => ⟨res.1,?_⟩⟩
    rw [res.2.1,res.2.2]
    exact Option.some.inj mi

#print axioms sender
#print axioms solves
#print axioms search
#print axioms visit
end WordRAM.Native.Exact
