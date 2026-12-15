import WordFredmanSeek
import WordWideNative
import WordCPUProbe

/-!
Exact native threaded-tree walker. Register 3 is the cursor. A record has
a nonzero flag, pivot labels x,y and yes/no child addresses. A leaf is the
zero-flag cell at base+rank. Registers 5,6 hold the two runtime target
labels. No comparison outcomes or future path are part of the input.
-/
namespace WordRAM.Native.Threaded
open Ordinary ParityCode ParityPrice Lean.Grind Probe Dense
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000

inductive Tree where
  | leaf (rank : Nat)
  | fork (x y : Nat) (yes no : Tree)

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {b f m t n pc done addr base x y l r : Nat}
  {H : File b} {σ τ : State b f} {v : Nat → Lex P}
  {C : Codec F f} {I : InputROM b f} {prog : List Code}

def ins (pc done : Nat) : List Code :=
  [.ordinary (.le (.ptr 3) (.reg 2) done),
   .ordinary (.inc (.reg 3) (.reg 3)),
   .ordinary (.mov (.reg 4) (.ptr 3)),
   .ordinary (.inc (.reg 3) (.reg 3)),
   .capture .ti (.reg 4),.capture .tj (.ptr 3),.capture .outer (.reg 5),
   .capture .inner (.reg 6),.branch .zero WordWide.scan (pc+10),
   .ordinary (.inc (.reg 3) (.reg 3)),
   .ordinary (.inc (.reg 3) (.reg 3)),
   .ordinary (.mov (.reg 3) (.ptr 3)),
   .ordinary (.jump pc)]

structure Placed (b pc done : Nat) (prog : List Code) : Prop where
  room : Small b (pc+12)
  exit : Small b done
  code : ∀ i < 13, prog.getD (pc+i) (.ordinary .abort) = (ins pc done).getD i (.ordinary .abort)

structure Keep (σ τ : State b f) : Prop where
  cells : ∀ i, Small b i → i≠3 → i≠4 → index τ i = index σ i
  field : τ.data = σ.data
  out : τ.out = σ.out

theorem Keep.refl : Keep σ σ := ⟨fun _ _ _ _ => rfl,rfl,rfl⟩
theorem Keep.trans {ρ : State b f} (a : Keep σ τ) (b : Keep τ ρ) : Keep σ ρ :=
  ⟨fun i s u v => (b.cells i s u v).trans (a.cells i s u v),
   b.field.trans a.field,b.out.trans a.out⟩

structure At (σ : State b f) (pc addr : Nat) : Prop where
  pcAt : σ.pc.val = pc
  ptr : index σ 3 = addr

structure Node (σ : State b f) (addr x y l r : Nat) : Prop where
  gap : 6 < addr
  cap : Small b (addr+4)
  flag : index σ addr ≠ 0
  first : index σ (addr+1) = x
  second : index σ (addr+2) = y
  yes : index σ (addr+3) = l
  no : index σ (addr+4) = r

theorem Node.copy (a : Node σ addr x y l r) (k : Keep σ τ) :
    Node τ addr x y l r := by
  have := a.gap
  refine ⟨a.gap,a.cap,?_,?_,?_,?_,?_⟩
  all_goals rw [k.cells _ (a.cap.down (by omega)) (by omega) (by omega)]
  exact a.flag
  exact a.first
  exact a.second
  exact a.yes
  exact a.no

theorem indirect (h : index σ 3 = addr) : labelAt σ (.ptr 3) = index σ addr := by
  have e : σ.ix (idx b 3) = idx b addr := by
    apply Fin.ext
    rw [idx_eq (show Small b addr from h ▸ (slot σ 3).isLt)]
    exact h
  simp only [labelAt,socket,e];rfl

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

theorem Keep.update (L : Placed b pc done prog) {j z : Nat} (hj : j=3 ∨ j=4) :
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


theorem forward (L : Placed b pc done prog) (j : Nat) (h : j < 12) (a : σ.pc.val=pc+j) :
    (next σ).pc.val = pc+(j+1) := by
  change (idx b (σ.pc.val+1)).val=_
  rw [a,idx_eq (L.room.down (by omega)),Nat.add_assoc]

theorem prefix4 (C : Codec F f) (I : InputROM b f) (H : File b)
    (L : Placed b pc done prog) (a : At σ pc addr)
    (q : Node σ addr x y l r) (z : index σ 2=0) :
    ∃ τ, Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) 4 ∧ Keep σ τ ∧
    At τ (pc+4) (addr+2) ∧ labelAt τ (.reg 4)=x ∧ labelAt τ (.ptr 3)=y := by
  have t0 : Tick C I prog ⟨σ,H⟩ (.step ⟨next σ,H⟩) 1 := by
    refine tick (j:=0) L (by decide) a.pcAt (op:=.le (.ptr 3) (.reg 2) done) rfl ?_
    change Next.step (if labelAt σ (.ptr 3) ≤ index σ 2 then _ else _) = _
    rw [indirect a.ptr,z,ite_eq_right (show ¬index σ addr ≤ 0 from by have := q.flag;omega)]
  have a1 : At (next σ) (pc+1) addr := ⟨forward L 0 (by decide) a.pcAt,a.ptr⟩
  obtain ⟨t1,a2⟩ := inc (C:=C) (I:=I) (H:=H) (j:=1) L (by decide) a1
    (q.cap.down (by omega)) rfl
  let s := Probe.set (next σ) 3 (addr+1)
  have ks : Keep σ s := (show Keep σ (next σ) from ⟨fun _ _ _ _ => rfl,rfl,rfl⟩).trans (Keep.update L (.inl rfl))
  have ds := q.copy ks
  have t2 : Tick C I prog ⟨s,H⟩ (.step ⟨Probe.set s 4 x,H⟩) 1 := by
    refine tick (j:=2) L (by decide) a2.pcAt (op:=.mov (.reg 4) (.ptr 3)) rfl ?_
    change Next.step (Probe.set s 4 (labelAt s (.ptr 3))) = _
    rw [indirect a2.ptr,ds.first]
  have a3 : At (Probe.set s 4 x) (pc+3) (addr+1) := by
    refine ⟨forward (σ:=s) L 2 (by decide) a2.pcAt,?_⟩
    rw [set_index (L.room.down (by omega)) (L.room.down (by omega)) (by decide)]
    exact a2.ptr
  obtain ⟨t3,a4⟩ := inc (C:=C) (I:=I) (H:=H) (j:=3) L (by decide) a3
    (q.cap.down (by omega)) rfl
  let u := Probe.set (Probe.set s 4 x) 3 (addr+2)
  have ku : Keep σ u :=
    (ks.trans (Keep.update L (.inr rfl))).trans (Keep.update L (.inl rfl))
  refine ⟨u,.more t0 (.more t1 (.more t2 (.one t3))),ku,a4,?_,?_⟩
  · change index (Probe.set (Probe.set s 4 x) 3 (addr+2)) 4=x
    rw [set_index (L.room.down (by omega)) (L.room.down (by omega)) (by decide)]
    exact set_ok (by rw [←q.first];exact (slot σ _).isLt)
  rw [indirect a4.ptr]
  exact (q.copy ku).second

theorem lines (L : Placed b pc done prog) (a : σ.pc.val=pc+4) :
    Lines prog σ (.reg 4) (.ptr 3) (.reg 5) (.reg 6) (pc+10) ∧
    (next (after4 σ)).pc.val=pc+9 := by
  have p5 := forward L 4 (by decide) a
  have p6 := forward L 5 (by decide) p5
  have p7 := forward L 6 (by decide) p6
  have p8 := forward L 7 (by decide) p7
  refine ⟨⟨?_,?_,?_,?_,?_⟩,forward L 8 (by decide) p8⟩
  · unfold fetch;rw [a,L.code 4 (by decide)];rfl
  · unfold fetch;rw [p5,L.code (4+1) (by decide)];rfl
  · unfold fetch;rw [p6,L.code (5+1) (by decide)];rfl
  · unfold fetch;rw [p7,L.code (6+1) (by decide)];rfl
  unfold fetch after4;rw [p8,L.code (7+1) (by decide)];rfl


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
  have k : Keep σ w := (Keep.update L (j:=3) (z:=addr+1) (.inl rfl)).trans (Keep.update L (.inl rfl))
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
  have a9 : At g (pc+9) (addr+2) := ⟨(lines L a.pcAt).2,a.ptr⟩
  obtain ⟨t9,a10⟩ := inc (C:=C) (I:=I) (H:=H) (j:=9) L (by decide) a9 (q.cap.down (by omega)) rfl
  let u := Probe.set g 3 (addr+3)
  have keep : Keep σ u := (show Keep σ g from ⟨fun _ _ _ _ => rfl,rfl,rfl⟩).trans
    (Keep.update L (.inl rfl))
  obtain ⟨w,t,k,p⟩ := advance C I H L a10 q.cap r (by have := q.gap;omega) (q.copy keep).no
  exact ⟨w,4,.more t9 t,by decide,keep.trans k,p⟩


def pivot (v : Nat → Lex P) (x y s t : Nat) := v x + v y ≤ v s + v t
instance (v : Nat → Lex P) (x y s t : Nat) : Decidable (pivot v x y s t) := by
  unfold pivot
  infer_instance

def rate (t n : Nat) := 29+940*(t+n+2+1)

theorem visit (C : Codec F f) (I : InputROM b f) (L : Placed b pc done prog) (a : At σ pc addr)
    (q : Node σ addr x y l r) (z : index σ 2=0) (p : Dense.Panel sc H m t n v)
    (hx : x<m) (hy : y<m) (hu : index σ 5<m) (hv : index σ 6<m) :
    ∃ τ J k, Run C I prog ⟨σ,H⟩ (.step ⟨τ,J⟩) k ∧ k ≤ rate t n ∧
    Keep σ τ ∧ Dense.Panel sc J m t n v ∧
    At τ pc (if pivot v x y (index σ 5) (index σ 6) then l else r) := by
  obtain ⟨s,front,keep,a4,c,d⟩ := prefix4 C I H L a q z
  have e : labelAt s (.reg 5) = index σ 5 :=
    keep.cells 5 (L.room.down (by omega)) (by decide) (by decide)
  have g : labelAt s (.reg 6) = index σ 6 :=
    keep.cells 6 (L.room.down (by omega)) (by decide) (by decide)
  obtain ⟨k,mid,fee,panel⟩ := p.branch C I (lines L a4.pcAt).1 (c.symm ▸ hx)
    (d.symm ▸ hy) (e.symm ▸ hu) (g.symm ▸ hv)
  rw [c,d,e,g] at mid
  obtain ⟨τ,j,fin,bnd,kt,res⟩ := suffix C I _ L a4 (q.copy keep)
    (pivot v x y (index σ 5) (index σ 6))
  exact ⟨τ,_,_,front.append (mid.append fin),by unfold rate;omega,keep.trans kt,panel,res⟩


inductive Wired (σ : State b f) (base m : Nat) : Nat → Tree → Prop
  | stop {j : Nat} (gap : 6 < base+j) (small : Small b (base+j)) (leaf : index σ (base+j)=0) :
      Wired σ base m (base+j) (.leaf j)
  | node {addr x y l r u v} (q : Node σ addr x y l r) (lx : x<m) (ly : y<m)
      (left : Wired σ base m l u) (right : Wired σ base m r v) :
      Wired σ base m addr (.fork x y u v)

def Tree.height : Tree → Nat
  | .leaf _ => 0
  | .fork _ _ left right => max left.height right.height+1

def Tree.run (v : Nat → Lex P) (s z : Nat) : Tree → Nat
  | .leaf j => j
  | .fork x y l r => if pivot v x y s z then l.run v s z else r.run v s z

theorem search {tree : Tree} (C : Codec F f) (I : InputROM b f)
    (L : Placed b pc done prog) (a : At σ pc addr)
    (w : Wired σ base m addr tree) (z : index σ 2=0) (p : Dense.Panel sc H m t n v)
    (hu : index σ 5<m) (hv : index σ 6<m) :
    ∃ τ J k, Run C I prog ⟨σ,H⟩ (.step ⟨τ,J⟩) k ∧ k ≤ tree.height*rate t n+1 ∧
    Keep σ τ ∧ Dense.Panel sc J m t n v ∧
    At τ done (base+tree.run v (index σ 5) (index σ 6)) := by
  have gen {u : Tree} {i} (layout : Wired σ base m i u) :
      ∀ {s : State b f} {G}, Keep σ s → At s pc i → Dense.Panel sc G m t n v →
      ∃ τ J k, Run C I prog ⟨s,G⟩ (.step ⟨τ,J⟩) k ∧ k ≤ u.height*rate t n+1 ∧
      Keep σ τ ∧ Dense.Panel sc J m t n v ∧
      At τ done (base+u.run v (index σ 5) (index σ 6)) := by
    induction layout with
    | @stop j gap small leaf =>
      intro s G keep pos panel
      have alive : index s 2=0 := (keep.cells 2 (L.room.down (by omega)) (by decide) (by decide)).trans z
      have flag := (keep.cells _ small (by omega) (by omega)).trans leaf
      have fin : Tick C I prog ⟨s,G⟩ (.step ⟨go s done,G⟩) 1 := by
        refine tick (j:=0) L (by decide) pos.pcAt (op:=.le (.ptr 3) (.reg 2) done) rfl ?_
        change Next.step (if labelAt s (.ptr 3) ≤ index s 2 then _ else _) = _
        rw [indirect pos.ptr,flag,alive,ite_eq_left (by decide)]
      exact ⟨_,_,1,.one fin,by simp [Tree.height],⟨keep.cells,keep.field,keep.out⟩,
        panel,idx_eq L.exit,pos.ptr⟩
    | @node addr x y l r u w q hx hy _ _ yes no =>
      intro s G keep pos panel
      have eq5 := keep.cells 5 (L.room.down (by omega)) (by decide) (by decide)
      have eq6 := keep.cells 6 (L.room.down (by omega)) (by decide) (by decide)
      have eq2 := keep.cells 2 (L.room.down (by omega)) (by decide) (by decide)
      obtain ⟨a',J,k,front,bnd,mid,P',atNext⟩ := visit C I L pos (q.copy keep)
        (eq2.trans z) panel hx hy (by rwa [eq5]) (by rwa [eq6])
      rw [eq5,eq6] at atNext
      rw [Tree.height,Tree.run,Nat.succ_mul]
      split at atNext
      next e =>
        rw [ite_eq_left e]
        obtain ⟨τ,Q,c,run,fee,kept,doneP,found⟩ := yes (keep.trans mid) atNext P'
        have := Nat.mul_le_mul_right (rate t n) (Nat.le_max_left u.height w.height)
        exact ⟨τ,Q,_,front.append run,by omega,kept,doneP,found⟩
      next e =>
        rw [ite_eq_right e]
        obtain ⟨τ,Q,c,run,fee,kept,doneP,found⟩ := no (keep.trans mid) atNext P'
        have := Nat.mul_le_mul_right (rate t n) (Nat.le_max_right u.height w.height)
        exact ⟨τ,Q,_,front.append run,by omega,kept,doneP,found⟩
  exact gen w Keep.refl a p

#print axioms search
#print axioms visit
#print axioms prefix4
#print axioms suffix
end WordRAM.Native.Threaded
