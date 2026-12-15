import WordThreadPick
import WordSpotNegative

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

def ins (pc done hit : Nat) : List Code :=
  [.ordinary (.le (.ptr 3) (.reg 2) done),
   .ordinary (.inc (.reg 3) (.reg 3)),
   .ordinary (.mov (.reg 4) (.ptr 3)),
   .ordinary (.inc (.reg 3) (.reg 3)),
   .prepare (Virtual.reverse3 (.ptr 3) (.reg 5) (.reg 6) (.reg 6)),
   .branch WordRAM.Alias.digitRow WordRAM.Alias.compareGram (pc+7),.ordinary (.jump (pc+10)),
   .prepare (Virtual.triple (.ptr 3) (.reg 5) (.reg 6) (.reg 6)),
   .branch WordRAM.Alias.digitRow WordRAM.Alias.compareGram hit,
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




def charge (R w : Nat) := 550+4854*R+418*w

def found (τ : State b f) (hit x y : Nat) := τ.pc.val=hit ∧ labelAt τ (.reg 4)=x ∧ labelAt τ (.ptr 3)=y

open ParityGuard ForestLine.Executable PortChart.Exit.RoundState.Rotor
open WordClockMin (pair)
open Alarm (Quote Label Ground)
variable {a : Sheet F P} {inp : Input F P} {K:Nat}

structure Panel (H:File b) (m R w K:Nat) (M:Nat→Int) (V:Store):Prop where
  table:Virtual.Table H V M m R w K
  size:Small b (8*K)
  room:Room b 8 1 16 w

def Joint (sc:Scalars P) (inp:Input F P) (a:Sheet F P) (R w:Nat)
    (M:Nat→Int) (V:Store) (m i j k:Nat) (X:ParityPrice.Lex P):Prop :=
  ∃Y L D dec,Quote sc inp a Y L D ∧
    (WordRAM.order R w).filterMap dec=(Ground inp).reverse ∧
    (∀ c n,dec c=some n → n∈Ground inp) ∧
    Label sc (Ground inp) V M dec m i L ∧
    Label sc (Ground inp) V M dec m j D ∧
    Bias.Focused sc inp a V M dec m k ∧ 0<k ∧
    (Y≤ -WordClockMin.o a ↔ X≤0) ∧ (-WordClockMin.o a≤Y ↔ -X≤0)

theorem visit (C : Codec F f) (I : InputROM b f) (L : Placed b pc done hit prog)
    (entry : At σ pc addr) (q : Node σ addr x y l r) (z : index σ 2=0)
    (p : Panel H m R w K M V)
    (_hx : x<m) (_hy : y<m) (_hu : index σ 5<m) (_hv : index σ 6<m)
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


open WordFredman

#print axioms visit
end WordRAM.Native.Spot
