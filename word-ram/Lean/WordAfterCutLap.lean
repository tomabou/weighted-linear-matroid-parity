import WordAfterCutStroke
namespace WordRAM.Native.Pane.AfterCut.Roll
open WordRAM WordRAM.Native Ordinary Low32
open WordRAM.Native.Probe (index Lines)
open WordBootAuxCPU (atPC)
open WordAudit.Foreign.Weave
open _root_.WordRAM.Native.Low32.Flat.Trie.Band (Tree)
set_option maxRecDepth 9000
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {F:Type} [Lean.Grind.Field F] [DecidableEq F] {b f pc h i z N P fee top x tip p n a D K :Nat}
  {C:Codec F f} {I:InputROM b f} {σ τ:State b f} {H J:File b} {prog:List Code}
  {s t:Slots} {rev:Bool} {xs:List Nat} {name block:Nat→Nat}

def cycle (pc:Nat):List Code:=
  [.ordinary (.le (.reg 26) (.reg 21) (pc+31))]++(single (pc+1)++[.ordinary (.jump pc)])

theorem cycleLen (pc:Nat):(cycle pc).length=31:=rfl

structure Items (σ:State b f) (H:File b) (D N a top tip p K:Nat) (rev:Bool)
    (name block:Nat→Nat) (xs:List Nat):Prop where
  lo:26<D
  ptr:D+15*N≤a
  len:a+xs.length≤D+16*N
  beginAt:index σ 21=a
  endAt:index σ 26=a+xs.length
  order:∀j i,xs[j]?=some i→index σ (a+j)=address D N (name i)
  label:∀i∈xs,index σ (address D N (name i)+2)=name i
  size:∀i∈xs,name i<N
  source:∀i∈xs,Source H.main top tip (name i) i rev
  names:Names H.main top tip p rev
  data:∀i∈xs,get H.main .gram 8 0 i=(block i+1:Nat)
  keys:∀i∈xs,block i<K+2*N
  old:∀i∈xs,block i<K→index σ (address D N (name i))=block i
  distinct:∀i∈xs,∀j∈xs,name i=name j→i=j

theorem Items.next (u:Items σ H D N a top tip p K rev name block (x::xs))
    (g:Stroke σ τ H J (address D N (name x)) (block x) n a)
    (sp:Small b (D+16*N)) :
    Items τ J D N (a+1) top tip p K rev name block xs:=by
  have lo:=u.lo
  have at0:=u.ptr
  have at1:=u.len
  rw [List.length_cons] at at1
  have v:=u.size x (by simp)
  have c:=u.endAt
  rw [List.length_cons] at c
  refine ⟨lo,by omega,by omega,g.next,?_,?_,?_,fun i m=>u.size i (List.mem_cons_of_mem _ m),?_,?_,?_,
    fun i m=>u.keys i (List.mem_cons_of_mem _ m),?_,
    fun i m j k=>u.distinct i (List.mem_cons_of_mem _ m) j (List.mem_cons_of_mem _ k)⟩
  · rw [g.frame _ (sp.down (by omega)) (by decide) (by unfold address;omega)];omega
  · intro j i eq
    have ij:j<xs.length:=(List.getElem?_eq_some_iff.mp eq).choose
    rw [g.frame _ (sp.down (by omega)) (by omega) (by unfold address;omega),Nat.add_assoc,Nat.add_comm 1 j]
    exact u.order (j+1) i eq
  · intro i m
    have sz:=u.size i (List.mem_cons_of_mem _ m)
    rw [g.frame _ (sp.down (by unfold address;omega)) (by unfold address;omega) (by unfold address;omega)]
    exact u.label i (List.mem_cons_of_mem _ m)
  · rw [g.signed.main];exact fun i m=>u.source i (List.mem_cons_of_mem _ m)
  · rw [g.signed.main];exact u.names
  · rw [g.signed.main];exact fun i m=>u.data i (List.mem_cons_of_mem _ m)
  intro i mi lt
  have m:=List.mem_cons_of_mem x mi
  have sz:=u.size _ m
  by_cases q:i=x
  · subst i;exact g.value
  have ne:name i≠name x:=fun e=>q (u.distinct _ m x (by simp) e)
  rw [g.frame _ (sp.down (by unfold address;omega)) (by unfold address;omega) (by unfold address;omega)]
  exact u.old _ m lt

theorem prepend {υ:State b f} {L:File b}
    (u:Items σ H D N a top tip p K rev name block (x::xs))
    (g:Stroke σ τ H J (address D N (name x)) (block x) n a)
    (v:Writeback τ υ J L D N (n+6) name block xs)
    (sp:Small b (D+16*N)) : Writeback σ υ H L D N n name block (x::xs):=by
  refine ⟨?_,?_,g.signed.trans v.signed,?_,v.data.trans g.data,v.out.trans g.out⟩
  · intro i m
    rcases List.mem_cons.mp m with rfl|m
    · by_cases mem:i∈xs
      · exact v.body i mem
      have sz:=u.size i (by simp)
      have lo:=u.lo
      rw [v.frame _ (sp.down (by unfold address;omega)) (by unfold address;omega) ?_]
      · exact g.value
      intro j mj eq
      have t:=u.distinct i (by simp) j (List.mem_cons_of_mem _ mj) (by unfold address at eq;omega)
      exact mem (t.symm ▸ mj)
    exact v.body _ m
  · intro j m lo ne
    rw [v.frame _ m lo (fun i mi=>ne _ (List.mem_cons_of_mem _ mi))]
    exact g.frame _ m lo (ne _ (by simp))
  rw [List.length_cons,show n+6*(xs.length+1)=n+6+6*xs.length by omega]
  exact v.cap

theorem cycleRun (site:Lines b pc (cycle pc) prog)
    (u:Items σ H D N a top tip p K rev name block xs)
    (room:Small b (top+1)) (free:Small b (tip+1))
    (ready:atReg H.env .terms (2*N:Nat)) (eligible:index σ 17=K) (fit:K+2*N≤n) (c:Const H.env)
    (base:index σ 25=P) (tree:Tree P (2*N) K σ)
    (below:D+16*N≤P) (dim:D+16*N≤n) (cap:Capped (index σ) n) (sp:Small b (n+6*xs.length)):
    ∃τ J q,Run C I prog (atPC σ H pc) (.step (atPC τ J (pc+31))) q ∧
      q≤(cost (2*N)+2)*xs.length+1 ∧ Writeback σ τ H J D N n name block xs:=by
  induction xs generalizing a n σ H with
  | nil =>
    have capPc:Small b (pc+31):=site.cap
    have test:=WordBootAuxCPU.leAt (C:=C) (I:=I) (σ:=σ) (H:=H) (a:=26) (c:=21) (dest:=pc+31)
      (capPc.down (show pc≤pc+31 by omega)) (site.line 0 (by rw [cycleLen];decide))
    rw [ite_eq_left (show labelAt σ (.reg 26)≤labelAt σ (.reg 21) from
      Nat.le_of_eq (u.endAt.trans u.beginAt.symm))] at test
    exact ⟨σ,H,1,.one test,by simp,by simp,fun _ _ _ _=>rfl,⟨rfl,rfl,fun _ _ _ _=>rfl⟩,by simpa using cap,rfl,rfl⟩
  | cons x xs ih =>
    have capPc:Small b (pc+31):=site.cap
    have test:=WordBootAuxCPU.leAt (C:=C) (I:=I) (σ:=σ) (H:=H) (a:=26) (c:=21) (dest:=pc+31)
      (capPc.down (show pc≤pc+31 by omega)) (site.line 0 (by rw [cycleLen];decide))
    have gt:index σ 21<index σ 26:=by rw [u.beginAt,u.endAt,List.length_cons];omega
    change labelAt σ (.reg 21)<labelAt σ (.reg 26) at gt
    rw [ite_eq_right (Nat.not_le_of_gt gt)] at test
    have slab:Small b (D+16*N):=tree.room.down (by omega)
    have sz:=u.size x (by simp)
    have lo:=u.lo
    have low:26<address D N (name x):=by unfold address;omega
    have high:address D N (name x)<P:=by unfold address;omega
    rw [List.length_cons] at sp
    have first:Lines b (pc+1) (single (pc+1)) prog:=by
      have gaps:=Consult.Track.Sweep.split (show Lines b pc
        ([Code.ordinary (.le (.reg 26) (.reg 21) (pc+31))]++(single (pc+1)++[.ordinary (.jump pc)])) prog from site)
      exact (Consult.Track.Sweep.split gaps.2).1
    obtain ⟨τ,J,q,go,bill,stroke⟩:=singleRun (C:=C) (I:=I) first u.beginAt (u.order 0 x rfl) low
      (u.label x (by simp)) u.names (u.source x (by simp)) room free (u.data x (by simp)) (u.keys x (by simp))
      (u.old x (by simp)) eligible fit ready c base tree high (by omega) cap (sp.down (by omega))
    have back:=WordBootAuxCPU.jumpAt (C:=C) (I:=I) (σ:=τ) (H:=J) (dest:=pc)
      (capPc.down (show pc+30≤pc+31 by omega)) (site.line 30 (by rw [cycleLen];decide))
    have fresh:Tree P (2*N) K τ:=by
      refine ⟨tree.low,tree.room,?_,?_⟩
      · intro j m;rw [stroke.frame _ (tree.room.down (by omega)) (by omega) (by omega)];exact tree.node j m
      intro j m;rw [stroke.frame _ (tree.room.down (by omega)) (by omega) (by omega)];exact tree.leaf j m
    have anchor:index τ 17=K:=(stroke.frame _ (c.space.down (by decide)) (by decide) (by omega)).trans eligible
    have origin:index τ 25=P:=(stroke.frame _ (c.space.down (by decide)) (by decide) (by omega)).trans base
    obtain ⟨υ,L,k,run,fee,f⟩:=ih (u.next stroke slab) (stroke.signed.num ready) anchor (by omega)
      (stroke.signed.cfg c) origin fresh (by omega) stroke.cap (sp.down (by omega))
    refine ⟨υ,L,_,Run.more test (go.append (.more back run)),?_,prepend u stroke f slab⟩
    rw [List.length_cons,Nat.mul_succ];omega

#print axioms cycleRun
end WordRAM.Native.Pane.AfterCut.Roll
