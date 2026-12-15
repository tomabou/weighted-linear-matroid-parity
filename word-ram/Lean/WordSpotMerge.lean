import WordClockSortRun
import WordSpotQuote
/-! Reuse the existing paired-run merge machine, but allow the two
orientations of active senders in the same run. -/
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open ParityPriceRead (Enc)
open WordRAM
open WordGram (Terms combination)
variable {m k j i r w b v:Nat} {mem:Mem b} {ρ:Env b}

namespace Clock
open WordRAM.Native WordRAM.Ordinary WordRAM.Native.Alarm WordRAM.Native.Stitch WordPairMachine
variable {M : Nat→Int} {K : Nat} {lane sideBit : Bool}
variable {saved:Mem b}
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:ParityPrice.Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}



def united (x:Sheet F P):List Nat:=x.line.desk.domain .plus

theorem admit {i:Nat} (h:i∈united x):i∈raw x true ((WordClockMin.task x).g.pos i):=by
  obtain ⟨mi,pl⟩:=List.mem_filter.mp h
  have e:WordClockMin.role x i=.plus:=_root_.of_decide_eq_true pl
  exact List.mem_filter.mpr ⟨mi,by
    simp only [admitted,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
    exact ⟨⟨True.intro,.inl e⟩,pl⟩⟩

structure Broadcast (x:Sheet F P) (H:File b) (name:Nat→Nat)
    (mapping:Coord→Option Nat) (m r w n K:Nat) (V:Store) (M:Nat→Int) (sc:Scalars P) : Prop where
  table : Virtual.Table H V M m r w K
  stored : ∀ i∈united x,
    Alarm.Label sc (List.range n) V M mapping m (name i) (quoteKey sc x true i)
  order : (WordRAM.order r w).filterMap mapping=(List.range n).reverse
  covers : ∀ c j,mapping c=some j → j∈List.range n
  size : Small b (8*K)
  room : Room b 8 1 16 w

theorem dispatch (eq:Broadcast x H name mapping m r w (grand u) K V M sc)
    (src:ReadyClock sc u x) (mi:i∈united x) (mv:v∈united x)
    (l:labelAt σ (.ptr 6)=name i) (p:labelAt σ (.ptr 7)=name v)
    (target:Nat) (a0:WordRAM.Native.fetch prog σ=.capture .outer (.ptr 6))
    (a1:WordRAM.Native.fetch prog (next σ)=.capture .inner (.ptr 7))
    (a2:WordRAM.Native.fetch prog (next (next σ))=.prepare branches)
    (a3:WordRAM.Native.fetch prog (next (next (next σ)))=.branch Alias.digitRow Alias.compareGram target) :
    ∃H' t,Run C I prog ⟨σ,H⟩
      (.step ⟨if bankKey x true i≤bankKey x true v
        then go (next (next (next σ))) target else next (next (next (next σ))),H'⟩) t ∧
      Broadcast x H' name mapping m r w (grand u) K V M sc ∧
      t≤unit r w := by
  let A:File b:={H with env:=bind H.env .outer (name i)}
  let B:File b:={A with env:=bind A.env .inner (name v)}
  have e₀:WordRAM.Native.Tick C I prog ⟨σ,H⟩ (.step ⟨next σ,A⟩) 3:=by
    unfold WordRAM.Native.Tick
    simp only [a0]
    have e:=Do.capture (C:=C) (I:=I) (σ:=σ) (H:=H) .outer (.ptr 6)
    rw [l] at e
    exact e
  have e₁:WordRAM.Native.Tick C I prog ⟨next σ,A⟩ (.step ⟨next (next σ),B⟩) 3:=by
    unfold WordRAM.Native.Tick
    simp only [a1]
    have e:=Do.capture (C:=C) (I:=I) (σ:=next σ) (H:=A) .inner (.ptr 7)
    have t:labelAt (next σ) (.ptr 7)=name v:=p
    rw [t] at e
    exact e
  have ready : Virtual.Table B V M m r w K :=
    eq.table.env (ρ:=B.env) eq.table.br eq.table.bw
  obtain ⟨α,u₁⟩:=keyThin src (admit mi)
  obtain ⟨β,u₂⟩:=keyThin src (admit mv)
  let s := next (next σ)
  have one : Alarm.Label sc (Ground u) V M mapping m (labelAt s (.ptr 6)) (quoteKey sc x true i) := by
    rw [show labelAt s (.ptr 6)=name i from l];exact eq.stored i mi
  have two : Alarm.Label sc (Ground u) V M mapping m (labelAt s (.ptr 7)) (quoteKey sc x true v) := by
    rw [show labelAt s (.ptr 7)=name v from p];exact eq.stored v mv
  have left := one.exactAux u₁ eq.covers
  have right := two.exactAux u₂ eq.covers
  have av := Piece.mk u₁.1 one.main
  have bv := Piece.mk u₂.1 two.main
  have q := ((av.add bv).add bv.neg).add bv.neg
  have present : ∀ j∈[Adr.ptr 6,.ptr 7,.ptr 7,.ptr 7],0<labelAt s j ∧ labelAt s j<m := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self]
    rintro _ (rfl|rfl)
    · exact ⟨one.pos,one.live⟩
    exact ⟨two.pos,two.live⟩
  obtain ⟨n,run,lim,end'⟩ := ready.quad (C:=C) (I:=I) (σ:=s) (.ptr 6) (.ptr 7)
    (.ptr 7) (.ptr 7) target a2 a3 eq.order left right right right q
    (fun j _ => by have := u₁.2 j;have := u₂.2 j;dsimp only;omega) present eq.size eq.room
  have cond : quoteKey sc x true i+quoteKey sc x true v+ -quoteKey sc x true v+ -quoteKey sc x true v ≤ 0 ↔
      bankKey x true i≤bankKey x true v := by rw [←quoteKey_le sc];grind only
  simp only [cond] at run
  exact ⟨_,_,.more e₀ (.more e₁ run),
    ⟨end',eq.stored,eq.order,eq.covers,eq.size,eq.room⟩,by unfold unit;omega⟩


end Clock
namespace Clock.Merge
open WordRAM.Native WordRAM.Ordinary WordRAM.Native.Alarm
variable {M : Nat→Int} {K : Nat}
variable {top c g d f:Nat} {name:Nat→Nat}
   {mapping:Coord→Option Nat} {V:Store}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}
open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q n:Nat} {τ:State b f} {xs ys:List Nat}

theorem bilateral (L:Lines b pc (code pc done) prog) (atPc:σ.pc.val=pc)
    (l:index σ 6<index σ 9) (rgt:index σ 7<index σ 10) (cap:10<index σ 8)
    (eq:Broadcast x H name mapping m r w (grand u) K V M sc)
    (src:ReadyClock sc u x) (mi:i∈united x) (mv:v∈united x)
    (li:labelAt σ (.ptr 6)=name i) (lv:labelAt σ (.ptr 7)=name v) :
    ∃H' t,Run C I prog ⟨σ,H⟩ (.step ⟨pushed σ (side x true i v) pc,H'⟩) t ∧
      Broadcast x H' name mapping m r w (grand u) K V M sc ∧ t≤7+unit r w := by
  have lim:Small b (pc+15):=L.cap
  let a:=next (next σ)
  have t2:a.pc.val=pc+2:=nextpc (nextpc atPc (lim.down (by omega))) (lim.down (by omega))
  have t3:(next a).pc.val=pc+3:=nextpc t2 (lim.down (by omega))
  have t4:(next (next a)).pc.val=pc+4:=nextpc t3 (lim.down (by omega))
  have t5:(next (next (next a))).pc.val=pc+5:=nextpc t4 (lim.down (by omega))
  have t6:(next (next (next (next a)))).pc.val=pc+6:=nextpc t5 (lim.down (by omega))
  obtain ⟨Y,n,go',stable,fee⟩:=dispatch (C:=C) (I:=I) (prog:=prog) (σ:=a) eq src mi mv li lv (pc+11)
    (by unfold WordRAM.Native.fetch;rw [t2,L.line 2 (show 2<15 by decide)];rfl)
    (by unfold WordRAM.Native.fetch;rw [t3,L.line 3 (show 3<15 by decide)];rfl)
    (by unfold WordRAM.Native.fetch;rw [t4,L.line 4 (show 4<15 by decide)];rfl)
    (by unfold WordRAM.Native.fetch;rw [t5,L.line 5 (show 5<15 by decide)];rfl)
  have e:= (live L atPc l rgt).append go'
  by_cases yes:bankKey x true i≤bankKey x true v
  · rw [side,ite_eq_left yes]
    rw [ite_eq_left yes] at e
    exact ⟨Y,_,push_ready (src:=6) L e cap (.inl rfl),stable,by omega⟩
  rw [side,ite_eq_right yes]
  rw [ite_eq_right yes] at e
  let τ:=next (next (next (next a)))
  have f:=tick₆ (H:=Y) (C:=C) (I:=I) (σ:=τ) L t6
  have test:¬index τ 10≤index τ 7:=Nat.not_le_of_gt rgt
  rw [ite_eq_right test] at f
  have id:next τ=go σ (cellPC 7 pc):=stepEq (nextpc t6 (lim.down (by omega))) rfl rfl rfl
  rw [id] at f
  exact ⟨Y,_,push_ready (src:=7) L (e.append (.one f)) cap (.inr rfl),stable,by omega⟩



theorem combine (L:Lines b pc (code pc done) prog) (exit:Small b done)
    (src:ReadyClock sc u x)
    (atPc:σ.pc.val=pc) (cap:10<index σ 8) (space:Small b (index σ 8+n))
    (eq:Broadcast x H name mapping m r w (grand u) K V M sc)
    (length:xs.length+ys.length=n)
    (P:Deck σ 6 name xs n) (Q:Deck σ 7 name ys n)
    (h:xs⊆united x) (g:ys⊆united x) :
    ∃τ Y cost, Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) cost ∧
      Done σ τ done n name (xs.merge ys (compareBy (bankKey x true))) ∧
      Broadcast x Y name mapping m r w (grand u) K V M sc ∧
      cost≤mergeFee r w n := by
  have lim:Small b (pc+15):=L.cap
  have pc0:Small b pc:=lim.down (by omega)
  let le:=compareBy (bankKey x true)
  induction n generalizing xs ys σ H with
  | zero =>
    have l:xs=[]:=List.length_eq_zero_iff.mp (by omega)
    have r:ys=[]:=List.length_eq_zero_iff.mp (by omega)
    subst xs;subst ys
    have left:index σ 9≤index σ 6:=Nat.le_of_eq P.stop.symm
    have right:index σ 10≤index σ 7:=Nat.le_of_eq Q.stop.symm
    refine ⟨_,_,_,both_over L atPc left right,⟨idx_eq exit,?_,rfl,fun _ _ _ _ _ _=>rfl,rfl,rfl⟩,
      eq,by simp [mergeFee]⟩
    simp [Loaded]
  | succ n ih =>
    have dest:Small b (index σ 8+1):=space.down (by omega)
    have extend (s i:Nat) (Y:File b) (cost:Nat) (hs:s=6 ∨ s=7)
        (path:Run C I prog ⟨σ,H⟩ (.step ⟨pushed σ s pc,Y⟩) cost)
        (state:Broadcast x Y name mapping m r w (grand u) K V M sc)
        (fee:cost≤7+unit r w) (cell:labelAt σ (.ptr s)=name i)
        (ok:Small b (index σ s+1)) (rs ts:List Nat)
        (splitX:xs=xs.take (if 6=s then 1 else 0)++rs)
        (splitY:ys=ys.take (if 7=s then 1 else 0)++ts)
        (lx:xs.length=rs.length+(if 6=s then 1 else 0))
        (ly:ys.length=ts.length+(if 7=s then 1 else 0))
        (answer:xs.merge ys le=i::rs.merge ts le) :
        ∃τ Z total,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Z⟩) total ∧
          Done σ τ done (n+1) name (xs.merge ys le) ∧
          Broadcast x Z name mapping m r w (grand u) K V M sc ∧
          total≤mergeFee r w (n+1) := by
      have st:=written pc0 cap hs ok dest cell
      have p':=P.advance (.inl rfl) st cap splitX lx
      have q':=Q.advance (.inr rfl) st cap splitY ly
      have hd:=st.moved
      have next:Small b (index (pushed σ s pc) 8+n):=by
        rw [hd,show index σ 8+1+n=index σ 8+(n+1) by omega]
        exact space
      have len:rs.length+ts.length=n:=by rcases hs with rfl|rfl <;> simp at lx ly <;> omega
      have hr:rs⊆united x:=by
        intro y z
        apply h
        rw [splitX]
        exact List.mem_append_right _ z
      have ht:ts⊆united x:=by
        intro y z
        apply g
        rw [splitY]
        exact List.mem_append_right _ z
      obtain ⟨τ,Z,t,run,out,kept,charge⟩:=ih st.head (by omega) next state len p' q' hr ht
      rw [answer]
      refine ⟨τ,Z,_,path.append run,out.extend st cap,kept,?_⟩
      unfold mergeFee at charge ⊢
      rw [Nat.succ_mul];omega
    cases xs with
    | nil =>
      cases ys with
      | nil => simp at length
      | cons v vs =>
        have right:index σ 7<index σ 10:=by
          have e:=Q.stop;rw [List.length_cons,show 7+3=10 by decide] at e; omega
        have left:index σ 9≤index σ 6:=Nat.le_of_eq P.stop.symm
        exact extend 7 v H 6 (.inr rfl) (right_only L atPc left right cap) eq
          (by omega) Q.head Q.small [] vs rfl rfl rfl rfl (by simp)
    | cons i is =>
      have left:index σ 6<index σ 9:=by
        have e:=P.stop;rw [List.length_cons,show 6+3=9 by decide] at e;omega
      cases ys with
      | nil =>
        have right:index σ 10≤index σ 7:=Nat.le_of_eq Q.stop.symm
        exact extend 6 i H 6 (.inl rfl) (left_only L atPc left right cap) eq
          (by omega) P.head P.small is [] rfl rfl rfl rfl (by simp)
      | cons v vs =>
        have right:index σ 7<index σ 10:=by
          have e:=Q.stop;rw [List.length_cons,show 7+3=10 by decide] at e;omega
        obtain ⟨Y,cost,run,e,t⟩:=bilateral (C:=C) (I:=I) L atPc left right cap eq src
          (h List.mem_cons_self) (g List.mem_cons_self) P.head Q.head
        by_cases yes:bankKey x true i≤bankKey x true v
        · rw [side,ite_eq_left yes] at run
          exact extend 6 i Y cost (.inl rfl) run e t P.head P.small is (v::vs) rfl rfl rfl rfl
            (by rw [List.merge];simp [le,compareBy,yes])
        rw [side,ite_eq_right yes] at run
        exact extend 7 v Y cost (.inr rfl) run e t Q.head Q.small (i::is) vs rfl rfl rfl rfl
          (by rw [List.merge];simp [le,compareBy,yes])


#print axioms combine
end Clock.Merge
end WordAudit
