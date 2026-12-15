import WordHighDeck
namespace WordRAM.Native.Virtual.Feed
open Ordinary WordGram Lean.Grind
open WordRAM.Alias (Registry)
open WordWide (lit)
open WordBootAuxCPU (atPC jumpAt)
open WordBootGate (save ownEnv)
open WordBootWeightAbs (compAt)
open WordBootWeightInit (litAt)
open Low32 (Const)
set_option linter.unusedSectionVars false
set_option maxRecDepth 6400
set_option maxHeartbeats 1600000
variable {b f r w m i j n K s p N t l q : Nat} {ρ : Env b} {h g : Mem b}
  {F : Type} [Lean.Grind.Field F] [DecidableEq F]
  {H D J : File b} {σ : State b f} {C : Codec F f} {I : InputROM b f} {prog : List Code}
  {L R : Nat→Nat} {V:Store} {M:Nat→Int}


open Low32.Chrono Low32.Chrono.Tint
open Low32.Ingest (bit dir)
open ParityCode ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordOrbit.Address (axes)
open WordClockMin (role)
open WordOrbit.Raw.Affine (boss)
open Centers (addressPair)
variable {P:Type} [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {x:Sheet F P} {sc:Scalars P} {u:Input F P} {z:Nat→Nat} {base:Nat}
  {e e':Expr} {a:Bool} {b₁ b₂:Int}

variable {A:Map}

open WordBootGate (captureAt)
open Probe (index Lines)
def init:List Code:=
  [.capture .ti (.reg 19),.capture .tj (.reg 20),.lit .labels 1,.lit .scale (-1),
   .compute false .terms (.add endE (.reg .labels)),.compute false .old (.reg .hit)]
def script (pc:Nat):List Code:=Direct.body++init++[.execute false make]++code (pc+11)

theorem length (pc:Nat):(script pc).length=18:=rfl

theorem arm (front tail:List Code) (pc:Small b (front.length+5))
    (state:StateOf H V M m r w K id (fun _=>0) m)
    (pos:atReg H.env .hit m) (room:Small b 66)
    (num:index σ 19=N) (start:index σ 20=p) (size:Small b (rows p N)):
    ∃D,Run C I (front++init++tail) (atPC σ H front.length)
      (.step (atPC σ D (front.length+6))) 20 ∧ StateOf D V M m r w K id (fun _=>0) m ∧
      Window D.env p N ∧ atReg D.env .hit m ∧ atReg D.env .old m ∧
      D.main=H.main ∧ D.aux=H.aux ∧ D.env .blk=H.env .blk ∧ D.env .dig=H.env .dig:=by
  let U:=save H .ti N
  let Y:=save U .tj p
  let Z:=save Y .labels 1
  let Q:=save Z .scale (-1)
  let X:=save Q .terms (rows p N)
  let D:=save X .old m
  have ent (k:Nat) (hk:k<6):=WordBootCell.embedded front init tail k hk
  have ok (k:Nat) (hk:k<6):=pc.down (show front.length+k≤front.length+5 by omega)
  have t0:=captureAt (C:=C) (I:=I) (σ:=σ) (H:=H) (dst:=.ti) (a:=.reg 19) (ok 0 (by decide)) (ent 0 (by decide))
  have t1:=captureAt (C:=C) (I:=I) (σ:=σ) (H:=U) (dst:=.tj) (a:=.reg 20) (ok 1 (by decide)) (ent 1 (by decide))
  rw [show labelAt σ (.reg 19)=N from num] at t0
  rw [show labelAt σ (.reg 20)=p from start] at t1
  have f1:Fits b 1:=room.down (by decide)
  have fm:Fits b (-1):=room.down (by decide)
  have t2:=litAt (C:=C) (I:=I) (σ:=σ) (H:=Y) (dst:=.labels) (ok 2 (by decide)) (ent 2 (by decide)) f1
  have t3:=litAt (C:=C) (I:=I) (σ:=σ) (H:=Z) (dst:=.scale) (ok 3 (by decide)) (ent 3 (by decide)) fm
  have max:Small b (p+2*N+1):=size
  have ti:atReg Q.env .ti N:=ownEnv H .ti (nat_fits (max.down (by omega)))
  have tj:atReg Q.env .tj p:=ownEnv U .tj (nat_fits (max.down (by omega)))
  have cn:Const Q.env:=⟨ownEnv Y .labels f1,ownEnv Z .scale fm,room⟩
  have ex:Eval Q.main Q.env (.add endE (.reg .labels)) (rows p N) 7:=by
    rw [show rows p N=p+N+N+1 by unfold rows;omega,Int.natCast_add,Int.natCast_add,Int.natCast_add]
    exact .add (.add (.add (var_read tj) (var_read ti) (max.down (by omega)))
      (var_read ti) (max.down (by omega))) (var_read cn.one) (max.down (by omega))
  have t4:=compAt (C:=C) (I:=I) (σ:=σ) (H:=Q) (r:=.terms) (ok 4 (by decide)) (ent 4 (by decide)) ex ex.fits
  have t5:=compAt (C:=C) (I:=I) (σ:=σ) (H:=X) (r:=.old) pc (ent 5 (by decide)) (var_read pos) pos.fit
  have tb:=state.store
  exact ⟨D,.more t0 (.more t1 (.more t2 (.more t3 (.more t4 (.one t5))))),
    ⟨⟨tb.br,tb.bw,tb.aux,tb.main,tb.norm,tb.size⟩,state.tags,state.aux⟩,
    ⟨⟨cn.one,cn.neg,cn.space⟩,ti,tj,ownEnv Q .terms ex.fits⟩,pos,ownEnv X .old pos.fit,rfl,rfl,rfl,rfl⟩

theorem install (rd:Ready sc u x) (loc:Slots H.main N m x A)
    (tb:TripleTable H V M m r w K) (pos:atReg H.env .hit m) (room:Small b 66)
    (num:index σ 19=N) (start:index σ 20=p) (size:Small b (rows p N)) (lo:m≤p)
    (front tail:List Code) (pc:Small b (front.length+17)):
    ∃D d L R,Run C I (front++script front.length++tail)
      (atPC σ H front.length) (.step (atPC σ D (front.length+18))) d ∧
      d≤512+26*m+273*rows p N+2300*N ∧ StateOf D V M m r w K L R (rows p N) ∧ Supply x A m p N L R ∧
      Register D m (rows p N) (rows p N) ∧ keep H.main D.main ∧ D.aux .gram=H.aux .gram ∧
      D.env .blk=H.env .blk ∧ D.env .dig=H.env .dig:=by
  let f₁:=front++Direct.body
  let f₂:=f₁++init
  let rest:=[Code.execute false make]++code (front.length+11)++tail
  have e₁:f₁.length=front.length+4:=by unfold f₁;rw [List.length_append];rfl
  have e₂:f₂.length=front.length+10:=by unfold f₂;rw [List.length_append,e₁];rfl
  have lines:Lines b front.length Direct.body (front++Direct.body++(init++rest)):=
    ⟨pc.down (show front.length+4≤front.length+17 by omega),
      fun j hj=>WordBootCell.embedded _ _ _ j hj⟩
  have pc':(go σ front.length).pc.val=front.length:=idx_eq (pc.down (by omega))
  obtain ⟨Y,t₀,v,hit,gr,aux,env⟩:=Direct.execute (C:=C) (I:=I) lines pc' tb pos
    (room.down (by decide)) (Nat.zero_lt_of_lt loc.value)
  change Run C I _ (atPC σ H front.length) (.step (atPC σ Y (front.length+4))) _ at t₀
  obtain ⟨E,t₁,st,w,c,l,a,d,bk,dg⟩:=arm (C:=C) (I:=I) f₁ rest (pc.down (by rw [e₁];omega))
    v hit room num start size
  have ev:E.main .gram=H.main .gram:=by rw [a,gr]
  have loc':Slots E.main N m x A:=loc.move (by unfold keep get;rw [ev];intros;rfl) room
  obtain ⟨D,q,L,R,t₂,fee,r,u,b,s,j,wf⟩:=lift (C:=C) (I:=I) (σ:=σ) rd loc' w lo c l st
    f₂ tail (pc.down (by rw [e₂]))
  rw [e₁] at t₁
  rw [e₂] at t₂
  simp only [script,f₂,f₁,rest,List.append_assoc] at t₀ t₁ t₂ ⊢
  refine ⟨D,_,L,R,t₀.append (t₁.append t₂),by omega,r,u,b,?_,?_,?_,?_⟩
  · unfold keep get at s ⊢;rw [ev] at s;exact s
  · rw [j,d,aux]
  · rw [wf _ (by decide) (by decide) (by decide),bk,env _ (by decide) (by decide)]
  rw [wf _ (by decide) (by decide) (by decide),dg,env _ (by decide) (by decide)]

#print axioms install
end WordRAM.Native.Virtual.Feed
