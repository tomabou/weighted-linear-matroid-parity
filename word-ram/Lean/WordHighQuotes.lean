import WordHighDispatch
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

open WordAudit.Clock (Equipped)
open WordAudit.Clock.Cuts (launch)
open PortController (grand)
open WordOrbit.Raw (Stable LowBank)
open Alarm (Label Ground)
open Stitch (Resident)
variable {dec:Coord→Option Nat} {initial:Sheet F P} {buf:Nat→Nat→Int}
  {lane side:Bool} {T:TensorBlocks.Table} {X:ParityPrice.Lex P}

structure Credits (sc:Scalars P) (u:Input F P) (initial x:Sheet F P)
    (buf:Nat→Nat→Int) (V:Store) (M:Nat→Int) (dec:Coord→Option Nat)
    (m:Nat) (A:Map):Prop where
  entry:Ready sc u initial
  stable:Stable initial.book x
  bank:LowBank sc (grand u) initial.book buf
  assembled:Centers.Assembled sc u initial x buf V M dec m A.base A.tag A.center
  sender:∀i,role x i=.plus→
    Label sc (Ground u) V M dec m (A.full i) (launch sc x i false) ∧
    Label sc (Ground u) V M dec m (A.half i) (launch sc x i true)
  focus:Bias.Focused sc u x V M dec m A.origin

theorem singleton (zero:Resident sc (Ground u) V M dec m 0 0) (cover:WordRoll.Covers dec (grand u))
    (li:L i=j) (ri:R i=0):
    vector V L R i=V j ∧ prices M L R i=M j:=by
  obtain ⟨_,f⟩:=Centers.zeroRow zero cover
  have eq:M 0=0:=(WordSize.mainAxis sc).unique zero.main (WordSize.mainAxis sc).zero
  refine ⟨?_,?_⟩
  · funext v;unfold vector;rw [li,ri,f]
    cases e:dec v <;>simp [WordRAM.Native.fill,e]
  unfold prices;rw [li,ri,eq,Int.add_zero]

theorem singletonLabel (zero:Resident sc (Ground u) V M dec m 0 0)
    (cover:WordRoll.Covers dec (grand u)) (li:L i=j) (ri:R i=0) (pos:0<i) (lt:i<t)
    (lab:Label sc (Ground u) V M dec m j X):
    Label sc (Ground u) (vector V L R) (prices M L R) dec t i X:=by
  obtain ⟨v,e⟩:=singleton zero cover li ri
  exact ⟨⟨lt,by rw [e];exact lab.main,by rw [v];exact lab.aux⟩,pos⟩

theorem Supply.focused (s:Supply x A m p N L R)
    (cr:Credits sc u initial x buf V M dec m A)
    (cover:WordRoll.Covers dec (grand u)) (lo:m≤p) :
    Bias.Focused sc u x (vector V L R) (prices M L R) dec (rows p N) (plus p N) ∧ 0<plus p N:=by
  obtain ⟨v,e⟩:=singleton cr.assembled.fixed.zero cover s.origin.1 s.origin.2
  have lt:=cr.focus.live
  refine ⟨⟨Nat.lt_succ_self _,?_⟩,by unfold plus;omega⟩
  rw [v,e]
  exact cr.focus.value

theorem Supply.sender (s:Supply x A m p N L R)
    (cr:Credits sc u initial x buf V M dec m A)
    (cover:WordRoll.Covers dec (grand u)) (lo:m≤p)
    (li:A.name i<N) (pl:role x i=.plus) (rd:Ready sc u x) (lane:Bool):
    Label sc (Ground u) (vector V L R) (prices M L R) dec (rows p N)
      (if lane then firstKey p A i else highKey p N A i) (launch sc x i lane):=by
  have mi:=rd.state.mounted.st.armed.ready.live.live pl
  have lt:=cr.focus.live
  have z:=cr.assembled.fixed.zero
  cases lane <;>simp only [Bool.false_eq_true,ite_false,ite_true]
  · have a:=s.high i mi
    rw [second,ite_eq_left pl] at a
    exact singletonLabel z cover a.1 a.2 (by unfold highKey;omega)
      (by unfold highKey rows;omega) (cr.sender i pl).1
  have a:=s.first i mi
  rw [entry,ite_eq_left pl] at a
  obtain ⟨e,f⟩:=Prod.mk.inj a
  exact singletonLabel z cover e f (by unfold firstKey;omega)
      (by unfold firstKey rows;omega) (cr.sender i pl).2

theorem Supply.idle (s:Supply x A m p N L R)
    (cr:Credits sc u initial x buf V M dec m A)
    (en:Enabled T sc u x) (cover:WordRoll.Covers dec (grand u)) (lo:m≤p)
    (lt:∀i∈axes x,A.name i<N):
    IdleRows sc u initial x buf V M L R (firstKey p A) (rows p N) dec:=by
  apply cr.assembled.idleRows cr.entry en cr.stable cr.bank cover
  intro i mi role
  have :=lt i mi
  have f:=cr.focus.live
  have e:=s.first i mi
  rw [entry,ite_eq_right (show WordClockMin.role x i≠.plus by grind),ite_eq_left role] at e
  exact ⟨by unfold firstKey;omega,by unfold firstKey rows;omega,e⟩

theorem Supply.equipped (s:Supply x A m p N L R)
    (cr:Credits sc u initial x buf V M dec m A)
    (en:Enabled T sc u x)
    (st:StateOf H V M m r w K L R (rows p N))
    (order:(WordRAM.order r w).filterMap dec=(List.range (grand u)).reverse)
    (cover:WordRoll.Covers dec (grand u)) (lo:m≤p) (lt:∀i∈axes x,A.name i<N)
    (size:Small b (8*K)) (room:Room b 8 1 16 w) (lane side:Bool):
    Equipped x lane side H (firstKey p A) dec (rows p N) r w (grand u) K (vector V L R) (prices M L R) sc:=by
  refine ⟨st.table,?_,order,fun a j e=>List.mem_range.mpr (cover _ _ e),size,room⟩
  intro i hi
  obtain ⟨mi,status,eq⟩:=Alarm.laneInfo hi
  rcases status with pl|idle
  · rw [decide_eq_true pl] at eq
    subst lane
    exact s.sender cr cover lo (lt _ mi) pl en.reached.authorized.1 true
  rw [decide_eq_false (show role x i≠.plus by grind)] at eq
  subst lane
  obtain ⟨pos,cap,left,right,first,_,tag,bound,last⟩:=(s.idle cr en cover lo lt).slots i mi idle
  exact resolveIdle en cr.entry cr.stable cr.bank mi idle tag bound pos cap left right first last


theorem Supply.directLabel (s:Supply x A m p N L R)
    (cr:Credits sc u initial x buf V M dec m A) (cover:WordRoll.Covers dec (grand u)) (lo:m≤p)
    (stored:Label sc (Ground u) V M dec m i X):
    Label sc (Ground u) (vector V L R) (prices M L R) dec (rows p N) i X:=
  singletonLabel cr.assembled.fixed.zero cover (s.direct _ stored.live).1 (s.direct _ stored.live).2
    stored.pos (by have:=stored.live;unfold rows;omega) stored

structure Quoted (sc:Scalars P) (u:Input F P) (x:Sheet F P) (A:Map)
    (H:File b) (dec:Coord→Option Nat) (m r w K p N:Nat) (V:Store) (M:Nat→Int) (L R:Nat→Nat):Prop where
  equipped:∀lane side,Equipped x lane side H (firstKey p A) dec (rows p N) r w (grand u) K
    (vector V L R) (prices M L R) sc
  sender:∀i,role x i=.plus→∀lane:Bool,
    Label sc (Ground u) (vector V L R) (prices M L R) dec (rows p N)
      (if lane then firstKey p A i else highKey p N A i) (launch sc x i lane)
  focus:Bias.Focused sc u x (vector V L R) (prices M L R) dec (rows p N) (plus p N)
  origin:0<plus p N
  direct:∀i X,Label sc (Ground u) V M dec m i X→
    Label sc (Ground u) (vector V L R) (prices M L R) dec (rows p N) i X

theorem quotes (loc:Slots H.main N m x A)
    (cr:Credits sc u initial x buf V M dec m A) (en:Enabled T sc u x)
    (order:(WordRAM.order r w).filterMap dec=(List.range (grand u)).reverse)
    (cover:WordRoll.Covers dec (grand u)) (max:Small b (8*K)) (room:Room b 8 1 16 w)
    (tb:TripleTable H V M m r w K) (pos:atReg H.env .hit m) (words:Small b 66)
    (num:Probe.index σ 19=N) (start:Probe.index σ 20=p) (size:Small b (rows p N)) (lo:m≤p)
    (front tail:List Code) (pc:Small b (front.length+17)):
    ∃D d L R,Run C I (front++script front.length++tail)
      (atPC σ H front.length) (.step (atPC σ D (front.length+18))) d ∧
      d≤512+26*m+273*rows p N+2300*N ∧ StateOf D V M m r w K L R (rows p N) ∧
      Quoted sc u x A D dec m r w K p N V M L R ∧
      Register D m (rows p N) (rows p N) ∧ keep H.main D.main ∧ D.aux .gram=H.aux .gram ∧
      D.env .blk=H.env .blk ∧ D.env .dig=H.env .dig:=by
  have rd:=en.reached.authorized.1
  obtain ⟨D,d,L,R,a,l,st,s,b,e,u,r₁,r₂⟩:=install (C:=C) (I:=I) rd loc tb pos words num start size lo front tail pc
  have f:=s.focused cr cover lo
  refine ⟨D,d,L,R,a,l,st,⟨s.equipped cr en st order cover lo (fun _ mi=>(loc.bound _ mi).2) max room,
    ?_,f.1,f.2,fun _ _ label=>s.directLabel cr cover lo label⟩,b,e,u,r₁,r₂⟩
  exact fun _ pl=>s.sender cr cover lo (loc.bound _ (rd.state.mounted.st.armed.ready.live.live pl)).2 pl rd

#print axioms quotes
#print axioms Supply.equipped
#print axioms Supply.focused
end WordRAM.Native.Virtual.Feed
