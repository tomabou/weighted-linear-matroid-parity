import WordSalaryGrant
namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {P F : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {X Y : Lex P}
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}


namespace Salary
open PortController (span totalColumns)
open WordOrbit
open WordSize (now)
open WordOrbit.Address (axes)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
open ParityGuard (Role move)
variable {x y z : Sheet F P} {a : Ready sc u x} {D E G : PortLedger.Record} {bill : Bill}
    {T : TensorBlocks.Table}

variable {dir send : Nat→Nat} {w : Books P} {L : List Nat}
    {o : Nat} {h' : Mem b}
open WordOrbit.Raw (changed)

namespace Gather
open WordBootAuxCPU (atPC)
variable {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f}
    {file : File b} {prog : List Code} {pc p R w a d K : Nat}
    {V : Store} {M : Nat→Int}


/-- Price gather also preserves a separate packed dimension, for the pulse reader. -/
theorem advanceHit (room : Small b (p+1))
    (op : prog.getD p (.ordinary .abort)=.compute false .blk bumpBlock)
    (nextOp : prog.getD (p+1) (.ordinary .abort)=.compute false .dig bumpDigit)
    (q : Place file.env a d R w n k i j) (hi : i<R) :
    ∃ ρ' i' j', Run C I prog (atPC σ file p) (.step (atPC σ {file with env:=ρ'} (p+2))) 24 ∧
      ρ' .ti=file.env .ti ∧ ρ' .hit=file.env .hit ∧ Place ρ' a d R w (n+1) k i' j' := by
  have bb := q.br.small.down (show i+1≤R by omega)
  have u := hit (h:=file.main) q
  have v := q.col
  have f := q.count
  have step (e : Nat) (se : Small b e) : Place (bind file.env .blk e) a d R w (e*w+j+k) k e j :=
    ⟨q.toSetup.more _ (by simp) _,one_saved q.rem (by decide),one_bound se,one_saved q.dig (by decide),rfl,v⟩
  by_cases eq : j+1=w
  · have a : Eval file.main file.env (.add (.reg .blk) (.reg .labels)) (i+1:Nat) 3 := by
      rw [Int.natCast_add]
      exact .add (var_read q.blk) (var_read q.one) (by simpa using nat_fits bb)
    rw [show (j:Int)+1+ -1*w=0 by omega] at u
    have t := putReg (C:=C) (σ:=σ) (I:=I) (file:=file) (room.down (by omega)) op
      (.yes u a) (nat_fits bb)
    have g := step _ bb
    have y := hit (h:=file.main) g
    rw [show (j:Int)+1+ -1*w=0 by omega] at y
    have tt := putReg (C:=C) (σ:=σ) (I:=I) (file:={file with env:=bind file.env .blk (i+1:Nat)})
      room nextOp (.yes y zero_read) fits_zero
    exact ⟨_,i+1,0,.more t (.one tt),rfl,rfl,g.toSetup.more _ (by simp) _,
      hold g.rem (by decide),hold g.blk (by decide),one_bound small_zero,
      by rw [Nat.succ_mul];omega,by omega⟩
  have t := putReg (C:=C) (σ:=σ) (I:=I) (file:=file) (room.down (by omega)) op
    (.no u (by omega) (var_read q.blk)) (nat_fits q.blk.small)
  have g := step i q.blk.small
  have y := hit (h:=file.main) g
  have sj := q.bw.small.down (show j+1≤w by omega)
  have z : Eval file.main (bind file.env .blk i) (.add (.reg .dig) (.reg .labels)) (j+1:Nat) 3 := by
    rw [Int.natCast_add]
    exact .add (var_read g.dig) (var_read g.one) (by simpa using nat_fits sj)
  have tt := putReg (C:=C) (σ:=σ) (I:=I) (file:={file with env:=bind file.env .blk i})
    room nextOp (.no y (by omega) z) (nat_fits sj)
  exact ⟨_,i,j+1,.more t (.one tt),rfl,rfl,g.toSetup.more _ (by simp) _,
    hold g.rem (by decide),hold g.blk (by decide),one_bound sj,by omega,by omega⟩

theorem iterateHit (layout : Placed prog pc) (room : Small b (pc+10))
    (size : Small b (n+1))
    (q : Place file.env a d R w n k i j)
    (tab : Row file.aux a R w n α)
    (paid : Done old file.main n d k α) :
    ∃ out, Run C I prog (atPC σ file (pc+3)) (.step (atPC σ out (pc+10))) (6+48*k) ∧
      Done old out.main n d 0 α ∧ out.aux=file.aux ∧ out.env .ti=file.env .ti ∧ out.env .hit=file.env .hit ∧ Setup out.env a d R w := by
  induction k generalizing file i j with
  | zero =>
    have yes := branch (C:=C) (I:=I) (σ:=σ) (file:=file) (p:=pc+3)
      (room.down (by omega)) (layout 3 (by decide)) q.rem
    rw [ite_eq_left rfl] at yes
    exact ⟨_,.one yes,paid,rfl,rfl,rfl,q.toSetup⟩
  | succ k ih =>
    have no := branch (C:=C) (I:=I) (σ:=σ) (file:=file) (p:=pc+3)
      (room.down (by omega)) (layout 3 (by decide)) q.rem
    rw [ite_eq_right (Nat.succ_ne_zero k)] at no
    have hi:=limits q tab.cap
    have ne:=q.count
    have sk:=size.down (show k≤n+1 by omega)
    have sub : Eval file.main file.env dec k 3 := by
      have h₀ := Eval.add (h:=file.main) (var_read q.rem) (var_read q.neg)
        (show Fits b ((k+1:Nat)+(-1):Int) by rw [show ((k+1:Nat):Int)+ -1=k by omega];exact nat_fits sk)
      rw [show ((k+1:Nat):Int)+ -1=k by omega] at h₀
      exact h₀
    let g : File b:={file with env:=bind file.env .terms k}
    have sub₁ := putReg (C:=C) (I:=I) (σ:=σ) (file:=file) (p:=pc+4) (aux:=false)
      (l:=.terms) (e:=dec) (room.down (by omega)) (layout 4 (by decide)) sub (nat_fits sk)
    have setup := q.toSetup.more .terms (by simp) k
    have ix : atReg g.env .blk i:=one_saved q.blk (by decide)
    have jx : atReg g.env .dig j:=one_saved q.dig (by decide)
    have load : Eval g.aux g.env take (α k) 4 := by
      have e := tab.word i hi j q.col (by omega)
      rw [show n-1-(i*w+j)=k by omega] at e
      rw [←e]
      exact .load (var_read ix) (var_read setup.source) (var_read jx)
    have fit : Fits b (α k):=q.fits (by have := tab.size k (by omega);omega)
    let y : File b:={g with env:=bind g.env .seen (α k)}
    have sub₂ := putReg (C:=C) (I:=I) (σ:=σ) (file:=g) (p:=pc+5) (aux:=true)
      (l:=.seen) (e:=take) (room.down (by omega)) (layout 5 (by decide)) load fit
    have pos : Place y.env a d R w (n-1) k i j :=
      ⟨setup.more .seen (by simp) _,hold (one_bound sk) (by decide),
        hold ix (by decide),hold jx (by decide),by omega,q.col⟩
    let f₀ := put file.main .gram 0 d k (α k)
    have save : Exec y.main y.env leave f₀ 5 :=
      .store zero_read (var_read pos.target) (var_read pos.rem) (var_read (by
         change atReg (bind g.env .seen (α k)) .seen (α k)
         simp [atReg,bind,WordRAM.decode fit]))
    have sub₃ := putMem (C:=C) (I:=I) (σ:=σ) (file:=y) (p:=pc+6) (cmd:=leave)
      (room.down (by omega)) (layout 6 (by decide)) save
    obtain ⟨ρ',i',j',moved,eq,eh,next⟩:=advanceHit (C:=C) (I:=I) (σ:=σ) (file:={y with main:=f₀})
      (p:=pc+7) (room.down (by omega)) (layout 7 (by decide)) (layout 8 (by decide)) pos hi
    rw [show n-1+1=n by omega] at next
    have jump:=WordBootAuxCPU.jumpAt (C:=C) (I:=I) (σ:=σ) (H:={y with main:=f₀,env:=ρ'})
      (pc:=pc+9) (dest:=pc+3) (room.down (by omega)) (layout 9 (by decide))
    have add:=paid.store q.target.small size (by omega) fit
      (by simp [Reopen.Gauge.Word.pad,show k<n by omega])
    obtain ⟨out,ev,finished,aux,pin,hit,ok⟩:=ih (file:={y with main:=f₀,env:=ρ'}) next tab add
    have now := Run.more no (.more sub₁ (.more sub₂ (.more sub₃ (moved.append (.more jump ev)))))
    refine ⟨out,?_,finished,aux,pin.trans eq,hit.trans eh,ok⟩
    rw [show 6+48*(k+1)=6+(5+(6+(6+(24+(1+(6+48*k)))))) by omega]
    exact now

theorem exactLoadHit (layout : Placed prog pc) (room : Small b (pc+10))
    (size : Small b (n+1)) (width : 0<w)
    (s : Setup file.env a d R w) (count : atReg file.env .terms n)
    (tab : Row file.aux a R w n α) :
    ∃ out, Run C I prog (atPC σ file pc) (.step (atPC σ out (pc+10))) (14+48*n) ∧
      Done file.main out.main n d 0 α ∧ out.aux=file.aux ∧ out.env .ti=file.env .ti ∧ out.env .hit=file.env .hit ∧
      Setup out.env a d R w := by
  let g:={file with env:=bind file.env .blk 0}
  let y:={g with env:=bind g.env .dig 0}
  let f₀:=put file.main .gram 0 d n 0
  have t₁:=putZero (C:=C) (I:=I) (σ:=σ) (file:=file) (l:=.blk) (p:=pc)
    (room.down (by omega)) (layout 0 (by decide))
  have t₂:=putZero (C:=C) (I:=I) (σ:=σ) (file:=g) (l:=.dig) (p:=pc+1)
    (room.down (by omega)) (layout 1 (by decide))
  have pos : Place y.env a d R w n n 0 0 :=
    ⟨(s.more .blk (by simp) _).more .dig (by simp) _,hold (hold count (by decide)) (by decide),
      hold (one_bound small_zero) (by decide),one_bound small_zero,by simp,width⟩
  have op : Exec y.main y.env guard f₀ 5 :=
    .store zero_read (var_read pos.target) (var_read pos.rem) zero_read
  have t₃:=putMem (C:=C) (I:=I) (σ:=σ) (file:=y) (p:=pc+2) (cmd:=guard)
    (room.down (by omega)) (layout 2 (by decide)) op
  have start : Done file.main file.main n d (n+1) α :=
    ⟨Frame.refl,Write.Stable.refl,fun _ a b=>False.elim (by omega)⟩
  have began:=start.store s.target.small size (Nat.lt_succ_self _) fits_zero (by simp [Word.pad])
  obtain ⟨out,ev,done,aux,pin,hit,ok⟩:=iterateHit (C:=C) (I:=I) (σ:=σ) (file:={y with main:=f₀})
    layout room size pos tab began
  refine ⟨out,?_,done,aux,pin,hit,ok⟩
  · rw [show 14+48*n=1+(1+(6+(6+48*n))) by omega]
    exact .more t₁ (.more t₂ (.more t₃ ev))
#print axioms exactLoadHit
end Gather
end Salary
end WordRAM.Native.Low32


namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {P F : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} 
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}


namespace Salary
open PortController (span totalColumns)
open WordOrbit
open WordSize (now)
open WordOrbit.Address (axes)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
open ParityGuard (Role move)
variable {x y z : Sheet F P} {a : Ready sc u x} {D E G : PortLedger.Record} {bill : Bill}
    {T : TensorBlocks.Table}

variable {dir send : Nat→Nat} {w : Books P} {L : List Nat}
    {o : Nat} {h' : Mem b}
open WordOrbit.Raw (changed)





namespace Carry.Switch
open Ingest (Same bit)

open PortEpoch.Physical.Sparse (reals)
open WordBootAuxCPU (atPC)

variable {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f}
    {file : File b} {prog : List Code} {pc p R w a d K : Nat}
    {V : Store} {M : Nat→Int}


open Consult.Roster (Common Slots)
open WordFredman (Cell)
open Gather (Setup desc)
open WordBootGate (save ownEnv)
open WordBootWeightAbs (compAt)
variable {en : Enabled T sc u x} {Q : Slots} {owner : Cell→Nat}
  {ot : Nat→Int} {role : ParityGuard.Role}

theorem dispatchHit (front tail : List Code) (room : Small b (front.length+11))
    (size : Small b (2*grand u+1)) (width : 0<w) (cap : grand u≤R*w)
    (s : Setup file.env Q.origin d R w) (count : atReg file.env .terms (grand u))
    (ready : Ready sc u x) (c : Contact x)
    (tab : TripleTable file V M m R w K)
    (common : Common en Q role (desc w (grand u)) R w m M V ot owner) :
    ∃out q,Run C I (front++receive front.length++tail)
      (atPC σ file front.length) (.step (atPC σ out (front.length+12))) q ∧
      q≤22+905*grand u ∧ out.aux=file.aux ∧
      Setup out.env Q.origin d R w ∧ atReg out.env .ti (grand u) ∧
      out.env .hit=file.env .hit ∧ TripleTable out V M m R w K ∧
      flipAt out.main x (span u) ∧
      (∀j<grand u,get out.main .gram 0 d j=WordRAM.FieldCPU.Pulse.delta sc u x j) ∧
      ∃g,Frame file.main g (grand u) d ∧ Write.Stable file.main g ∧ Same g out.main 11 0 1 := by
  let n:=grand u
  let A:=save file .ti n
  let head:=front++[Code.compute false .ti (.reg .terms)]
  let rest:=[Code.execute false flags]++tail
  let pr:=front++receive front.length++tail
  have ent (k : Nat) (l : k<12):=WordBootCell.embedded front (receive front.length) tail k l
  have key:=compAt (C:=C) (I:=I) (σ:=σ) (H:=file) (r:=.ti) (pr:=pr)
    (room.down (show front.length+0≤front.length+11 by omega)) (ent 0 (by decide)) (var_read count) count.fit
  have pos : Setup A.env Q.origin d R w:=⟨⟨s.one,s.neg,s.space⟩,s.source,s.target,s.br,s.bw⟩
  have layout : Gather.Placed pr (front.length+1):=by
    have t:=Gather.placed head rest
    have len : head.length=front.length+1:=by simp [head]
    rw [len] at t
    simp only [pr,receive,head,rest,List.append_assoc] at t ⊢
    exact t
  have src : Gather.Row A.aux Q.origin R w n (WordRAM.FieldCPU.Pulse.delta sc u x):=
    WordRAM.FieldCPU.Pulse.row (file:=file) ready c tab common cap
  obtain ⟨B,r,done,aux,pin,hit,post⟩:=Gather.exactLoadHit (C:=C) (I:=I) (σ:=σ) (file:=A)
    layout (room.down (by omega)) (size.down (show n+1≤2*grand u+1 by unfold n;omega)) width
    pos count src
  have ti : atReg B.env .ti n:=by
    unfold atReg;rw [pin];exact ownEnv file .ti count.fit
  have digits : ∀j<grand u,get B.main .gram 0 d j=WordRAM.FieldCPU.Pulse.delta sc u x j:=by
    intro j mj
    rw [done.digits j (by omega) (by unfold n;omega),Word.pad,ite_eq_left mj]
  obtain ⟨g,t,p,same,turn,le⟩:=produce post.toConst (size.down (by omega)) post.target ti ready c digits n (Nat.le_refl _)
  rw [show 2*n=span u from totalColumns u ready.state.even] at turn
  have endOp:=Gather.putMem (C:=C) (I:=I) (σ:=σ) (file:=B) (prog:=pr) (cmd:=flags)
    room (ent 11 (by decide)) (Exec.loop (var_read ti) p)
  have rd : g .digit=file.main .digit:=(same.other .digit (by decide)).trans done.main
  refine ⟨_,_,Run.more key (r.append (.one endOp)),?_,aux,post,ti,hit,
    ⟨post.br,post.bw,by change WordRAM.Table B.aux _ _ _ _;rw [aux];exact tab.aux,
      ?_,tab.norm,tab.size⟩,turn,?_,B.main,done.toFrame,done.toStable,same⟩
  · unfold n at *;omega
  · intro i mi
    change get g .digit _ _ _=_
    unfold get;rw [rd];exact tab.main _ mi
  intro j mj
  change get g .gram _ _ _=_
  rw [same.gr 0 small_zero d j (size.down (by omega)) (.inl (by decide))]
  exact digits _ mj

#print axioms dispatchHit

end Carry.Switch
end Salary
end WordRAM.Native.Low32

namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {P F : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} 
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}


namespace Salary
open PortController (span totalColumns)
open WordOrbit
open WordSize (now)
open WordOrbit.Address (axes)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
open ParityGuard (Role move)
variable {x y z : Sheet F P} {a : Ready sc u x} {D E G : PortLedger.Record} {bill : Bill}
    {T : TensorBlocks.Table}

variable {dir send : Nat→Nat} {w : Books P} {L : List Nat}
    {o : Nat} {h' : Mem b}
open WordOrbit.Raw (changed)





namespace Carry.Switch
open Ingest (Same bit)

open PortEpoch.Physical.Sparse (reals)
open WordBootAuxCPU (atPC)

variable {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f}
    {file : File b} {prog : List Code} {pc p R w a d K : Nat}
    {V : Store} {M : Nat→Int}


open Consult.Roster (Common Slots)
open WordFredman (Cell)
open Gather (Setup desc)
open WordBootGate (save ownEnv)
open WordBootWeightAbs (compAt)
variable {en : Enabled T sc u x} {Q : Slots} {owner : Cell→Nat}
  {ot : Nat→Int} {role : ParityGuard.Role}

namespace Residual

open Ingest (Config Incoming)
open RenewWrite (Header)
variable {H : Harvest F P}

theorem publishHit (front tail : List Code) (room : Small b (front.length+12))
    (size : Small b (2*grand u+1)) (width : 0<w) (cap : grand u≤R*w)
    (s : Setup file.env Q.origin d R w) (count : atReg file.env .terms (grand u))
    (ready : Ready sc u x) (c : Contact x)
    (tab : TripleTable file V M m R w K)
    (common : Common en Q role (desc w (grand u)) R w m M V ot owner) :
    ∃out q,Run C I (front++grant front.length++tail)
      (atPC σ file front.length) (.step (atPC σ out (front.length+13))) q ∧
      q≤27+1330*grand u ∧ out.aux=file.aux ∧
      Setup out.env Q.origin d R w ∧ atReg out.env .ti (grand u) ∧
      out.env .hit=file.env .hit ∧ TripleTable out V M m R w K ∧
      Dues out.main x.harvest u ∧
      (∀j<grand u,get out.main .gram 0 d j=WordRAM.FieldCPU.Pulse.delta sc u x j) ∧
      Outside file.main out.main (grand u) d := by
  obtain ⟨B,q,t,le,aux,st,ti,hit,tb,turn,digits,g,frm,z,keep⟩:=
    dispatchHit (C:=C) (I:=I) (σ:=σ) front ([Code.execute false project]++tail)
      (room.down (by omega)) size width cap s count ready c tab common
  obtain ⟨Y,p,r,eq,paid,cost⟩:=sweep st.toConst (size.down (by omega)) st.target ti ready c digits
    (grand u) (Nat.le_refl _)
  have ent:=WordBootCell.embedded front (grant front.length) tail 12 (show 12<13 by decide)
  have op:=Gather.putMem (C:=C) (I:=I) (σ:=σ) (file:=B) (cmd:=project)
    room ent (Exec.loop (var_read ti) r)
  have rd:=eq.other .digit (by decide)
  simp only [grant,List.append_assoc] at t op ⊢
  refine ⟨_,_,t.append (.one op),by omega,aux,st,ti,hit,
    ⟨tb.br,tb.bw,tb.aux,?_,tb.norm,tb.size⟩,⟨?_,paid⟩,?_,?_,?_,rd.trans ((keep.other .digit (by decide)).trans frm.other)⟩
  · intro i mi
    change get Y .digit _ _ _=_
    unfold get;rw [rd];exact tb.main _ mi
  · intro i mi
    change get Y .gram _ _ _=_
    rw [eq.gr 11 (st.space.down (by decide)) i 0 small_zero (.inl (by decide))]
    exact turn _ mi
  · intro j mj
    change get Y .gram _ _ _=_
    rw [eq.gr 0 small_zero d j (size.down (by omega)) (.inl (by decide))]
    exact digits _ mj
  · intro i mi k mk
    have sk : Small b k:=size.down (by omega)
    change get Y .gram _ _ _=_
    rw [eq.gr 0 small_zero i k sk (.inl (by decide)),keep.gr 0 small_zero i k sk (.inl (by decide))]
    exact frm.data i mi k mk
  intro l sl nz ns no i k
  have left:=eq.gr l sl i (idx b k).val (idx b k).isLt (.inl ns)
  have right:=keep.gr l sl i (idx b k).val (idx b k).isLt (.inl no)
  change get Y .gram _ _ _=_
  rw [←z.plane l sl nz]
  simpa only [get,show idx b (idx b k).val=idx b k from Fin.ext (idx_eq (idx b k).isLt)]
    using left.trans right

#print axioms publishHit
end Residual

end Carry.Switch
end Salary
end WordRAM.Native.Low32

