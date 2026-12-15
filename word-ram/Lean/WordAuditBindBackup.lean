import WordCPUMixed
import WordBootAuxCPU
import WordAuditLane
import WordBasisLaunch
import WordSalaryGather
import WordAuditRatio
import WordHighQuotes
import WordAuditBindLoadedThin
import WordReleaseFeed
set_option linter.unnecessarySeqFocus false
-- WordAuditBindBack.lean
namespace WordAudit.Anchor.Stripe
open WordRAM WordRAM.Native WordRAM.Native.Low32 WordRAM.Ordinary
open WordWide (lit)
open WordBootAuxCPU (atPC)
set_option maxHeartbeats 1000000
set_option maxRecDepth 7500
set_option linter.unusedSectionVars false
variable {b d k n R w m K:Nat} {V:Store} {M:Nat→Int} {f:Nat→Int}
  {h old y:Mem b} {ρ:Env b} {H:File b}


def savedLabel (i:Nat):Expr:=.load .label .zero (lit i) .zero
def reset (i:Nat):Cmd:=.store .digit (savedLabel i) (.reg .ti) .zero (.load .coeff (.reg .ti) (lit i) .zero)
def restoreRows : Cmd:=.loop .ti (savedLabel 9) (.both (reset 7) (reset 8))

structure Backed (h:Mem b) (V:Store) (M:Nat→Int) (m R w K n:Nat):Prop where
  rows:∀ρ:Env b,Const ρ → ∃u,Exec h ρ restoreRows u (25+85*n) ∧ WordRAM.Table u V m R w
  norm:∀i d,(V i d).natAbs≤16
  size:∀i,(M i).natAbs≤K

theorem restore {F:Type} [Lean.Grind.Field F] [DecidableEq F] {pc b':Nat}
    {C:Codec F b'} {I:InputROM b b'} {σ:State b b'} {prog:List Code} {Y:File b}
    (L:Probe.Lines b pc [.execute true restoreRows] prog)
    (ready:Const Y.env) (br:atReg Y.env .blocks R) (bw:atReg Y.env .width w)
    (main:∀l<m,WordRAM.get Y.main .digit 0 l 0=M l)
    (back:Backed Y.aux V M m R w K n) :
    ∃Z,Run C I prog (atPC σ Y pc) (.step (atPC σ Z (pc+1))) (26+85*n) ∧
      Z.main=Y.main ∧ Z.env=Y.env ∧ TripleTable Z V M m R w K:=by
  obtain ⟨y,run,rows⟩:=back.rows _ ready
  have cmd:=WordRAM.Native.Launch.executeAt (C:=C) (I:=I) (σ:=σ) (H:=Y) (l:=true)
    (L.cap.down (Nat.le_add_right _ _)) (L.line 0 (by decide)) run
  refine ⟨Y.save true y,?_,rfl,rfl,⟨br,bw,rows,main,back.norm,back.size⟩⟩
  rw [show 26+85*n=25+85*n+1 by omega]
  exact .one cmd

#print axioms restore
end WordAudit.Anchor.Stripe
-- WordAuditBindCenter.lean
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

open WordGram (Terms combination)
variable {m k j i r b v:Nat}


namespace Anchor
open PortChart.Exit.Reopen Reopen.Gauge Reopen.Gauge.Heritage
open WordOrbit.Raw (relPrice Stable LowBank probe)
open ParityConnectGate (Below)
open PortChart.Exit.Doorway (Sites)
variable {w:Books P} {s:Frontline F P} {n:Nat} {f:Nat→Int} {buf:Nat→Nat→Int}

open WordOrbit.Address (axes)
open WordRelative.Source (Phase)
open WordOrbit (Invoice)
variable {bill:Bill} {δ:ParityPrice.Lex P} {t:Tick F P} {c₀:Cursor sc u} {ls:List (Invoice F P)}


open PortEpoch.Physical.Sparse (requestDoor bitReal doorBits)
open WordAudit.Foreign.Notify (entry)

open WordRAM Native Centers
variable {V:Store} {M:Nat→Int} {dec:Coord→Option Nat} {m₀ base h:Nat}

def twiceRow (z:Sheet F P) (buf:Nat→Nat→Int) (n i d:Nat):=
  centerRow z.book buf n i d+centerRow z.book buf n i d

theorem bankExact (orig:Ready sc u z)
    (bank:Centers.Bank sc u z V M dec m₀ base)
    (order:WordRoll.Covers dec (grand u)) (ok:Covers sc u z buf h i) :
    base+i<m₀ ∧ V (base+i)=Native.fill dec (twiceRow z buf (grand u) i) := by
  obtain ⟨mh,on,root,charge,_⟩:=ok
  have mem:i∈axes z:=orig.state.mounted.st.escrow.loc.scope _ mh _ on
  have pr:=bank.anchor _ mem
  have eq:axisPrice z.book i=relPrice z.book h i:=by
    have test:z.book.cs.any (fun j=>z.book.sets j i)=true:=List.any_eq_true.mpr ⟨_,mh,on⟩
    rw [axisPrice,ite_eq_left test,chargeBook,root]
  refine ⟨pr.live,pr.toResident.exactAux ?_ (fun c d e=>List.mem_range.mpr (order c d e))⟩
  rw [eq]
  refine ⟨WordRelative.joined charge charge,?_⟩
  intro d
  have:=limited z.book buf (grand u) i d
  unfold twiceRow
  omega

theorem childRows (orig:Ready sc u z) (bank:LowBank sc (grand u) z.book buf)
    (stable:WordOrbit.Raw.Stable z.book x) (pre:Ready sc u x.pre) (sites:Sites pre.state k)
    (valid:¬Sealed x.line x.book k) (child:Child x.book j k)
    (ledger:Centers.Bank sc u z V M dec m₀ base) (order:WordRoll.Covers dec (grand u)):
    base+x.book.tip j<m₀ ∧
    ∀i∈chosen x j,base+i<m₀ ∧
      ∀c,V (base+i) c-V (base+x.book.tip j) c =
        Native.fill dec (fun d=>2*bid z buf (grand u) x j i d) c := by
  obtain ⟨h,tip,w⟩:=coverage bank orig stable pre sites valid child
  obtain ⟨t,tt⟩:=bankExact orig ledger order tip
  refine ⟨t,?_⟩
  intro i mi
  obtain ⟨l,e⟩:=bankExact orig ledger order (w i mi)
  refine ⟨l,?_⟩
  intro c
  rw [tt,e]
  cases f:dec c <;>simp [Native.fill,twiceRow,bid,f] <;>omega
theorem doorRows (orig:Ready sc u z) (bank:LowBank sc (grand u) z.book buf)
    (stable:WordOrbit.Raw.Stable z.book x) (pre:Ready sc u x.pre) (sites:Sites pre.state k)
    (valid:¬Sealed x.line x.book k)
    (ledger:Centers.Bank sc u z V M dec m₀ base) (order:WordRoll.Covers dec (grand u)):
    base+WordAudit.Foreign.Notify.entry x k<m₀ ∧ base+x.book.tip k<m₀ ∧
    ∀c,V (base+WordAudit.Foreign.Notify.entry x k) c - V (base+x.book.tip k) c =
      Native.fill dec (fun d=>2*delta u x k d) c := by
  have mk:k∈x.book.cs:=sites.mem
  obtain ⟨mz,mask,_⟩:=stable.1 _ mk valid
  obtain ⟨h,mh,above,root⟩:=Gauge.Word.common orig.state.mounted.stock.cab.top mz
  have all (i:Nat) (on:x.book.sets k i=true) (tight:Tight sc u x.book k i) :
      Covers sc u z buf h i:=by
    have q:z.book.sets k i=true:=by rw [←mask];exact on
    have r:=root i q
    have old:=inheritAt stable mk valid on tight
    have up:=ascend orig mz old mh above
    exact ⟨mh,above i q,r,extract_center bank orig mh (above i q) r up⟩
  obtain ⟨sm,off,tag⟩:=pulse pre sites
  have en:x.book.sets k (WordAudit.Foreign.Notify.entry x k)=true:=(sites.door.reach _ sites.door.gate).2
  have live:x.book.sets k (x.book.tip k)=true:=(sites.door.reach _ sites.door.terminal).2
  obtain ⟨l,e⟩:=bankExact orig ledger order (all _ en ⟨_,sm,off,tag⟩)
  obtain ⟨t,tt⟩:=bankExact orig ledger order (all _ live (atChild (x:=x.pre) pre mk (.inl rfl)))
  refine ⟨l,t,?_⟩
  intro c
  rw [e,tt]
  cases q:dec c with
  | none=>simp [Native.fill,q]
  | some d=>
    have z:=ratio orig bank stable pre sites valid d (order _ _ q)
    unfold bid at z
    simp [Native.fill,twiceRow,q]
    omega

#print axioms bankExact
#print axioms childRows
#print axioms doorRows
end Anchor
end WordAudit
-- WordAuditBindChart.lean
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
  {sc : Scalars P} {u : Input F P} {X Y : ParityPrice.Lex P}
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

namespace Gather.Chart
open WordBootAuxCPU (atPC)
variable {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f}
    {file : File b} {prog : List Code} {pc p R w a d K : Nat}
    {V : Store} {M : Nat→Int}


def writeBlock : Cmd:=.store .label (.reg .terms) (.reg .old) .zero (.reg .blk)
def writePos : Cmd:=.store .label (.reg .terms) (.reg .outer) .zero (.reg .dig)

def chart (pc:Nat):List Code:=[
  .lit .blk 0,.lit .dig 0,.lit .seen 0,
  .branch (.reg .terms) .zero (pc+10),.compute false .terms dec,
  .execute true writeBlock,.execute true writePos,
  .compute false .blk bumpBlock,.compute false .dig bumpDigit,.ordinary (.jump (pc+3))]

def Site (prog:List Code) (pc:Nat):=∀i<10,prog.getD (pc+i) (.ordinary .abort)=(chart pc).getD i (.ordinary .abort)
structure Done (old h:Mem b) (n R w k:Nat) :Prop where
  off:∀l,l≠.label→h l=old l
  cells:∀d,k≤d→d<n→∃i j,i<R ∧ j<w ∧ desc w n (i,j)=some d ∧
    get h .label d 2 0=i ∧ get h .label d 3 0=j

theorem putAux {cmd:Cmd} (space : Small b p)
    (inst : prog.getD p (.ordinary .abort)=.execute true cmd)
    (run : Exec file.aux file.env cmd h t) :
    Tick C I prog (atPC σ file p)
      (.step (atPC σ {file with aux:=h} (p+1))) (t+1) := by
  unfold Tick Native.fetch atPC
  change Do C I (go σ p) file (prog.getD (idx b p).val _) _ _
  rw [idx_eq space,inst]
  simpa only [onward,next,go,idx_eq space,File.save,reduceCtorEq,ite_true] using
    (Do.execute (C:=C) (I:=I) (σ:=go σ p) (H:=file) (lane:=true) run)

theorem iterate (layout : Site prog pc) (room : Small b (pc+10))
    (size : Small b (n+1))
    (q : Place file.env 2 3 R w n k i j)
    (tab : n≤R*w)
    (paid : Done old file.aux n R w k) :
    ∃ out, Run C I prog (atPC σ file (pc+3)) (.step (atPC σ out (pc+10))) (6+48*k) ∧
      Done old out.aux n R w 0 ∧ out.main=file.main ∧ Setup out.env 2 3 R w := by
  induction k generalizing file i j with
  | zero =>
    have yes := branch (C:=C) (I:=I) (σ:=σ) (file:=file) (p:=pc+3)
      (room.down (by omega)) (layout 3 (by decide)) q.rem
    rw [ite_eq_left rfl] at yes
    exact ⟨_,.one yes,paid,rfl,q.toSetup⟩
  | succ k ih =>
    have no := branch (C:=C) (I:=I) (σ:=σ) (file:=file) (p:=pc+3)
      (room.down (by omega)) (layout 3 (by decide)) q.rem
    rw [ite_eq_right (Nat.succ_ne_zero k)] at no
    have hi:=limits q tab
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

    have pos : Place g.env 2 3 R w (n-1) k i j :=
      ⟨setup,one_bound sk,ix,jx,by omega,q.col⟩
    let b₁:=put file.aux .label k 2 0 i
    let b₂:=put b₁ .label k 3 0 j
    have wi:Exec g.aux g.env writeBlock b₁ 5:=
      .store (var_read pos.rem) (var_read pos.source) zero_read (var_read ix)
    have wj:Exec b₁ g.env writePos b₂ 5:=
      .store (var_read pos.rem) (var_read pos.target) zero_read (var_read jx)
    have sub₂:=putAux (C:=C) (I:=I) (σ:=σ) (file:=g) (p:=pc+5)
      (room.down (by omega)) (layout 5 (by decide)) wi
    have sub₃:=putAux (C:=C) (I:=I) (σ:=σ) (file:={g with aux:=b₁}) (p:=pc+6)
      (room.down (by omega)) (layout 6 (by decide)) wj
    obtain ⟨ρ',i',j',moved,next⟩:=advance (C:=C) (I:=I) (σ:=σ) (file:={g with aux:=b₂})
      (p:=pc+7) (room.down (by omega)) (layout 7 (by decide)) (layout 8 (by decide)) pos hi
    rw [show n-1+1=n by omega] at next
    have jump:=WordBootAuxCPU.jumpAt (C:=C) (I:=I) (σ:=σ) (H:={g with aux:=b₂,env:=ρ'})
      (pc:=pc+9) (dest:=pc+3) (room.down (by omega)) (layout 9 (by decide))
    have add:Done old b₂ n R w k:=by
      refine ⟨fun l nl=>by rw [←paid.off l nl];funext i₀ j₀ k₀;simp [b₂,b₁,put,nl],?_⟩
      intro d le ln
      have sd:=size.down (show d≤n+1 by omega)
      have same (a:Nat) (sa:Small b a):get b₂ .label d a 0=
          if d=k ∧ a=3 then (j:Int) else if d=k ∧ a=2 then (i:Int) else get file.aux .label d a 0:=by
        unfold b₂ b₁
        rw [read_put _ _ _ sd sa small_zero _ _ _ jx.fit,read_put _ _ _ sd sa small_zero _ _ _ ix.fit]
        simp
      rw [same 2 pos.source.small,same 3 pos.target.small]
      rcases Nat.eq_or_lt_of_le le with rfl|lt
      · exact ⟨i,j,hi,q.col,by simp [desc,show i*w+j<n by omega,show n-1-(i*w+j)=k by omega],
          by simp,by simp⟩
      simpa [show d≠k by omega] using paid.cells d lt ln
    obtain ⟨out,ev,finished,aux,ok⟩:=ih (file:={g with aux:=b₂,env:=ρ'}) next add
    have now := Run.more no (.more sub₁ (.more sub₂ (.more sub₃ (moved.append (.more jump ev)))))
    refine ⟨out,?_,finished,aux,ok⟩
    rw [show 6+48*(k+1)=6+(5+(6+(6+(24+(1+(6+48*k)))))) by omega]
    exact now

theorem load (layout : Site prog pc) (room : Small b (pc+10))
    (size : Small b (n+1)) (width : 0<w)
    (s : Setup file.env 2 3 R w) (count : atReg file.env .terms n)
    (tab : n≤R*w) :
    ∃ out, Run C I prog (atPC σ file pc) (.step (atPC σ out (pc+10))) (9+48*n) ∧
      Done file.aux out.aux n R w 0 ∧ out.main=file.main ∧ Setup out.env 2 3 R w := by
  let g:={file with env:=bind file.env .blk 0}
  let y:={g with env:=bind g.env .dig 0}

  let z:={y with env:=bind y.env .seen 0}
  have t₁:=putZero (C:=C) (I:=I) (σ:=σ) (file:=file) (l:=.blk) (p:=pc)
    (room.down (by omega)) (layout 0 (by decide))
  have t₂:=putZero (C:=C) (I:=I) (σ:=σ) (file:=g) (l:=.dig) (p:=pc+1)
    (room.down (by omega)) (layout 1 (by decide))

  have t₃:=putZero (C:=C) (I:=I) (σ:=σ) (file:=y) (l:=.seen) (p:=pc+2)
    (room.down (by omega)) (layout 2 (by decide))
  have pos : Place z.env 2 3 R w n n 0 0 :=
    ⟨((s.more .blk (by simp) _).more .dig (by simp) _).more .seen (by simp) _,
      hold (hold (hold count (by decide)) (by decide)) (by decide),
      hold (hold (one_bound small_zero) (by decide)) (by decide),
      hold (one_bound small_zero) (by decide),by simp,width⟩
  obtain ⟨out,ev,done,e,ok⟩:=iterate (C:=C) (I:=I) (σ:=σ) (file:=z) (old:=file.aux)
    layout room size pos tab ⟨fun _ _=>rfl,fun _ _ _=>False.elim (by omega)⟩
  refine ⟨out,?_,done,e,ok⟩
  rw [show 9+48*n=1+(1+(1+(6+48*n))) by omega]
  exact .more t₁ (.more t₂ (.more t₃ ev))

#print axioms load
end Gather.Chart
end Salary
end WordRAM.Native.Low32
-- WordAuditBindPayRead.lean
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


namespace Sweep.Pocket
open WordRAM Native Low32 Chrono Tint
open WordRAM.Native.Virtual.Feed (Credits)
open WordAudit.Schur
variable {wid N m K:Nat} {h g:Mem wid} {S T:File wid} {arg:Virtual.Feed.Map}
  {V V':Store} {M M':Nat→Int} {dec:Coord→Option Nat} {bank:Nat→Nat→Int} {tab:TensorBlocks.Table}

theorem Protected.whole (p:Protected h g) (sm:Small wid 66) (q:Nat) (sq:q≤66)
    (bad:q≠29) (free:q≠8) (i j:Nat): get g .gram q i j=get h .gram q i j:=by
  have m:Small wid (idx wid i).val:=(idx wid i).isLt
  have e:idx wid (idx wid i).val=idx wid i:=Fin.ext (idx_eq m)
  have r:=p.gr _ (sm.down sq) _ m bad (.inl free) j
  unfold WordRAM.get at r;rw [e] at r;exact r

theorem Protected.quote (p:Protected h g) (sm:Small wid 66)
    (s:Virtual.Feed.Slots h N m x arg):Virtual.Feed.Slots g N m x arg:=by
  have q:=p.whole sm 13 (by decide) (by decide) (by decide)
  have z:=p.eq sm
  exact ⟨(q 0 3).trans s.fixed,(q 0 1).trans s.origin,
    fun i hi=>(z 3 (by decide) i).trans (s.active i hi),s.bound,
    fun i hi=>(z 13 (by decide) _).trans (s.fwd _ hi),fun i hi=>(z 12 (by decide) _).trans (s.inv _ hi),
    fun i hi=>(z 15 (by decide) _).trans (s.plus _ hi),fun i hi=>(z 16 (by decide) _).trans (s.idle _ hi),
    fun i hi=>(z 0 (by decide) _).trans (s.block _ hi),fun i hi=>(z 18 (by decide) _).trans (s.marks _ hi),
    fun i hi pl=>⟨(q _ _).trans (s.send _ hi pl).1,(q _ _).trans (s.send _ hi pl).2⟩,
    fun i hi it eq=>(q _ _).trans (s.raw _ hi it eq),
    fun i hi it ne=>(q _ _).trans (s.affine _ hi it ne),s.valid,s.value⟩

theorem Protected.photo (p:Protected h g) (sm:Small wid 66)
    (tk:Photo.Taken h x N):Photo.Taken g x N:=by
  have q:=p.whole sm 28 (by decide) (by decide) (by decide)
  exact ⟨⟨fun i m=>(q _ _).trans (tk.plus _ m),fun i m=>(q _ _).trans (tk.idle _ m),
    fun i m=>(q _ _).trans (tk.mark _ m),fun i m _ u v=>(q _ _).trans (tk.prev i m _ u v)⟩,
    fun i m=>(q _ _).trans (tk.present _ m)⟩

theorem Protected.prices {bill:Bill}
    (p:Protected h S.main) (sn:Small wid N) (sm:Small wid 66)
    (en:Enabled tab sc u x) (paid:Debit a D y E bill) (ticks:bill.ticks=1)
    (s:Virtual.Feed.Slots h N m x arg)
    (cr:Credits sc u z x bank V M dec m arg)
    (frame:ReadFrame S T) (origin:get T.main .gram 13 0 1=m)
    (old:Centers.Intact V M m V' M') (tk:Photo.Taken h x N):
    Continuation sc u x T.main N V' M' dec m arg:=
  previous en paid ticks (p.quote sm s) cr frame sm sn origin old (p.photo sm tk)

#print axioms Protected.prices
end Sweep.Pocket
end WordAudit
