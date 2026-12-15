import WordGaugeChildSpray
import WordGaugeChildTip
import WordGaugeRecord
import WordAuditBindLookup
import WordCPUMixed

/-! Materialize the child page, row directory and selection comparator on
the same immutable image. No second copy of the Gram matrix is needed. -/
namespace WordAudit.Foreign.Exact.Select.Stamp
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortEpoch.Physical.Sparse (bitReal)
open WordRAM Native Ordinary
open WordRAM.Native.Low32.Chrono
open Probe (Lines)
open WordBootAuxCPU (atPC)
open WordBootGate (save ownEnv)
open WordBootWeightInit (litAt)
open WordOrbit.Address (axes)
open WordAudit.Anchor (bid)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u:Input F P} {sc:Scalars P} {x z:Sheet F P}
  {b f pc m r w k j i a top N:Nat} {buf:Nat→Nat→Int} {name:Nat→Nat} {mapping:Coord→Option Nat}
  {σ:State b f} {H Y Z U:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code} {V:Store}

def finish:List Code:=[.lit .scale 1,.lit .terms 2,.lit .seen 5,.lit .old (-1)]
def code (pc:Nat):List Code:=Spray.Tip.code++(Spray.code (pc+4)++finish)
theorem length (pc:Nat):(code pc).length=18:=rfl

structure Frame (H Y:File b) (j:Nat) : Prop where
  main:Y.main=H.main
  other:∀v,v≠.label→v≠.coeff→Y.aux v=H.aux v
  label:∀x y t,Small b y→Small b t→(y≠2∨t≠1∧t≠2)→(t≠j∨y≠1∧y≠4∧y≠5)→
    get Y.aux .label x y t=get H.aux .label x y t
  coeff:∀x y t,Small b y→Small b t→(t≠j∨y≠2∧y≠5)→
    get Y.aux .coeff x y t=get H.aux .coeff x y t

theorem frame (p:Spray.Tip.Frame H U) (q:Spray.Frame U Y j) (a:Z.main=Y.main) (t:Z.aux=Y.aux):
    Frame H Z j:=by
  refine ⟨a.trans (q.main.trans p.main),?_,?_,?_⟩
  · intro v l c;rw [t,q.other _ l c,p.other _ l]
  · intro x y z sy sz off safe
    rw [t,q.read _ x y z sy sz (by grind),p.read x y z sy sz off]
  intro x y z sy sz safe
  rw [t,q.read _ x y z sy sz (by grind)]
  unfold WordRAM.get
  rw [p.other _ (by decide)]

structure Data (sc:Scalars P) (u:Input F P) (z x:Sheet F P) (buf:Nat→Nat→Int)
    (k j:Nat) (H:File b) (name:Nat→Nat) (mapping:Coord→Option Nat)
    (top r w N a m:Nat) (V:Store):Prop where
  input : Spray.InputAt H.main (axes x) name N a
  idx : Index H.main N x.book
  record : Low32.Chrono.Record.Data H.main N x
  ages : WordOrbit.Address.Fits x name top
  bound : Small b top
  limit : Small b m
  rank : j∈x.book.cs
  first : (x.book.link j).1<N
  head : x.book.tip j∈axes x
  gate : Notify.entry x k∈axes x
  size : 2*grand u≤N
  small : Small b k
  safe : Room b 2 1 16 w
  ordered : (order r w).filterMap mapping=(List.range (grand u)).reverse
  bounded : ∀a d,(V a d).natAbs≤16
  matrix : Table H.aux V m r w
  labels : a+x.book.tip j<m ∧ ∀i∈chosen x j,a+i<m ∧
    ∀d,V (a+i) d-V (a+x.book.tip j) d =
      Native.fill mapping (fun t=>2*bid z buf (grand u) x j i t) d
  orientation:∀d<grand u,get H.aux .coeff d 1 0=2*ForestLine.coeff x.pre.line.desk.shelf.B d
  active:∀d<grand u,get H.aux .coeff d 3 k=
    bit (decide (2*d∈bitReal sc u x.pre.line x.book k))
  real:∀i<2*grand u,get H.aux .coeff i 4 k=bit (decide (i∈bitReal sc u x.pre.line x.book k))
  place:∀d<grand u,∃i t,i<r ∧ t<w ∧ mapping (i,t)=some d ∧
    get H.aux .label d 2 0=i ∧ get H.aux .label d 3 0=t

theorem completed (s:Data sc u z x buf k j H name mapping top r w N a m V)
    (reg:Spray.Ready H.env N j)
    (fr:Frame H Z j) (t:Z.aux=Y.aux)
    (tip:get U.aux .label j 2 1=name (x.book.tip j))
    (anch:get U.aux .label j 2 2=(a+x.book.tip j:Nat))
    (pass:Spray.Frame U Y j)
    (loaded:Spray.Loaded H.main Y.aux (axes x) name N j a 0)
    (f:Regs Z.env j) (g:Call Z.env 2 r w):
    Resident sc u z x buf k j Z name mapping j k top r w:=by
  have sm:=reg.space
  have cell (y:Nat) (hy:y≤66):Small b y:=sm.down hy
  have col:get Z.aux .label j 2 2=(a+x.book.tip j:Nat):=by
    rw [t,pass.read _ _ _ _ (cell _ (by decide)) (cell _ (by decide)) (by grind),anch]
  have head:get Z.aux .label j 2 1=name (x.book.tip j):=by
    rw [t,pass.read _ _ _ _ (cell _ (by decide)) (cell _ (by decide)) (by grind),tip]
  have item (i:Nat) (p:i∈axes x):get Z.aux .label (name i) 5 j=bit (x.book.sets j i):=by
    rw [t,loaded.member _ p (by omega)]
    exact s.idx.bits _ s.rank _ (s.input.inside _ p)
  have tag (i:Nat) (p:i∈axes x):get Z.aux .coeff (name i) 5 j=bit (decide (i∈x.routes j)):=by
    rw [t,loaded.traced _ p (by omega)]
    exact s.record _ s.rank _ (s.input.inside _ p)
  have table:Table Z.aux V m r w:=by
    constructor
    · intro p u i v j w;unfold WordRAM.get;rw [fr.other _ (by decide) (by decide)];exact s.matrix.digits _ u _ v _ w
    intro p u i v j w;unfold WordRAM.get;rw [fr.other _ (by decide) (by decide)];exact s.matrix.matrix _ u _ v _ w
  have en:=s.size
  refine ⟨⟨s.ages,s.bound,s.head,head,item,tag⟩,f,g,s.safe,
    ⟨m,V,s.ages,s.bound,s.limit,reg.child.small,s.ordered,table,cell _ (by decide),s.bounded,
      ⟨_,s.labels.1,col⟩,?_⟩,⟨?_,?_,?_,?_⟩,⟨?_,?_,item _ s.gate,reg.count.small.down en⟩⟩
  · intro i mi
    have live:i∈axes x:=(List.mem_filter.mp mi).1
    refine ⟨a+i,(s.labels.2 i mi).1,by rw [t,loaded.row _ live (by omega)],?_⟩
    intro v hv d
    have eq:a+x.book.tip j=v:=Int.ofNat_inj.mp (col.symm.trans hv)
    rw [←eq,(s.labels.2 i mi).2]
    cases hd:mapping d <;> simp [Native.fill,hd]
  · intro d ld;rw [fr.coeff d _ _ (cell _ (by decide)) small_zero (by omega)];exact s.orientation _ ld
  · intro d ld;rw [t,loaded.pair _ (by omega) (by omega)];exact s.idx.bits _ s.rank _ (by omega)
  · intro d ld;rw [fr.coeff d _ _ (cell _ (by decide)) s.small (by omega)];exact s.active _ ld
  · intro d ld
    obtain ⟨p,q,h,k,v,m,n⟩:=s.place d ld
    exact ⟨p,q,h,k,v,(fr.label d 2 0 (cell 2 (by decide)) small_zero (by omega) (by omega)).trans m,
      (fr.label d 3 0 (cell 3 (by decide)) small_zero (by omega) (by omega)).trans n⟩
  · intro i hi;rw [t,loaded.child _ (by omega) (by omega)];exact s.idx.bits _ s.rank _ (by omega)
  intro i hi;rw [fr.coeff i _ _ (cell _ (by decide)) s.small (by omega)];exact s.real _ hi

theorem last (loc:Lines b pc finish prog)
    (small:Small b 66) (d:atReg H.env .dig j) (hs:atReg H.env .blocks r) (ws:atReg H.env .width w):
    ∃Z,Run C I prog (atPC σ H pc) (.step (atPC σ Z (pc+4))) 4 ∧
      Z.main=H.main ∧ Z.aux=H.aux ∧ Regs Z.env j ∧ Call Z.env 2 r w:=by
  have cap (i:Nat) (h:i≤4):Small b (pc+i):=loc.cap.down (by change pc+i≤pc+4;omega)
  have p:Fits b 1:=small.down (by decide:1≤66)
  have q:Fits b 2:=small.down (by decide:2≤66)
  have t:Fits b 5:=small.down (by decide:5≤66)
  have n:Fits b (-1):=small.down (by decide:1≤66)
  let A:=save H .scale 1
  let B:=save A .terms 2
  let D:=save B .seen 5
  let E:=save D .old (-1)
  have u:=litAt (C:=C) (I:=I) (σ:=σ) (H:=H) (cap 0 (by decide)) (loc.line 0 (by decide)) p
  have v:=litAt (C:=C) (I:=I) (σ:=σ) (H:=A) (cap 1 (by decide)) (loc.line 1 (by decide)) q
  have s:=litAt (C:=C) (I:=I) (σ:=σ) (H:=B) (cap 2 (by decide)) (loc.line 2 (by decide)) t
  have h:=litAt (C:=C) (I:=I) (σ:=σ) (H:=D) (cap 3 (by decide)) (loc.line 3 (by decide)) n
  exact ⟨E,.more u (.more v (.more s (.one h))),rfl,rfl,⟨d,ownEnv H .scale p,ownEnv A .terms q,
    ownEnv B .seen t,ownEnv D .old n⟩,ownEnv A .terms q,hs,ws⟩

theorem native (loc:Lines b pc (code pc) prog)
    (s:Data sc u z x buf k j H name mapping top r w N a m V)
    (reg:Spray.Ready H.env N j) (hs:atReg H.env .blocks r) (ws:atReg H.env .width w):
    ∃Z q,Run C I prog (atPC σ H pc) (.step (atPC σ Z (pc+18))) q ∧
       q≤500*N+214 ∧ Frame H Z j ∧ Resident sc u z x buf k j Z name mapping j k top r w:=by
  unfold code at loc
  obtain ⟨l₀,l₁⟩:=Notify.segments loc
  obtain ⟨l₂,l₃⟩:=Notify.segments l₁
  have src:=s.input
  have mi:=s.rank
  have tipMem:=s.head
  have first:=s.idx.first _ mi
  have lastLink:=s.idx.last _ mi
  have seen:Small b (a+x.book.tip j):=s.limit.down (Nat.le_of_lt s.labels.1)
  obtain ⟨U,d,go,u₀,frame₀,tip,anch⟩:=Spray.Tip.native (C:=C) (I:=I) (σ:=σ)
    l₀ reg.toConst reg.child first lastLink (s.idx.bits _ mi _ s.first) (src.forward _ tipMem)
    src.anchor seen
  have rest (o:Reg) (z:Int) (l:Spray.Spare o) (orig:atReg H.env o z): atReg U.env o z:=by
    unfold atReg;rw [frame₀.regs _ l.1 l.2.1 l.2.2.1];exact orig
  have ready:Spray.Ready U.env N j:=⟨⟨rest _ _ (by unfold Spray.Spare; decide) reg.one,rest _ _ (by unfold Spray.Spare; decide) reg.neg,reg.space⟩,
    rest _ _ (by unfold Spray.Spare; decide) reg.count,rest _ _ (by unfold Spray.Spare; decide) reg.child⟩
  have supply:Spray.InputAt U.main (axes x) name N a:=by rw [frame₀.main];exact src
  obtain ⟨Y,o,st,cap,frame₁,loaded⟩:=Spray.native (C:=C) (I:=I) (σ:=σ) l₂ supply ready
  rw [frame₀.main] at loaded
  have set (o:Reg) (z:Int) (l:Spray.Spare o) (orig:atReg H.env o z): atReg Y.env o z:=by
    unfold atReg;rw [frame₁.regs _ l];exact rest _ _ l orig
  obtain ⟨Z,endRun,main,aux,regs,dims⟩:=last (C:=C) (I:=I) (σ:=σ) (H:=Y) l₃ reg.space
    (set _ _ (by unfold Spray.Spare; decide) reg.child) (set _ _ (by unfold Spray.Spare; decide) hs) (set _ _ (by unfold Spray.Spare; decide) ws)
  have fr:=frame frame₀ frame₁ main aux
  exact ⟨Z,_,go.append (st.append endRun),by omega,fr,completed s reg fr aux tip anch frame₁ loaded regs dims⟩

#print axioms native
end WordAudit.Foreign.Exact.Select.Stamp

