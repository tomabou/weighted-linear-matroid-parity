import WordGrowColdKey
import WordRepackFirst
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7600
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat→Nat} {g : Birth F P}

namespace Tint
open Ordinary WordRelative.Source WordOrbit.Stamp.Color
variable {f₀ : Nat} {codec : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code} {T : TensorBlocks.Table}
    {G : Book P} {s : Frontline F P}
    {e e₁ e₂ : Expr} {x₁ x₂ z₁ z₂ : Int}

namespace Cold
open WordOrbit.Address (axes)
open Consult.Track.Flow (Flags)
open PortBill (physical)
open StencilPort (header)
open WordBootGate (save ownEnv captureAt)
open WordBootAuxCPU (atPC)
open WordBootWeightAbs (compAt)
open FieldCPU.Repair.Reseat (At)

variable {K:Nat} {L:Nat→Int} {D₀:Nat→Nat} {ok:Good T sc u (boot T sc u)}

theorem Preserved.has (a:Preserved h out) {X:ParityPrice.Lex P} (p:Has sc h n i X):
    Has sc out n i X:=by
  obtain ⟨α,r,d⟩:=p.present
  exact ⟨α,⟨r.addr,fun _ m=>(a.gr 0 small_zero (by decide) _ _).trans (r.read _ m),r.bound⟩,d⟩

theorem Preserved.cash (a:Preserved h out) (big:Small b 66)
    (w:Salary.Cash.Live sc h n j x D₀):
    Salary.Cash.Live sc out n j x D₀:=
  ⟨⟨fun i hi=>⟨(w.ready.1 i hi).1,a.has (w.ready.1 i hi).2⟩,w.ready.2.1,a.has w.ready.2.2⟩,
   fun i hi=>(a.gr 10 (big.down (by decide)) (by decide) _ _).trans (w.alias _ hi)⟩

theorem Preserved.dir (a:Preserved h out) (big:Small b 66) {xs:List Nat}
    (w:Repack.Active.Directory h D₀ xs n):Repack.Active.Directory out D₀ xs n:=
  ⟨w.zero,w.addr,fun _ m=>(a.gr 13 (big.down (by decide)) (by decide) _ _).trans (w.row _ m),w.bound⟩

theorem Preserved.first (a:Preserved file.main out) (ready:WordRAM.Native.Birth.First ok L K file):
    WordRAM.Native.Birth.First ok L K {file with main:=out}:=by
  obtain ⟨low,rich,J,y,prog,M,V,scJ,uJ,ini,started,build,slots⟩:=ready
  have sr:=build.ready.fixed.space
  have r5:=a.gr 5 (sr.down (by decide)) (by decide)
  have r6:=a.gr 6 (sr.down (by decide)) (by decide)
  have dig:=a.other .digit (by decide)
  refine ⟨⟨fun i hi=>⟨(low.base _ hi).1,a.has (low.base _ hi).2⟩,low.zero.1,a.has low.zero.2⟩,
    ?_,J,y,prog,M,V,scJ,uJ,ini,started,?_,slots⟩
  · obtain ⟨J',v,c,o₁,o₂,o₃,o₄,md⟩:=rich
    refine ⟨J',v,c,o₁,o₂,o₃,o₄,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> intros <;> change get out _ _ _ _=_
    · rw [r5];apply md.coord;assumption
    · rw [r5];apply md.buddy;assumption
    · rw [r5];apply md.direct;assumption
    · rw [r5];apply md.indirect;assumption
    · rw [r5];apply md.swing;assumption
    · rw [r6];exact md.line
    · rw [r6];exact md.top
    · rw [r6];exact md.mate
  refine ⟨⟨build.table.br,build.table.bw,build.table.aux,?_,build.table.norm,build.table.size⟩,
      build.supply,⟨⟨build.ready.grand,build.ready.shift,build.ready.next,build.ready.ix,
        build.ready.blk,build.ready.dig⟩,build.ready.num,build.ready.fixed⟩,build.rows⟩
  intro i hi;change get out _ _ _ _=_;unfold get;rw [dig];exact build.table.main _ hi

def code (T:TensorBlocks.Table):List Code:=
  [.capture .terms (.reg (header T)),
   .compute false .old (.add (.reg .old) (.reg .scale)),
   .execute false full,
   .compute false .old (.add (.reg .old) (.reg .labels)),
   .compute false .terms (.reg .inner)]

theorem restored (file:File b) (out:Mem b) {a c:Nat}
    (old:atReg file.env .old (a+1:Nat)) (terms:atReg file.env .terms c):
    save (save {(save (save file .terms N) .old a) with main:=out} .old (a+1:Nat))
      .terms c={file with main:=out}:=by
  suffices env:(save (save {(save (save file .terms N) .old a) with main:=out} .old (a+1:Nat))
      .terms c).env=file.env from congrArg (fun e=>{file with main:=out,env:=e}) env
  funext r
  cases r <;> apply Subtype.ext <;> first | rfl | exact (decode terms.fit).trans terms.symm | exact (decode old.fit).trans old.symm

theorem native (C:Codec F f₀) (I:InputROM b f₀)
    (site:At p (code T) prog) (space:Small b (p+5))
    (dim:Probe.index σ (header T)=physical u.n)
    (legal:u.Legal)
    (ready:WordRAM.Native.Birth.First ok L K file)
    (zero:get file.main .gram 5 0 9=0) (tbl:Relay.Table file.main):
    ∃out j,Run C I prog (atPC σ file p) (.step (atPC σ {file with main:=out} (p+5))) j ∧
      j≤fee (physical u.n)+17 ∧ Preserved file.main out ∧
      WordRAM.Native.Birth.First ok L K {file with main:=out} ∧
      Flags out (physical u.n) (seed ok).x.line.desk ∧
      Marker.Stored out (seed ok).x.line ∧ Present out (physical u.n) (axes (seed ok).x):=by
  have retained:=ready
  obtain ⟨_,rich,J,y,P₀,M,V,scJ,uJ,ini,started,build,slots⟩:=ready
  obtain ⟨J',Y,program,sj,uj,eq,v,md⟩:=rich
  have old:atReg file.env .old (span u+1:Nat):=build.ready.ix
  have terms:atReg file.env .terms (grand u):=by rw [←uJ];exact build.ready.num
  have inner:atReg file.env .inner (grand u):=by rw [←uJ];exact build.ready.grand
  have cn:=build.ready.fixed
  have low:=site.lines (n:=5) rfl space
  have cap (i:Nat) (sm:i≤5):=space.down (show p+i≤p+5 by omega)
  have point (i:Nat) (lt:i<5):=low.line i lt
  have dim':WordRAM.Native.labelAt σ (.reg (header T))=physical u.n:=dim
  have sz:Small b (physical u.n):=by rw [←dim];exact (σ.ix (idx b (header T))).isLt
  have a:=captureAt (C:=C) (I:=I) (σ:=σ) (H:=file) (dst:=.terms) (a:=.reg (header T))
    (cap 0 (by decide)) (point 0 (by decide))
  rw [dim'] at a
  let A:=save file .terms (physical u.n)
  have ai:atReg A.env .old (span u+1:Nat):=old
  have val:Eval A.main A.env (.add (.reg .old) (.reg .scale)) (span u) 3:=by
    have eq:(((span u+1:Nat):Int)+(-1))=span u:=by omega
    exact eq ▸ Eval.add (h:=A.main) (var_read ai) (var_read (show atReg A.env .scale (-1) from cn.neg))
      (eq.symm ▸ nat_fits (old.small.down (Nat.le_succ _)))
  have d:=compAt (C:=C) (I:=I) (σ:=σ) (H:=A) (r:=.old)
    (cap 1 (by decide)) (point 1 (by decide)) val (old.small.down (Nat.le_succ _))
  let B:=save A .old (span u)
  have st:atReg B.env .old (span u):=ownEnv A .old (nat_fits (old.small.down (Nat.le_succ _)))
  have n:atReg B.env .terms (physical u.n):=ownEnv file .terms (nat_fits sz)
  have ct:Const B.env:=⟨cn.one,cn.neg,cn.space⟩
  have st':atReg B.env .old (span J'.u):=by rw [uj];exact st
  have bound:span J'.u≤physical u.n:=by
    rw [uj];unfold span physical;have:=legal.2.1;omega
  obtain ⟨Z,⟨q,exec,bill⟩,keep,f,m,active⟩:=install ct n st' v md zero tbl bound
  rw [eq] at f m active
  have e:=Salary.Gather.putMem (C:=C) (I:=I) (σ:=σ) (file:=B)
    (cap 2 (by decide)) (point 2 (by decide)) exec
  let D:File b:={B with main:=Z}
  have plus:Eval Z D.env (.add (.reg .old) (.reg .labels)) (span u+1:Nat) 3:=by
    have a:atReg D.env .old (span u):=st
    rw [Int.natCast_succ]
    exact .add (var_read a) (var_read ct.one) (by rw [←Int.natCast_succ];exact old.fit)
  have g:=compAt (C:=C) (I:=I) (σ:=σ) (H:=D) (r:=.old)
    (cap 3 (by decide)) (point 3 (by decide)) plus old.fit
  let E:=save D .old (span u+1:Nat)
  have R:atReg E.env .inner (grand u):=inner
  have last:=compAt (C:=C) (I:=I) (σ:=σ) (H:=E) (r:=.terms)
    (cap 4 (by decide)) (point 4 (by decide)) (var_read R) terms.fit
  have et:save E .terms (grand u)={file with main:=Z}:=restored (N:=physical u.n) file Z old terms
  rw [et] at last
  exact ⟨Z,_,.more a (.more d (.more e (.more g (.one last)))),by omega,keep,keep.first retained,f,m,active⟩
#print axioms native
end Cold
end Tint
end WordRAM.Native.Low32.Chrono
