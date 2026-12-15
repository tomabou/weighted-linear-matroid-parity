import WordGrowColdDrum
namespace WordRAM.Native.Consult.Track.ColdRows
open Low32 Low32.Chrono Low32.Chrono.Tint
open Ordinary WordRelative.Source WordOrbit.Stamp.Color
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

open Ordinary WordRelative.Source WordOrbit.Stamp.Color
open Low32.Salary.Opening (free dirAt)
open PortBill (physical)
open Consult.Track.Flow (Flags)
open Flow.Fuse.Counter (Numbers)
open Native.Birth (shift)
open WordOrbit.Address (axes)
open WordBootPrimaryCPU (diff diff_eval)
open WordBootGate (ownEnv)
open WordBootAuxCPU (atPC)
open WordBootWeightAbs (compAt)
open FieldCPU.Repair.Reseat (At)
variable {T:TensorBlocks.Table} {ok:Good T sc u (boot T sc u)}
  {K:Nat} {L:Nat→Int} {D₀:Nat→Nat} {B H G J Z:File b} {Y:Mem b}
  {f₀:Nat} {codec:Codec F f₀} {I:InputROM b f₀} {σ:Ordinary.State b f₀} {prog:List Code}
open StencilPort (header)
open StencilStartup (directory)
open Probe (index)
open FieldCPU.Seal (slot)
open FieldCPU.Cold (dims seedNumbers restoreGrand)
open Alumni.Flag (Intact)

open FieldCPU (Start)
open StencilRelink (Buffer)
open RollCode (Tape pack)
variable {control:Ctrl F P} {X R₀:Tape F} {S:FiveStore.Store F} {width:Nat}

theorem delivered
    (cash:Salary.Cash.Live sc H.main (grand u) (free u) (seed ok).x (dirAt u))
    (dir:Repack.Active.Directory H.main (fun i=>Native.Birth.shift (grand u)+grand u+i) (seed ok).x.line.desk.shelf.axes
      (Native.Birth.shift (grand u)+grand u+span u))
    (pres:Tint.Cold.Preserved H.main B.main)
    (first:Native.Birth.First ok L K B)
    (flags:Flags B.main (physical u.n) (seed ok).x.line.desk)
    (marker:Marker.Stored B.main (seed ok).x.line)
    (present:Present B.main (physical u.n) (axes (seed ok).x))
    (nums:Numbers J.main (seed ok).x (span u))
    (frame:Flow.Fuse.Counter.Frame B.main J.main)
    (rc:Receipt J Z (seed ok).x)
    (eq:G.main=Z.main) (steady:Steady B G)
    (live:Native.Birth.Live G (grand u) (Native.Birth.shift (grand u)) (span u)):
    Signed ok L K G ∧ ∀ i j,get G.main .gram 2 i j=get H.main .gram 2 i j:=by
  have big:=live.fixed.space
  have bd:Preserved J.main G.main:=eq.symm ▸ rc.frame
  have m:=link frame bd big
  have a:=m.gr 8 (big.down (by decide)) (by decide) (by decide)
  have n:=bd.gr 13 (big.down (by decide)) (by decide)
  exact ⟨⟨steady.signed m first live,m.cash big (pres.cash big cash),m.dir (pres.dir big dir),m.flags big flags,
    fun i hi=>(a _ _).trans (marker _ hi),fun i hi=>(a _ _).trans (present _ hi),
    eq.symm ▸ rc.journal,⟨(n _ _).trans nums.topAt,(n _ _).trans nums.basis,(n _ _).trans nums.reals⟩⟩,
    fun i j=>(m.gr 2 (big.down (by decide)) (by decide) (by decide) i j).trans
      (pres.gr 2 (big.down (by decide)) (by decide) i j)⟩

theorem launch (codec:Codec F f₀) (I:InputROM b f₀)
    (site:At p (film T p) prog) (leg:u.Legal)
    (st:Start prog u (pack control X p) n)
    (buf:Buffer T S (physical u.n) width (directory T u.n) X)
    (d:Pane.Directory b n (directory T u.n) (physical u.n) X (seed ok).x.line id)
    (sealKeep:FieldCPU.Seal.kept (directory T u.n) (physical u.n) u X)
    (high:directory T u.n+64*physical u.n≤X.ix (header T+1))
    (fit:p+82≤n)
    (first:Native.Birth.First ok L K H)
    (cash:Salary.Cash.Live sc H.main (grand u) (free u) (seed ok).x (dirAt u))
    (dir:Repack.Active.Directory H.main (fun i=>Native.Birth.shift (grand u)+grand u+i) (seed ok).x.line.desk.shelf.axes
      (Native.Birth.shift (grand u)+grand u+span u))
    (count:get H.main .gram 5 0 9=0) (tbl:Relay.Table H.main):
    ∃Z G j,Run codec I prog (FieldCPU.state codec H (pack control X p))
      (.step (FieldCPU.state codec G (pack control Z (p+82)))) j ∧ j≤toll T u ∧
      Landed b n (p+82) T prog u (seed ok).x control S width X Z ∧ Signed ok L K G ∧
      ∀i j,get G.main .gram 2 i j=get H.main .gram 2 i j:=by
  unfold film at site
  obtain ⟨flagAt,rest⟩:=site.split (n:=5) rfl
  obtain ⟨dimAt,tail⟩:=rest.split (n:=20) rfl
  obtain ⟨seedAt,end₀⟩:=tail.split (n:=6) rfl
  obtain ⟨planAt,lastAt⟩:=end₀.split (n:=47) rfl
  let σ:=Ordinary.lower b codec (pack control X p)
  have ready:=basis first
  have room:=ready.fixed.space
  have old:=(Flow.Fuse.Stage.clean codec st d.cap (room.down (by decide))).2
  have pos:=leg.1
  have le:=leg.2.1
  have sz:1≤physical u.n:=by unfold physical;omega
  have tall:directory T u.n+64*physical u.n≤n:=high.trans (st.moves.2 _)
  have h:Small b (header T):=d.cap.down (by unfold directory at tall;omega)
  have bounds:Small b (slot (directory T u.n) (physical u.n)+1):=d.cap.down (by unfold FieldCPU.Seal.slot;omega)
  have dim:index σ (header T)=physical u.n:=(old _ h).trans buf.live.dim
  have cnt:index σ (slot (directory T u.n) (physical u.n)+1)=ParityPriceDigits.count u:=
    (old _ bounds).trans sealKeep.2
  obtain ⟨out,j,r₀,c₀,pres,init,flags,marker,present⟩:=Tint.Cold.native codec I flagAt
    (d.cap.down (by omega)) dim leg first count tbl
  let B:File b:={H with main:=out}
  obtain ⟨τ,J,r₁,g,y,a,fixed,dat,blank,mem,s₁⟩:=dimmed (codec:=codec) (I:=I) (H:=B) dimAt
    leg (seed ok).ok.state.even ready.fixed dim cnt bounds (d.cap.down (by omega))
  obtain ⟨D,r₂,nums,frame,s₂,ti,tj,zero⟩:=counters (codec:=codec) (I:=I) seedAt leg
    (s₁.const ready.fixed) g a (d.cap.down (by omega)) ok
  have fr:Flow.Fuse.Counter.Frame B.main D.main:=mem ▸ frame
  have cnt₀:get B.main .gram 5 0 9=0:=(pres.gr 5 (room.down (by decide)) (by decide) _ _).trans count
  have cnt₁:get D.main .gram 5 0 9=0:= (fr.same 5 0 9
    (.inl (by rw [idx_eq (room.down (by decide:5≤66))];decide))).trans cnt₀
  obtain ⟨Z,E,r₃,land,rc⟩:=install (C:=codec) (I:=I) planAt leg st buf d sealKeep high (by omega)
    (show Ordinary.lower b codec (pack control X p)=σ from rfl) g y dat blank fixed
    (s₂.const (s₁.const ready.fixed)) zero ti tj cnt₁
  have old₁:=(Flow.Fuse.Stage.clean codec land.start d.cap (room.down (by decide))).2
  have gi:index (Ordinary.lower b codec (pack control Z (p+78))) 16=grand u:=
    (old₁ 16 (room.down (by decide))).trans land.g
  have s₃:Steady B E:=(s₁.trans s₂).trans ⟨rc.aux,fun r _ _ _ i _ _ d=>rc.keep r d i⟩
  obtain ⟨G,r₄,eq,s₄,live⟩:=restored (codec:=codec) (I:=I) lastAt
    (d.cap.down fit) (basis init) s₃ gi
  have run:=(((r₀.append r₁).append r₂).append r₃).append r₄
  refine ⟨Z,G,_,run,?_,?_,delivered cash dir pres init flags marker present nums fr rc eq s₄ live⟩
  · have c₁:=price ok leg
    unfold toll
    omega
  exact ⟨Consult.Track.startAt land.start (Nat.le_refl n) fit,land.buffer,land.dir,land.sealKeep,land.table,
    land.same,land.g,land.dim⟩

def overhead (T:TensorBlocks.Table):=Tint.Cold.fee 1+2000+13*header T

theorem tollBound (T:TensorBlocks.Table) (leg:u.Legal):
    toll T u≤overhead T*(physical u.n+1):=by
  have cap:=(WordAudit.sizes leg).2.1
  unfold toll overhead Tint.Cold.fee Alumni.Flag.Recover.fee
  simp only [Alumni.Flag.Recover.atCell,Alumni.Flag.Recover.stem,Alumni.Flag.Recover.offset,
    ite_true,Nat.mul_one,Nat.mul_add,Nat.add_mul]
  omega

#print axioms tollBound
#print axioms launch
end WordRAM.Native.Consult.Track.ColdRows
