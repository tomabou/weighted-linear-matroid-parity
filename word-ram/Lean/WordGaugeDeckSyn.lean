import WordGaugeDeckWire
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


namespace Alumni
open Salary.Roster
open WordOrbit.Packed (previous back)
open PortBill (physical)
open Flat (atAxis baseBook fromAxis fromCut)
open Ingest (Same)
variable {c:Cursor sc u} {U:Harvest F P} {B H:File b} {L₀:Nat→Nat→Int} {K R₀ w₀:Nat}
variable {xs:List Nat}

open WordRAM.Native.Low32.Chrono.Tint.Archive (count size)
local notation "totalC" => WordRAM.Native.Low32.Chrono.Tint.Archive.count
local notation "totalT" => WordRAM.Native.Low32.Chrono.Tint.Archive.size
open Ingest (addr sw)

open Reopen Reopen.Gauge Reopen.Gauge.Heritage
open WordRAM.FieldCPU.DonorScan.Deck (read Site Pad Stable)
open WordBootGate (save)
open WordBootAuxCPU (atPC)
open WordRAM.Native.Low32.Chrono.Tint.Archive (Stationary apexE)

open WordRAM.FieldCPU.DonorScan.Deck.Issue (cmds len putIx Provides perform frame)
open WordRAM.FieldCPU.DonorScan.Deck (Ink compute)
open WordBootCursor (write write_read write_other)
variable {d₀ M:Nat} {τ:Ordinary.State b f₀}

open Reopen.Gauge.Device
open WordRAM.FieldCPU.DonorScan (RawReady Labels)
variable {g₁:Tray F} {ks:List Nat} {X:Ctrl F P}

open WordRAM.FieldCPU (state)
open ParityRectRun (jump)
open WordRAM.FieldCPU.DonorScan (archiveFront stateIndex activeQuery liveOpposite)
open WordRAM.Native.Low32.Chrono.Tint.Archive (Chain more reached)
open StencilPort (header)
open StencilStartup (directory)
open PortClip (Live Returned)
open PortChart (tape)
open RollKernel (Recipe)
variable {S:FiveStore.Store F} {Y:Ctrl F P} {l halt:Nat}

open WordRAM.Native.Low32.Chrono.Tint.Archive (InputMap startAt Unchanged)
open WordBootWeightInit (litAt)
open WordBootGate (ownEnv captureAt)
open WordRAM.FieldCPU.Gift (Charged)

open WordRAM.Native.Low32.Chrono.Tint.Archive (saved preserve stationary startAt)
open Ingest (Grid)
open WordOrbit.Address (axes)

structure Clear (h out:Mem b):Prop where
  stays:Unchanged h out
  old:∀j,get out .gram 15 j 0=get h .gram 15 j 0
theorem Clear.step (v:Clear h old) (w:Clear old out):Clear h out:=
  ⟨⟨fun _ sp n p o i j=>(w.stays.read _ sp n p o i j).trans (v.stays.read _ sp n p o i j),
    fun _ na=>(w.stays.other _ na).trans (v.stays.other _ na)⟩,fun j=>(w.old j).trans (v.old j)⟩

theorem Clear.line {r:Nat} (v:Frame h out 8 r) (sm:Small b 66):Clear h out:=by
  refine ⟨Archive.saved v,?_⟩
  intro j
  have e:=v.gr 15 (sm.down (by decide)) (idx b j).val (idx b j).isLt (.inl (by decide)) 0
  simpa only [get,show idx b (idx b j).val=idx b j from Fin.ext (idx_eq (idx b j).isLt)] using e

theorem Clear.names (v:Clear h out) (f:Found h c) (sm:Small b 66) :Found out c:=by
  have w:=v.stays.read 5 (sm.down (by decide)) (by decide) (by decide) (by decide)
  exact ⟨fun i mi=>(v.old _).trans (f.anchors i mi),
    fun i mi=>(w _ _).trans (f.key i mi),fun i mi=>(w _ _).trans (f.turn i mi),
    fun i mi=>(w _ _).trans (f.copy i mi),fun i mi=>(w _ _).trans (f.roster i mi)⟩

theorem routeRun (cfg : Ingest.Config file.env (span u) (totalC c) (totalT c))
    (map : InputMap file.main c) (legal : u.Legal) (re : Reach T sc u (contactAt c).x)
    (loc:Site prog b n [.execute false Archive.stageCmd]):
    ∃z,Run codec I prog (atPC σ file n) (.step (atPC σ {file with main:=z} (n+1)))
      (5+totalC c*(7+117*totalT c)) ∧ Clear file.main z ∧
      Grid z 16 1 (totalC c) (totalT c) (startAt c) := by
  obtain ⟨z,op,f,m⟩:=Archive.copy cfg map legal re
  refine ⟨z,.one ?_,⟨Archive.Plan.kept f,fun _=>f.gr _ (cfg.space.down (by decide)) _ _ small_zero (.inl (by decide))⟩,m⟩
  have fit:Small b n:=loc.cap.down (by omega)
  have code:Native.fetch prog (go σ n)=.execute false Archive.stageCmd:=by
    simp only [Native.fetch,go,idx_eq fit]; exact loc.line 0 (by decide)
  have nx:Ordinary.next (go σ n)=go σ (n+1):=by simp only [Ordinary.next,go,idx_eq fit]
  unfold Tick atPC
  rw [code,show 5+totalC c*(7+117*totalT c)=Ingest.cost 16 1 (totalC c) (totalT c) 74+1 by
    unfold Ingest.cost;rw [Nat.mul_comm 117,show 4+totalT c*(1+2*16+1+(1+2*1+1+1)+74+1+3)+3=7+totalT c*117 by omega];omega]
  rw [←nx];exact .execute op

theorem renewRun (re : Reach T sc u (after c))
    (idx : Flat.Index file.main (after c).book (axes (after c)) dir (N+1))
    (grid : Grid file.main 16 1 (totalC c) (totalT c) (startAt c))
    (a : Const file.env) (len : atReg file.env .terms N) (used : atReg file.env .old (totalT c))
    (loc:Site prog b n [.execute false Archive.prepCmd]):
    ∃z,Run codec I prog (atPC σ file n) (.step (atPC σ {file with main:=z} (n+1)))
      (13+94*N+30*totalT c) ∧ Clear file.main z ∧
      Chain z N c [] (totalC c) := by
  obtain ⟨y,op,fy,live⟩:=Start.writePresent a len used file.main
  obtain ⟨z,op₂,fz,v⟩:=Archive.startVisible a len y c
  have small:Small b (totalC c):=used.small.down (by change totalC c≤span u+2*totalC c;omega)
  have index := Compact.Indexed.station re.authorized.1.state.mounted.st re.authorized.1.state.even
  have l:=index.all.length_eq
  rw [Compact.count,Compact.capacity,show (after c).book.cs.length=totalC c from List.length_map _] at l
  have cur : Present z N (axes (after c)):=by
    intro i mi
    have e : i∈axes (after c) ↔ i<totalT c:=by
      rw [Chrono.dense re.authorized.1 (WordOrbit.Packed.renew c)]
      exact l.symm ▸ Iff.rfl
    rw [fz.gr _ (a.space.down (by decide)) _ (a.space.down (by decide)) (.inr (by decide)),live i mi]
    simp only [List.mem_range,e]
  have clean:Clear file.main z:=(Clear.line fy a.space).step (Clear.line fz a.space)
  refine ⟨z,.one ?_,clean,Chain.begin re v cur (preserve clean.stays a.space idx) ?_ small⟩
  · have fit:Small b n:=loc.cap.down (by omega)
    have code:Native.fetch prog (go σ n)=.execute false Archive.prepCmd:=by
      simp only [Native.fetch,go,idx_eq fit]; exact loc.line 0 (by decide)
    have nx:Ordinary.next (go σ n)=go σ (n+1):=by simp only [Ordinary.next,go,idx_eq fit]
    unfold Tick atPC
    rw [code,show 13+94*N+30*totalT c=4+N*30+(4+totalT c*30)+(4+N*64)+1 by omega,←nx]
    exact .execute (.both op op₂)
  intro j mj i mi
  have sj:=small.down (Nat.le_of_lt mj)
  have ss:=a.space.down (show 16≤66 by decide)
  rw [fz.gr _ ss _ sj (.inl (by decide)),fy.gr _ ss _ sj (.inl (by decide))]
  exact grid _ mj _ mi


theorem carry (w:Chain h N c [] (totalC c)) (a:Small b 66) (fr:Frame h out 8 r) (hr:27≤r):
    Chain out N c [] (totalC c):=by
  refine ⟨w.order,w.limit,w.fit,?_,fun _ m k=>by omega,fun i mi=>?_⟩
  · intro j mj
    have y:=w.pending _ mj
    have sk:=w.fit.down (Nat.le_of_lt mj)
    exact ⟨fun _ m=>(fr.gr 8 (a.down (by decide)) 3 (a.down (by decide)) (.inr (by omega)) _).trans
        (y.live _ m),
      (fr.gr 2 (a.down (by decide)) _ sk (.inl (by decide)) _).trans y.apex,
      fun _ m=>(fr.gr 4 (a.down (by decide)) _ sk (.inl (by decide)) _).trans (y.mask _ m),
      fun _ m=>(fr.gr 16 (a.down (by decide)) _ sk (.inl (by decide)) _).trans (y.before _ m),y.scope⟩
  exact (fr.gr 8 (a.down (by decide)) 20 (a.down (by decide)) (.inr (by omega)) _).trans (w.vis i mi)

def aliasCmd:List Code:=[.execute false flagsCmd,.execute false project,.execute false sendCmd]
def aliasFee (c:Cursor sc u):=5+totalC c*140+(20+82*span u+743*totalC c)+
  (4+physical u.n*82+(4+totalT c*157)+1)
theorem aliasRun (p:Plan file.env c) (terms:atReg file.env .terms (physical u.n))
    (v:Found file.main c) (legal:u.Legal) (re:Reach T sc u (contactAt c).x)
    (ix:Flat.Index file.main (after c).book (Flat.axes (after c)) dir (physical u.n+1))
    (ch:Chain file.main (physical u.n) c [] (totalC c)) (loc:Site prog b n aliasCmd):
    ∃z q, Run codec I prog (atPC σ file n) (.step (atPC σ {file with main:=z} (n+3))) q ∧
      Clear file.main z ∧ Supply z c ∧ Chain z (physical u.n) c [] (totalC c) ∧ q≤aliasFee c:=by
  have e(i:Nat)(mi:i<3):Native.fetch prog (go σ (n+i))=aliasCmd.getD i (.ordinary .abort):=by
    have fit:Small b (n+i):=loc.cap.down (by change n+i≤n+3;omega)
    simp only [Native.fetch,go,idx_eq fit];exact loc.line i mi
  have nx(i:Nat)(mi:i<3):Ordinary.next (go σ (n+i))=go σ (n+i+1):=by
    have fit:Small b (n+i):=loc.cap.down (by change n+i≤n+3;omega)
    simp only [Ordinary.next,go,idx_eq fit]
  obtain ⟨y,a,f,t⟩:=tagKeys (codec:=codec) (I:=I) (σ:=go σ n) (file:=file) p v legal re (e 0 (by decide))
  have f₁:=Clear.line f p.space
  obtain ⟨z,cost,b₁,bill,g,s,_⟩:=projected (codec:=codec) (I:=I) (σ:=go σ (n+1)) (file:={file with main:=y}) p
    (f₁.names v p.space) legal re (e 1 (by decide))
  obtain ⟨w,b₂,h,l,q⟩:=invProgram (codec:=codec) (I:=I) (σ:=go σ (n+2)) (file:={file with main:=z})
    p s terms (e 2 (by decide))
  have c₀:=f₁.step ((Clear.line g p.space).step (Clear.line h p.space))
  have c₁:=carry (carry (carry ch p.space f (by decide)) p.space g (by decide)) p.space h (by decide)
  rw [show Ordinary.next (go σ n)=go σ (n+1) from nx 0 (by decide)] at a
  rw [nx 1 (by decide)] at b₁
  rw [nx 2 (by decide)] at b₂
  refine ⟨_,_,a.append (b₁.append b₂),c₀,stocked (preserve c₀.stays p.space ix) l q ?_,c₁,
    by unfold aliasFee;omega⟩
  intro i mi
  exact (h.gr 8 (p.space.down (by decide)) 29 (p.space.down (by decide)) (.inr (by decide)) _).trans
    ((g.gr 8 (p.space.down (by decide)) 29 (p.space.down (by decide)) (.inr (by decide)) _).trans (t _ mi))

#print axioms aliasRun
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
