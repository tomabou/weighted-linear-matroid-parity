import WordGaugeBitmapRetain
import WordGaugeDeckContactFrame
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

structure Solid (h out:Mem b):Prop where
  stays:Unchanged h out
  old:∀j,get out .gram 15 j 0=get h .gram 15 j 0
  cell:∀i,get out .gram 8 4 i=get h .gram 8 4 i
theorem Solid.step (v:Solid h old) (w:Solid old out):Solid h out:=
  ⟨⟨fun _ sp n p o i j=>(w.stays.read _ sp n p o i j).trans (v.stays.read _ sp n p o i j),
    fun _ na=>(w.stays.other _ na).trans (v.stays.other _ na)⟩,fun j=>(w.old j).trans (v.old j),
    fun i=>(w.cell i).trans (v.cell i)⟩

theorem Solid.line {r:Nat} (v:Frame h out 8 r) (sm:Small b 66) (ne:r≠4 := by decide):Solid h out:=by
  refine ⟨Archive.saved v,?_,v.gr _ (sm.down (by decide)) _ (sm.down (by decide)) (.inr (Ne.symm ne))⟩
  intro j
  have e:=v.gr 15 (sm.down (by decide)) (idx b j).val (idx b j).isLt (.inl (by decide)) 0
  simpa only [get,show idx b (idx b j).val=idx b j from Fin.ext (idx_eq (idx b j).isLt)] using e

theorem Solid.names (v:Solid h out) (f:Found h c) (sm:Small b 66) :Found out c:=by
  have w:=v.stays.read 5 (sm.down (by decide)) (by decide) (by decide) (by decide)
  exact ⟨fun i mi=>(v.old _).trans (f.anchors i mi),
    fun i mi=>(w _ _).trans (f.key i mi),fun i mi=>(w _ _).trans (f.turn i mi),
    fun i mi=>(w _ _).trans (f.copy i mi),fun i mi=>(w _ _).trans (f.roster i mi)⟩

theorem routeGuard (cfg : Ingest.Config file.env (span u) (totalC c) (totalT c))
    (map : InputMap file.main c) (legal : u.Legal) (re : Reach T sc u (contactAt c).x)
    (loc:Site prog b n [.execute false Archive.stageCmd]):
    ∃z,Run codec I prog (atPC σ file n) (.step (atPC σ {file with main:=z} (n+1)))
      (5+totalC c*(7+117*totalT c)) ∧ Solid file.main z ∧
      Grid z 16 1 (totalC c) (totalT c) (startAt c) := by
  obtain ⟨z,op,f,m⟩:=Archive.copy cfg map legal re
  refine ⟨z,.one ?_,⟨Archive.Plan.kept f,fun _=>f.gr _ (cfg.space.down (by decide)) _ _ small_zero (.inl (by decide)),
      fun i=>by
        have q:=f.gr 8 (cfg.space.down (by decide)) 4 (idx b i).val (idx b i).isLt (.inl (by decide))
        simpa only [get,show idx b (idx b i).val=idx b i from Fin.ext (idx_eq (idx b i).isLt)] using q⟩,m⟩
  have fit:Small b n:=loc.cap.down (by omega)
  have code:Native.fetch prog (go σ n)=.execute false Archive.stageCmd:=by
    simp only [Native.fetch,go,idx_eq fit]; exact loc.line 0 (by decide)
  have nx:Ordinary.next (go σ n)=go σ (n+1):=by simp only [Ordinary.next,go,idx_eq fit]
  unfold Tick atPC
  rw [code,show 5+totalC c*(7+117*totalT c)=Ingest.cost 16 1 (totalC c) (totalT c) 74+1 by
    unfold Ingest.cost;rw [Nat.mul_comm 117,show 4+totalT c*(1+2*16+1+(1+2*1+1+1)+74+1+3)+3=7+totalT c*117 by omega];omega]
  rw [←nx];exact .execute op

theorem renewGuard (re : Reach T sc u (after c))
    (idx : Flat.Index file.main (after c).book (axes (after c)) dir (N+1))
    (grid : Grid file.main 16 1 (totalC c) (totalT c) (startAt c))
    (a : Const file.env) (len : atReg file.env .terms N) (used : atReg file.env .old (totalT c))
    (loc:Site prog b n [.execute false Archive.prepCmd]):
    ∃z,Run codec I prog (atPC σ file n) (.step (atPC σ {file with main:=z} (n+1)))
      (13+94*N+30*totalT c) ∧ Solid file.main z ∧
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
  have clean:Solid file.main z:=(Solid.line fy a.space).step (Solid.line fz a.space)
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


theorem aliasGuard (p:Plan file.env c) (terms:atReg file.env .terms (physical u.n))
    (v:Found file.main c) (legal:u.Legal) (re:Reach T sc u (contactAt c).x)
    (ix:Flat.Index file.main (after c).book (Flat.axes (after c)) dir (physical u.n+1))
    (ch:Chain file.main (physical u.n) c [] (totalC c)) (loc:Site prog b n aliasCmd):
    ∃z q, Run codec I prog (atPC σ file n) (.step (atPC σ {file with main:=z} (n+3))) q ∧
      Solid file.main z ∧ Supply z c ∧ Chain z (physical u.n) c [] (totalC c) ∧ q≤aliasFee c:=by
  have e(i:Nat)(mi:i<3):Native.fetch prog (go σ (n+i))=aliasCmd.getD i (.ordinary .abort):=by
    have fit:Small b (n+i):=loc.cap.down (by change n+i≤n+3;omega)
    simp only [Native.fetch,go,idx_eq fit];exact loc.line i mi
  have nx(i:Nat)(mi:i<3):Ordinary.next (go σ (n+i))=go σ (n+i+1):=by
    have fit:Small b (n+i):=loc.cap.down (by change n+i≤n+3;omega)
    simp only [Ordinary.next,go,idx_eq fit]
  obtain ⟨y,a,f,t⟩:=tagKeys (codec:=codec) (I:=I) (σ:=go σ n) (file:=file) p v legal re (e 0 (by decide))
  have f₁:=Solid.line f p.space
  obtain ⟨z,cost,b₁,bill,g,s,_⟩:=projected (codec:=codec) (I:=I) (σ:=go σ (n+1)) (file:={file with main:=y}) p
    (f₁.names v p.space) legal re (e 1 (by decide))
  obtain ⟨w,b₂,h,l,q⟩:=invProgram (codec:=codec) (I:=I) (σ:=go σ (n+2)) (file:={file with main:=z})
    p s terms (e 2 (by decide))
  have c₀:=f₁.step ((Solid.line g p.space).step (Solid.line h p.space))
  have c₁:=carry (carry (carry ch p.space f (by decide)) p.space g (by decide)) p.space h (by decide)
  rw [show Ordinary.next (go σ n)=go σ (n+1) from nx 0 (by decide)] at a
  rw [nx 1 (by decide)] at b₁
  rw [nx 2 (by decide)] at b₂
  refine ⟨_,_,a.append (b₁.append b₂),c₀,stocked (preserve c₀.stays p.space ix) l q ?_,c₁,
    by unfold aliasFee;omega⟩
  intro i mi
  exact (h.gr 8 (p.space.down (by decide)) 29 (p.space.down (by decide)) (.inr (by decide)) _).trans
    ((g.gr 8 (p.space.down (by decide)) 29 (p.space.down (by decide)) (.inr (by decide)) _).trans (t _ mi))

end Alumni
end Tint
end WordRAM.Native.Low32.Chrono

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

open WordRAM.Native.Low32.Chrono.Tint.Archive (preserve)
open WordRAM.FieldCPU.DonorScan.Deck (Filled)

theorem preludeGuard (loc:Site prog b n (prologue T)) (s:Sources file.main c)
    (plane:atReg file.env .seen 22) (neg:atReg file.env .scale (-1))
    (g:read σ 16=grand u) (phys:read σ (header T)=physical u.n)
    (legal:u.Legal) (re:Reach T sc u (contactAt c).x) (next:Reach T sc u (after c))
    (sp:Small b (peak T u)):
    ∃Y t,Run codec I prog (atPC σ file n) (.step (atPC σ Y (n+13))) t ∧
      t≤prepFee c ∧ Solid file.main Y.main ∧ Y.aux=file.aux ∧ Packed Y.env T c ∧
      Supply Y.main c ∧ Chain Y.main (physical u.n) c [] (totalC c) ∧ Found Y.main c:=by
  have dim:=fits legal next
  obtain ⟨E,r₁,a,m,e⟩:=gatherRun (codec:=codec) (I:=I) loc.left s plane neg g
    (sp.down (by unfold peak;omega)) (sp.down (by unfold peak;omega))
  obtain ⟨z,r₂,k,grid⟩:=routeGuard (codec:=codec) (I:=I) (σ:=σ) (file:=E) a.toConfig
    (by rw [m];exact s.routes) legal re loc.right.left
  rw [m] at k
  obtain ⟨G,r₃,v,used,m',e'⟩:=refreshRun (codec:=codec) (I:=I) (file:={E with main:=z})
    loc.right.right.left a phys sp dim
  change G.main=z at m'
  rw [←m'] at grid k
  have idx:=preserve k.stays a.space s.flat
  obtain ⟨y,r₄,j,current⟩:=renewGuard (codec:=codec) (I:=I) (file:=G) (σ:=σ) next
    idx grid v.toConst v.count used loc.right.right.right.left
  have l:=k.step j
  obtain ⟨u₀,cost,r₅,c₀,v₀,cur,fee⟩:=aliasGuard (codec:=codec) (I:=I) (file:={G with main:=y})
    (σ:=σ) v.toPlan v.count (l.names s.names a.space) legal re (preserve l.stays a.space s.flat)
    current loc.right.right.right.right
  exact ⟨_,_,r₁.append (r₂.append (r₃.append (r₄.append r₅))),by unfold prepFee;omega,
    l.step c₀,e'.trans e,v,v₀,cur,(l.step c₀).names s.names a.space⟩

theorem readyGuard (loc:Site prog b n (readyCode T n)) (s:Sources file.main c)
    (plane:atReg file.env .seen 22) (neg:atReg file.env .scale (-1))
    (g:read σ 16=grand u) (phys:read σ (header T)=physical u.n)
    (legal:u.Legal) (re:Reach T sc u (contactAt c).x) (next:Reach T sc u (after c))
    (sp:Small b (peak T u)):
    ∃τ Y t,Run codec I prog (atPC σ file n) (.step (atPC τ Y (n+84))) t ∧
      t≤readyFee T c ∧ Solid file.main Y.main ∧ Y.aux=file.aux ∧
      Boot Y.env c (room T u) (block T u) ∧ atReg Y.env .ti (totalC c) ∧
      Supply Y.main c ∧ Chain Y.main (physical u.n) c [] (totalC c) ∧
      Filled τ (block T u) (room T u) 0 (totalT c) (logical c) (dense c) ∧
      Changes σ τ (room T u) (4*totalT c):=by
  obtain ⟨E,t₁,r₁,h₁,f,d,a,m,cur,found⟩:=preludeGuard (codec:=codec) (I:=I)
    loc.left s plane neg g phys legal re next sp
  obtain ⟨G,r₂,boot,plan,h,k⟩:=force (codec:=codec) (I:=I) (σ:=σ) (file:=E) loc.right.left a
  rw [←h] at m found
  obtain ⟨τ,Y,t₂,r₃,fields,keep,l,y,b,pos,fee⟩:=stage (codec:=codec) (I:=I) (σ:=σ)
    boot plan found m.map legal re next loc.right.right
  rw [←l] at m
  rw [←h,←l] at f cur
  exact ⟨τ,Y,_,r₁.append (r₂.append r₃),by unfold readyFee;omega,f,y.trans (k.trans d),
    b,pos,m,cur,fields,keep⟩
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono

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

open WordRAM.FieldCPU.DonorScan.Deck (Filled)

theorem readyCtrlGuard (a:Recipe .rect (2*l) (4*l+1)) (front back:List Code)
    (s:Sources file.main c) (plane:atReg file.env .seen 22) (neg:atReg file.env .scale (-1))
    (g:X.index 16=grand u) (phys:X.index (header a.tab)=physical u.n)
    (legal:u.Legal) (re:Reach a.tab sc u (contactAt c).x) (next:Reach a.tab sc u (after c))
    (live:Live a.tab u S X)
    (bound:block a.tab u+physical u.n≤X.index (header a.tab+1))
    (pre:WordRAM.FieldCPU.Start (image a (launchDeck a.tab front) back halt) u (jump X front.length) n)
    (high:front.length+84≤n) (fit:Small b n) (sp:Small b (peak a.tab u))
    {rr:Nat→Nat} (ranks:GaugeRelocated.Ranks file.main m rr):
    let p:=room a.tab u
    let M:=block a.tab u
    let start:=launchDeck a.tab front
    ∃y Y t,Run codec I (image a start back halt) (state codec file (jump X front.length))
      (.step (state codec Y (jump y start.length))) t ∧
      t≤readyFee a.tab c ∧ WordRAM.FieldCPU.Start (image a start back halt) u (jump y start.length) (n+t) ∧
      Solid file.main Y.main ∧ Y.aux=file.aux ∧ Boot Y.env c p M ∧ atReg Y.env .ti (totalC c) ∧
      Live a.tab u S y ∧ Stowed a.tab y c p M ∧ Supply Y.main c ∧ Chain Y.main (physical u.n) c [] (totalC c) ∧
      GaugeRelocated.Ranks Y.main m rr ∧
      (∀i,i<24∨36<i→i<p∨p+physical u.n≤i→y.index i=X.index i) ∧
      y.field=X.field ∧ y.result=X.result ∧ y.value=X.value:=by
  intro p M start
  have sm:Small b 66:=sp.down (by unfold peak;omega)
  have h:=stateIndex (x:=X) codec (sp.down (show header a.tab≤peak a.tab u by
    unfold peak block directory;omega)) (fit.down (pre.moves.2 _))
  have l:=stateIndex (x:=X) codec (sm.down (show 16≤66 by decide)) (fit.down (pre.moves.2 _))
  obtain ⟨τ,Y,t,r,cost,frame,aux,boot,pos,supply,chain,cells,ch⟩:=readyGuard (codec:=codec) (I:=I)
    (σ:=lower b codec X) (launchSite a front back (halt:=halt) (fit.down high)) s plane neg
    (l.trans g) (h.trans phys) legal re next sp
  have ch':Changes (lower b codec X) τ p (physical u.n):=
    ⟨fun i si a b=>ch.1 _ si a (by have:=four legal next;unfold p at *;omega),ch.2⟩
  obtain ⟨run,pre'⟩:=reloadRun pre high r ch'
  obtain ⟨live',deck⟩:=stow boot pre fit ch' live cells bound
  have eq:start.length=front.length+84:=launchLength _ _
  rw [eq]
  exact ⟨_,_,_,run,cost,pre',frame,aux,boot,pos,live',deck,supply,chain,
    ⟨ranks.small,fun i mi=>(frame.stays.read 22 (sm.down (by decide)) (by decide) (by decide)
      (by decide) _ _).trans (ranks.read i mi)⟩,
    fun i h w=>by
      by_cases si:Small b i
      · rw [reload_eq _ _ si,ch'.1 _ si h w]
        exact stateIndex codec si (fit.down (pre.moves.2 i))
      exact ite_eq_right si,rfl,rfl,rfl⟩
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono

namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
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

open Reopen.Gauge.Device (required)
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

open WordRAM.FieldCPU.DonorScan.Deck (Filled)

open WordRAM.FieldCPU.DonorScan (afterNormalize normalizeLen normalizeTape completedSweep visited
  withNormalize normalizeSuffix driveBounds_ofLength LoopData raiseStart)
open Flat.Main (degree billOf total offset)
open StencilClipSpec (agrees)
open FiveBound (width)
open Reentry (Chart)
variable {W R:Nat} {L:Nat→Nat→Int} {weights:Ix b→Word b}

theorem seededGuard (a:Recipe .rect (2*l) (4*l+1)) (front back:List Code)
    (legal:u.Legal) (re:Reach a.tab sc u (contactAt c).x) (next:Reach a.tab sc u (after c))
    (w:W≤(u.n+2)^d) (z:Charged c H file L R₀ w₀ (WordRenewRoom.cap u W))
    (m:Hints H.main (src c)) (r:Record.Data H.main (physical u.n) (contactAt c).x)
    (g:X.index 16=grand u) (phys:X.index (header a.tab)=physical u.n)
    (live:Live a.tab u S X) (bound:block a.tab u+physical u.n≤X.index (header a.tab+1))
    (pre:WordRAM.FieldCPU.Start (image a (contactHead a.tab front d) back halt) u (jump X front.length) n)
    (high:front.length+106≤n) (fit:Small b n)
    (space:Small b (2*Flat.Main.offset d u.n)) (sp:Small b (peak a.tab u)):
    let head:=contactHead a.tab front d
    ∃y Y t rank,Run codec I (image a head back halt) (state codec file (jump X front.length))
      (.step (state codec Y (jump y head.length))) t ∧
      t≤initialPrice c d+readyFee a.tab c ∧
      WordRAM.FieldCPU.Start (image a head back halt) u (jump y head.length) (contactStart a.tab c n) ∧
      Live a.tab u S y ∧ Stowed a.tab y c (room a.tab u) (block a.tab u) ∧
      Supply Y.main c ∧ Chain Y.main (physical u.n) c [] (totalC c) ∧
      Boot Y.env c (room a.tab u) (block a.tab u) ∧ atReg Y.env .ti (totalC c) ∧
      GaugeRelocated.Ranks Y.main (totalT c+totalC c) rank ∧
      Reentry.Frame file Y ∧ Chart (after c) Y.main (physical u.n+1) ∧
      WordRAM.FieldCPU.DonorScan.Slab a.tab u (room a.tab u) (block a.tab u) X y ∧
      (∀i,get Y.main .gram 8 4 i=get file.main .gram 8 4 i) ∧
      ∀i j,j<(after c).book.cs.length→(after c).book.sets j i=true→
        (rank i=rank ((Flat.axes (after c)).length+j) ↔
          (activeQuery c j).target=(activeQuery c j).score (fromAxis c i)):=by
  intro head
  let mid:=afterNormalize a.tab front d
  have small:Small b 66:=sp.down (by unfold peak;omega)
  have pos:mid.length=front.length+22:=normalizeLen ..
  have size:Flat.Main.total (after c)=totalT c+totalC c:=by
    rw [Flat.Main.total,dimensions,show (after c).book.cs.length=totalC c from List.length_map _]
  have h:=stateIndex (x:=X) codec (sp.down (show header a.tab≤peak a.tab u by
    unfold peak block directory;omega)) (fit.down (pre.moves.2 _))
  have l₁:=stateIndex (x:=X) codec (small.down (show 16≤66 by decide)) (fit.down (pre.moves.2 _))
  obtain ⟨tail,placed⟩:=positioned a front back d halt
  obtain ⟨Y,J,G,rank,k,first,priceFee,rankAt,lo,hi,ext,idx,frame,aux,plane,neg,classes⟩:=
    normalizeTape (C:=codec) (I:=I) (σ:=lower b codec X) (header:=header a.tab)
      (d:=d) next legal w z front tail (h.trans phys) (l₁.trans g) space (fit.down (by omega))
  rw [←placed,←pos] at first
  change Run codec I (image a head back halt) (state codec file (jump X front.length))
    (.step (state codec Y (jump X mid.length))) k at first
  have continue₀:WordRAM.FieldCPU.Start (image a head back halt) u (jump X mid.length) n:=
    ⟨⟨show mid.length≤n by omega,pre.moves.2⟩,pre.prog,pre.rows,pre.pairs,pre.columns⟩
  obtain ⟨y,G',t,run,cost,pr,fr,kp,boot,sl,v,deck,stock,ch,rank',kept,fld,res,val⟩:=
    readyCtrlGuard (codec:=codec) (I:=I) (halt:=halt) a mid back (fetchData z m r lo hi frame small)
      plane neg g phys legal re next live bound continue₀ (by omega) fit sp rankAt
  have p₁:Reentry.Frame file Y:=Reentry.Frame.normalize (small.down (by decide)) lo hi frame aux
  have p₂:Reentry.Frame Y G':=⟨kp,fr.stays.other _ (by decide),fun i j=>
    fr.stays.read 13 (small.down (by decide)) (by decide) (by decide) (by decide) i j⟩
  have src:Chart (after c) G (physical u.n+1):=⟨ext,idx⟩
  have chart:Chart (after c) G'.main (physical u.n+1):=
    src.copy ((Reentry.Keeps.normalize small hi frame).trans
      (fun p _ h=>fr.stays.read p (small.down (by omega)) (by omega) (by omega) (by omega)))
  rw [size] at rank'
  change Run codec I (image a head back halt) (state codec Y (jump X mid.length))
    (.step (state codec G' (jump y head.length))) t at run
  refine ⟨_,_,_,_,first.append run,Nat.add_le_add priceFee cost,
    raiseStart pr (Nat.add_le_add_left cost _),v,deck,stock,ch,boot,sl,rank',p₁.trans p₂,chart,
    WordRAM.FieldCPU.DonorScan.Slab.writes (q:=room a.tab u) (by unfold room;omega)
      (Nat.le_refl _) (by unfold room block;omega) kept fld res val,?_,classes⟩
  intro i
  have s:=small.down (show 8≤66 by decide)
  rw [fr.cell,←lo.rest _ s (by decide),←hi.page _ s (by decide) (by decide) (by decide) (by decide)]
  unfold get;rw [frame.keep _ _ _ _ (.inr (by rw [idx_eq s];omega))]

end Alumni
end Tint
end WordRAM.Native.Low32.Chrono


/-! Fold the contact archive's descending physical visits. The interface
is local to the fixed image: at positive counter it returns to the
same instruction with the predecessor counter; at zero it takes the
exit. It is not a producer or an algorithm correctness theorem. -/
namespace WordRAM.FieldCPU.DonorScan
open Lean.Grind WordRAM Ordinary Native ParityCode
open PortChart.Exit.RoundState.Rotor (Cursor)
open WordRAM.Native.Low32.Flat (fromCut)
open WordRAM.Native.Low32.Chrono.Tint.Archive (Chain Delta count)
open FiveBound (width)
open FiveStore (Store)
open RollKernel (Recipe)

set_option linter.unusedSectionVars false
set_option maxRecDepth 8500
set_option maxHeartbeats 2200000

structure Protect {b : Nat} (h g : File b) : Prop where
  aux : g.aux=h.aux
  digit : g.main .digit=h.main .digit
  plane : ∀ p k : Nat,Small b p → p≠8 → p≠15 → ∀i,get g.main .gram p k i=get h.main .gram p k i
  pulse:∀i,get g.main .gram 8 4 i=get h.main .gram 8 4 i

theorem Protect.refl {b : Nat} (h : File b) : Protect h h :=
  ⟨rfl,rfl,fun _ _ _ _ _ _=>rfl,fun _=>rfl⟩

theorem Protect.then {b : Nat} {a h g : File b} (u : Protect a h) (v : Protect h g) :
    Protect a g :=
  ⟨v.aux.trans u.aux,v.digit.trans u.digit,fun p k hp h8 h15 i=>(v.plane p k hp h8 h15 i).trans (u.plane p k hp h8 h15 i),fun i=>(v.pulse i).trans (u.pulse i)⟩

theorem Protect.fromDelta {b j : Nat} {h g : File b}
    (same : g.aux=h.aux) (d : Delta h.main g.main j) (s:Small b 66) : Protect h g :=
  ⟨same,d.other .digit (by decide),fun p k hp h8 h15 i=>by
    have f : idx b (idx b k).val=idx b k := Fin.ext (idx_eq (idx b k).isLt)
    have q := d.gr p hp (idx b k).val (idx b k).isLt (.inl h15) (.inl h8) i
    unfold get at q
    rw [f] at q
    exact q,d.gr 8 (s.down (by decide)) 4 (s.down (by decide)) (.inl (by decide)) (.inr (by decide))⟩

theorem Protect.allHigh {b : Nat} {h g : File b} (hold : Protect h g)
    (small : Small b 13) (k i : Nat) :
    get g.main .gram 13 k i=get h.main .gram 13 k i :=
  hold.plane 13 k small (by decide) (by decide) i

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {c : Cursor sc u}
  {b f N n : Nat} {C : Codec F f} {I : InputROM b f} {prog : List Code}

/-- Local proof obligations for the stationary sweep. Permanent address
frames and the live numeric model may be included in ON; Chain advances
only one checked archive record at a time. -/
structure Probes (C : Codec F f) (I : InputROM b f) (prog : List Code)
    (c : Cursor sc u) (N n : Nat)
    (ON : List Nat→Nat→FiveStore.Store F→Machine b f→Prop)
    (OUT : List Nat→FiveStore.Store F→Machine b f→Prop)
    (charge : Nat→Nat→Nat) (exitCharge : Nat) where
  advance : ∀ {xs k S M}, Chain M.file.main N c xs (k+1) → ON xs (k+1) S M →
    ∃ (Y : Machine b f) (T : FiveStore.Store F) (l j p : Nat),
      Run C I prog M (.step Y) p ∧
      Chain Y.file.main N c (xs++[fromCut c k]) k ∧ ON (xs++[fromCut c k]) k T Y ∧
      Protect M.file Y.file ∧ j*width n+FiveStore.width T≤FiveStore.width S+1 ∧
      l≤PortBill.physical n ∧ p≤charge l j
  finish : ∀ {xs S M}, Chain M.file.main N c xs 0 → ON xs 0 S M →
    ∃ Y p,Run C I prog M (.step Y) p ∧ Chain Y.file.main N c xs 0 ∧ OUT xs S Y ∧
      Protect M.file Y.file ∧ p≤exitCharge

variable {ON : List Nat→Nat→FiveStore.Store F→Machine b f→Prop}
  {OUT : List Nat→FiveStore.Store F→Machine b f→Prop} {charge : Nat→Nat→Nat} {exitCharge : Nat}
  {xs : List Nat} {S : FiveStore.Store F} {M : Machine b f} {k : Nat}

theorem Probes.fold (v : Probes C I prog c N n ON OUT charge exitCharge)
    (check : Chain M.file.main N c xs k) (on : ON xs k S M) :
    ∃ (ys : List Nat) (T : FiveStore.Store F) (Y : Machine b f) (invoice : List (Nat×Nat)) (p : Nat),
      Run C I prog M (.step Y) p ∧ Chain Y.file.main N c ys 0 ∧ OUT ys T Y ∧
      Protect M.file Y.file ∧ (invoice.length=k) ∧
      (∀e∈invoice,e.1≤PortBill.physical n) ∧
      PayWidth (width n) (FiveStore.width S) (invoice.map Prod.snd) (FiveStore.width T) ∧
      p≤exitCharge+(invoice.map (fun e=>charge e.1 e.2)).sum := by
  induction k generalizing xs S M with
  | zero =>
    obtain ⟨Y,p,run,data,out,keep,fee⟩:=v.finish check on
    exact ⟨xs,S,Y,[],p,run,data,out,keep,rfl,by simp,.done _,by simpa using fee⟩
  | succ k ih =>
    obtain ⟨Y,T,l,j,p,run,data,next,keep,w,bits,cost⟩:=v.advance check on
    obtain ⟨zs,B,Z,list,q,tail,endAt,out,frame,len,valid,credit,fee⟩:=ih data next
    refine ⟨zs,B,Z,(l,j)::list,p+q,run.append tail,endAt,out,keep.then frame,by simp [len],
      ?_,.step w credit,?_⟩
    · intro e me
      rcases List.mem_cons.mp me with rfl|keep
      · exact bits
      exact valid _ keep
    simp only [List.map_cons,List.sum_cons]
    omega

end WordRAM.FieldCPU.DonorScan


/-! Charge the stationary contact traversal after individual physical
visits have been linked. The old-key visit can be billed by the same
nonnegative envelope. The end result has the exact complete archive. -/
namespace WordRAM.FieldCPU.DonorScan
open Lean.Grind WordRAM Ordinary Native ParityCode
open PortChart.Exit.RoundState.Rotor (Cursor)
open WordRAM.Native.Low32.Chrono.Tint.Archive (Chain)
open PortChart.Exit.Reopen.Gauge.Device (tariff)
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)

set_option linter.unusedSectionVars false
set_option maxRecDepth 8400
set_option maxHeartbeats 2100000

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {c : Cursor sc u} {b f N n l c₀ deg loader exitFee r : Nat}
  {C : Codec F f} {I : InputROM b f} {prog : List Code}
  {ON : List Nat→Nat→FiveStore.Store F→Machine b f→Prop}
  {OUT : List Nat→FiveStore.Store F→Machine b f→Prop}
  {xs : List Nat} {S : FiveStore.Store F} {M : Machine b f} {k : Nat}

theorem Probes.billed {a : Recipe .rect (2*l) (4*l+1)}
    (v : Probes C I prog c N n ON OUT (sweepCharge a n c₀ deg loader) exitFee)
    (check : Chain M.file.main N c xs k) (on : ON xs k S M)
    (positive : 0<n) (startWidth : FiveStore.width S≤width n) (cuts : k≤physical n)
    (rect : StencilRepeat.fee a (physical n)≤r*(n*n)) :
    ∃ (ys : List Nat) (T : FiveStore.Store F) (Y : Machine b f) (p : Nat),
      Run C I prog M (.step Y) p ∧ Chain Y.file.main N c ys 0 ∧ OUT ys T Y ∧
      Protect M.file Y.file ∧
      p≤exitFee+k*loader+
        PortAdaptive.factor c₀ deg n*((532480+129*r)*(n*n*width n))+
        (19+617*physical n)*physical n := by
  obtain ⟨ys,T,Y,ls,p,run,archive,out,keep,len,valid,credit,fee⟩:=v.fold check on
  have card : ls.length≤physical n := len ▸ cuts
  have sn : (ls.map Prod.snd).length≤physical n := by simpa using card
  have rn := rankPhase (c:=c₀) a positive deg (ls.map Prod.snd) credit startWidth sn rect
  have no : (ls.map Prod.fst).length≤physical n := by simpa using card
  have each : ∀ j∈ls.map Prod.fst,j≤physical n := by
    intro j hj
    obtain ⟨x,mem,rfl⟩:=List.mem_map.mp hj
    exact valid x mem
  have e := ordinaryExtras no each
  rw [separate,len] at fee
  exact ⟨ys,T,Y,p,run,archive,out,keep,by omega⟩

end WordRAM.FieldCPU.DonorScan


/-! The old-cut route of the fixed contact sweep is a concrete branch:
it decrements the actual loop register, records a zero donor, and jumps
back to the same loop head without touching the field matrix. -/
namespace WordRAM.FieldCPU.DonorScan
open Lean.Grind WordRAM Ordinary Native ParityCode ParityRectRun
open PortChart.Exit.RoundState.Rotor (Cursor)
open PortClip (Live)
open RollKernel (Recipe)
open PortBill (physical)
open WordRelative.Source (contactAt Reach)
open WordRAM.Native.Low32.Chrono.Tint
open WordRAM.Native.Low32.Chrono.Tint.Archive (Chain)
open WordRAM.Native.Low32.Flat (fromCut)
open WordBootAuxCPU (atPC)
open WordBootGate (save)

set_option maxRecDepth 8900
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {c : Cursor sc u} {b f j n l M p m halt : Nat}
  {x : Ctrl F P} {S : FiveStore.Store F} {r : Nat→Nat} {xs : List Nat}

theorem retainedSigned (a : Recipe .rect (2*l) (4*l+1)) (C : Codec F f) (H : File b)
    (weights : Ix b→Word b) (front back : List Code)
    (pre : Start (Alumni.image a front back halt) u (jump x front.length) n)
    (high : front.length+79≤n) (fit : Small b n)
    (boot : Alumni.Boot H.env c p M) (stock : Alumni.Supply H.main c)
    (atCut : atReg H.env .ti (j+1:Nat)) (current : Chain H.main (physical u.n) c xs (j+1))
    (legal : u.Legal) (re : Reach a.tab sc u (contactAt c).x)
    (notNew : fromCut c j∉(contactAt c).x.harvest.board.new)
    (rank : WordRAM.GaugeRelocated.Ranks H.main m r) :
    ∃Y q,Run C ⟨image b C u,weights⟩ (Alumni.image a front back halt)
      (state C H (jump x front.length)) (.step (state C Y (jump x front.length))) q ∧
      q≤104+600*physical u.n ∧
      Alumni.Boot Y.env c p M ∧ Alumni.Supply Y.main c ∧ atReg Y.env .ti j ∧
      Chain Y.main (physical u.n) c (xs++[fromCut c j]) j ∧
      WordRAM.GaugeRelocated.Ranks Y.main m r ∧ Protect H Y := by
  let pr:=Alumni.image a front back halt
  let Z:=Alumni.stepFile H c j
  let I : InputROM b f := ⟨image b C u,weights⟩
  let d:=(Alumni.prelude front halt).length
  have shape : d=front.length+75 := Alumni.shortLength ..
  have cap : Small b (d+1) := fit.down (by omega)
  have cap2 : Small b (d+2) := fit.down (by omega)
  obtain ⟨load,known,ti,_⟩:=Alumni.retainedCtrl (codec:=C) (I:=I) (halt:=halt) a front back
    boot stock atCut current legal re notNew pre high fit
  obtain ⟨lit,exec,_⟩ := retainedAt a (Alumni.prelude front halt) front.length back
  obtain ⟨G,k,arch,fee,delta,next⟩ :=
    visitRetained (C:=C) (I:=I) (σ:=lower b C x) (H:=Z) cap lit exec current known.toConst known.terms ti notNew
  let Y : File b := {save Z .tj 0 with main:=G}
  have jmp := Alumni.oldReturn (codec:=C) (I:=I) (σ:=lower b C x) (file:=Y)
    a front back (halt:=halt) cap2
  have lo : Run C I pr (atPC (lower b C x) H front.length) (.step (atPC (lower b C x) Z d)) 97 := load
  have total : Run C I pr (atPC (lower b C x) H front.length)
      (.step (atPC (lower b C x) Y front.length)) (97+(k+1)) :=
    lo.append (arch.append (.one jmp))
  have e (r : Reg) (ne : r≠.tj) : Y.env r=Z.env r := by
    simp [Y,save,bind,ne]
  have ready := known.next (fun i _ _ _ _ p=>e i p)
  have held := Protect.fromDelta (show Y.aux=H.aux from rfl) delta boot.space
  have valid : WordRAM.GaugeRelocated.Ranks Y.main m r :=
    ⟨rank.small,fun i mi=>(held.plane 22 i (boot.space.down (by decide)) (by decide) (by decide) 0).trans (rank.read i mi)⟩
  refine ⟨Y,97+(k+1),total,by omega,ready,stock.relay boot delta,?_,next,valid,held⟩
  unfold atReg at *
  rw [e .ti (by decide)];exact ti

end WordRAM.FieldCPU.DonorScan


/-! Concrete local operations of the descending contact sweep. Each
iteration uses the same Alumni.image and returns to its same head. -/
namespace WordRAM.FieldCPU.DonorScan
open Lean.Grind WordRAM Ordinary Native ParityCode ParityRectRun
open PortChart.Exit.RoundState.Rotor (Cursor)
open PortChart.Exit.Reopen.Gauge.Device (query slotsBound)
open PortChart.Exit.Reopen.Gauge (tour)
open PortChart.Exit.Reopen.Gauge.Heritage (selector)
open PortClip (Live Returned)
open RollKernel (Recipe)
open FiveBound (width)
open PortBill (physical)
open StencilClipSpec (agrees)
open WordRelative.Source (contactAt after Reach cycle)
open WordRAM.Native.Low32.Chrono.Tint
open WordRAM.Native.Low32.Chrono.Tint.Archive (Chain more count size reached Delta)
open WordRAM.Native.Low32.Flat (baseBook fromCut fromAxis axes)
open WordRAM.Native.Low32 (Const)
open WordBootAuxCPU (atPC)

set_option maxRecDepth 9200
set_option maxHeartbeats 360000
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {c : Cursor sc u} {b f j n l M p m halt : Nat}
  {x : Ctrl F P} {S : FiveStore.Store F} {r : Nat→Nat} {xs : List Nat}

open StencilPort (header)
open StencilStartup (directory)

theorem hitSigned (a : Recipe .rect (2*l) (4*l+1)) (C : Codec F f) (H : File b)
    (weights : Ix b→Word b) (head back : List Code)
    (pre : Start (Alumni.image a head back halt) u (jump x head.length) n)
    (bounds : DriveBounds a head halt n)
    (boot : Alumni.Boot H.env c p M) (source : Alumni.Supply H.main c)
    (atCut : atReg H.env .ti (j+1:Nat)) (current : Chain H.main (physical u.n) c xs (j+1))
    (legal : u.Legal) (re : Reach a.tab sc u (contactAt c).x)
    (fresh : fromCut c j∈(contactAt c).x.harvest.board.new)
    (live : Live a.tab u S x) (stored : Alumni.Stowed a.tab x c p M)
    (model : agrees (more c xs).tray.M (FiveStore.eval S) (more c xs).tray.rows (more c xs).tray.cols)
    (rank : WordRAM.GaugeRelocated.Ranks H.main m r) (rankSize : m=size c+count c)
    (price : ∀ i k,k<(after c).book.cs.length→(after c).book.sets k i=true→
      (r i=r ((axes (after c)).length+k) ↔ (activeQuery c k).target=(activeQuery c k).score (fromAxis c i)))
    (nfit : Small b n) (room : Small b (n+Alumni.loaderFee c M j+newRoom a u)) :
    ∃y Y S' jj steps,Run C ⟨image b C u,weights⟩ (Alumni.image a head back halt)
      (state C H (jump x head.length)) (.step (state C Y (jump y head.length))) steps ∧
      steps≤Alumni.loaderFee c M j+
        (11+(liveOpposite c xs j).length*itemFee a.tab u.n+PortGauge.amount a u.n jj+3+
          (5+600*physical u.n))+1 ∧
      Start (Alumni.image a head back halt) u (jump y head.length) (n+Alumni.loaderFee c M j+newRoom a u) ∧
      Alumni.Boot Y.env c p M ∧ Alumni.Supply Y.main c ∧ atReg Y.env .ti j ∧
      Chain Y.main (physical u.n) c (xs++[fromCut c j]) j ∧
      Alumni.Stowed a.tab y c p M ∧ Live a.tab u S' y ∧
      agrees (more c (xs++[fromCut c j])).tray.M (FiveStore.eval S')
        (more c (xs++[fromCut c j])).tray.rows (more c (xs++[fromCut c j])).tray.cols ∧
      WordRAM.GaugeRelocated.Ranks Y.main m r ∧ Protect H Y ∧ Slab a.tab u p M x y ∧
      jj*width u.n+FiveStore.width S'≤FiveStore.width S+1 := by
  let front:=Alumni.prelude head halt
  let pr:=Alumni.image a head back halt
  let entry:=(archiveFront front head.length).length
  let ret:=Alumni.returnPC a head halt
  let I : InputROM b f := ⟨image b C u,weights⟩
  have rect := (cycle c).1.restart
  obtain ⟨y,Y,t,step,loaderFee,ready,main,aux,b0,cut,s0,cells,raw,labels,key,tip,names,dense,axEq,initKeep,field0,result0,value0⟩ :=
    Alumni.loadCtrl (codec:=C) (I:=I) (halt:=halt) a head back boot source atCut current legal re fresh live stored pre bounds.longer nfit
  let h := (contactAt c).x.harvest
  have v : PortChart.Exit.Vault sc u (more c xs).tray (baseBook c) :=
    by
      unfold more
      rw [PortChart.Exit.Reopen.Gauge.Heritage.trayRead]
      exact (tour rect.contact.vault (selector h) xs).vault
  have len : (liveOpposite c xs j).length≤physical u.n := slotsBound v names
  have c' : Chain Y.main (physical u.n) c xs (j+1) := main.symm ▸ current
  have rn : WordRAM.GaugeRelocated.Ranks Y.main m r := main.symm ▸ rank
  have ct : j<count c := current.limit
  have eq := Alumni.dimensions c
  have kx : j<(after c).book.cs.length := by
    rw [show (after c).book.cs.length=count c from List.length_map _]
    exact ct
  have masked (i : Nat) (i0 : i∈liveOpposite c xs j) (on : (activeQuery c j).mask i=true) :
      r (Alumni.compact c i)=r (size c+j) ↔ (activeQuery c j).target=(activeQuery c j).score i := by
    have mk : (after c).book.sets j (Alumni.compact c i)=true := by
      change (baseBook c).sets (fromCut c j) (fromAxis c (Alumni.compact c i))=true
      rw [axEq i i0]
      exact on
    simpa only [eq,axEq i i0] using price (Alumni.compact c i) j kx mk
  have wroom (j' : Nat) (v:j'≤1) :
      Small b (n+t+(liveOpposite c xs j).length*itemFee a.tab u.n+PortGauge.amount a u.n j'+2) := by
    have pay := Nat.mul_le_mul_right (itemFee a.tab u.n) len
    apply room.down
    unfold newRoom
    have which : j'=0 ∨ j'=1 := by omega
    rcases which with rfl|rfl <;> omega
  have grow (q : Nat) (bound:q≤n) : q≤n+t := Nat.le_trans bound (Nat.le_add_right ..)
  have npre : Start (archiveImage a front head.length back) u (jump y entry) (n+t) := ready
  obtain ⟨z,Z,S',jj,q,visitRun,visitFee,matrix,cost,retained,delta,chain0,aux',env,zStart⟩ :=
    visitNewReady (N:=physical u.n) (key:=size c+j) a C Y weights front back c' fresh s0 names model raw labels npre
      (grow _ bounds.card) (grow _ bounds.body) ⟨grow _ bounds.enter,grow _ bounds.absent,grow _ (by
        exact Nat.le_trans (Nat.le_succ _) bounds.record)⟩
      key tip (by omega) (fun i mem=>Nat.lt_of_lt_of_le (dense i mem) (by omega)) rn b0.class_
      b0.toConst b0.terms cut masked axEq (b0.space.down (by decide)) wroom
  have jm : jj≤1 := by
    have hs:=live.small
    have pos : 0<width u.n := FiveBound.width_pos (by have h:=legal.1;have e:=legal.2.1;omega)
    by_contra! bad
    have q:=Nat.mul_le_mul_right (width u.n) (show 2≤jj by omega)
    omega
  have estimate : n+t+(liveOpposite c xs j).length*itemFee a.tab u.n+PortGauge.amount a u.n jj+3≤
      n+Alumni.loaderFee c M j+newRoom a u := by
    have pay := Nat.mul_le_mul_right (itemFee a.tab u.n) len
    unfold newRoom
    have which : jj=0 ∨ jj=1 := by omega
    rcases which with rfl|rfl <;> omega
  have retFit : Small b ret := (room.down (show ret≤n+Alumni.loaderFee c M j+newRoom a u from by
    have e:=bounds.record;change ret≤n at e;omega))
  have again := Alumni.newReturn (codec:=C) (I:=I) (σ:=lower b C z) (file:=Z) a head back retFit
  have sameRun : Run C I pr (state C Y (jump y entry)) (.step (state C Z (jump z ret))) q := visitRun
  have backRun : Run C I pr (state C Z (jump z ret)) (.step (state C Z (jump z head.length))) 1 := by
    rw [stateJump,stateJump];exact .one again
  have b1 := b0.next (fun t i h o k j=>env t o i j)
  have sameStart : Start pr u (jump z ret)
      (n+t+(liveOpposite c xs j).length*itemFee a.tab u.n+PortGauge.amount a u.n jj+3) := zStart
  have newStart : Start pr u (jump z head.length) (n+Alumni.loaderFee c M j+newRoom a u) :=
    ⟨⟨by change head.length≤_;have t:=bounds.longer;omega,fun i=>Nat.le_trans (sameStart.moves.2 i) estimate⟩,
      Nat.le_trans sameStart.prog estimate,Nat.le_trans sameStart.rows estimate,
      Nat.le_trans sameStart.pairs estimate,Nat.le_trans sameStart.columns estimate⟩
  have d0 : Delta H.main Z.main j := main ▸ delta
  have data' := source.relay boot d0
  have counter : atReg Z.env .ti j := by
    unfold atReg at *
    rw [env .ti (by decide) (by decide) (by decide)]
    exact cut
  have geometry : Protect H Z := Protect.fromDelta (aux'.trans aux) d0 b0.space
  have rank' : WordRAM.GaugeRelocated.Ranks Z.main m r := ⟨rank.small,fun i hi=>
    (geometry.plane 22 i (b0.space.down (by decide)) (by decide) (by decide) 0).trans (rank.read i hi)⟩
  refine ⟨z,Z,S',jj,(t+q)+1,(step.append sameRun).append backRun,by omega,newStart,b1,data',counter,chain0,
    cells.returned retained,retained.buffer,?_,rank',geometry,?_,cost⟩
  · rw [moreNext]
    exact matrix
  have mp:p≤M:=Nat.le_trans (Nat.le_add_right ..) stored.high
  exact (Slab.writes (Nat.le_trans stored.low mp) mp (Nat.le_refl M) initKeep field0 result0 value0).trans
    (Slab.returned s0 retained)

end WordRAM.FieldCPU.DonorScan


namespace WordRAM.FieldCPU.DonorScan
open Lean.Grind WordRAM Ordinary Native ParityCode ParityRectRun
open PortChart.Exit.RoundState.Rotor (Cursor)
open PortChart.Exit.Reopen.Gauge.Device (required tariff)
open PortClip (Live)
open RollKernel (Recipe)
open FiveBound (width)
open PortBill (physical)
open StencilClipSpec (agrees)
open WordRelative.Source (contactAt after Reach)
open WordRAM.Native.Low32.Chrono.Tint
open WordRAM.Native.Low32.Chrono.Tint.Archive (Chain more count size)
open WordRAM.Native.Low32.Flat (fromCut fromAxis axes)
open WordBootAuxCPU (atPC)

set_option maxRecDepth 10000
set_option maxHeartbeats 500000
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {c : Cursor sc u} {b f l M p m halt : Nat}

theorem visitsSigned (a : Recipe .rect (2*l) (4*l+1)) (C : Codec F f) (weights : Ix b→Word b)
    (head back : List Code) (n coefficient exponent : Nat)
    (bounds : DriveBounds a head halt n) (large : Small b (visited a c M n 0))
    (good : u.Legal) (reachable : Reach a.tab sc u (contactAt c).x) (coef : required a≤coefficient)
    (rankSize : m=size c+count c)
    (price : ∀ i k,k<(after c).book.cs.length→(after c).book.sets k i=true→
      (r i=r ((axes (after c)).length+k) ↔ (activeQuery c k).target=(activeQuery c k).score (fromAxis c i))) :
    Probes C ⟨image b C u,weights⟩ (Alumni.image a head back halt) c (physical u.n) u.n
      (LoopFrame root a C c weights head back halt p M n m r)
      (FinishedFrame root head back n a C c halt p M)
      (sweepCharge a u.n coefficient exponent (Alumni.loaderFee c M (count c)+1)) 6 := by
  have dim : 0<u.n := Nat.lt_of_lt_of_le good.1 good.2.1
  have startLe (j : Nat) : n≤visited a c M n j := Nat.le_add_right ..
  have word (j : Nat) : Small b (visited a c M n j) := large.down (by
    unfold visited
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left (Nat.zero_le j) _)) n)
  constructor
  · intro xs k S Y chain data
    obtain ⟨x,eq,live,deck,model,start,fr⟩:=data.state
    let H:=Y.file
    have hi:=bounds.raise (startLe (k+1))
    have fit:=word (k+1)
    have order := visitStepBound a c M n k chain.limit
    by_cases fresh:fromCut c k∈(contactAt c).x.harvest.board.new
    · obtain ⟨y,Z,T,j,steps,run,bill,ready,b0,stock,ti,arch,stow,l0,mat,rank,keep,slab,credit⟩ :=
        hitSigned (halt:=halt) a C H weights head back start hi data.boot data.stock data.cursor chain
          good reachable fresh live deck model data.rank rankSize price fit (word k |>.down order)
      have slots : (liveOpposite c xs k).length≤physical u.n := by
        let q:=WordRAM.Native.Low32.Chrono.Tint.Archive.reached chain.orderNow
        obtain ⟨done,_,atTray⟩:=q
        have w:=((WordRelative.Source.cycle c).1.restart.contact.vault)
        have va:= (PortChart.Exit.Reopen.Gauge.tour w
          (PortChart.Exit.Reopen.Gauge.Heritage.selector (contactAt c).x.harvest) done).vault
        have v : PortChart.Exit.Vault sc u (more c xs).tray (WordRAM.Native.Low32.Flat.baseBook c) := atTray ▸ va
        exact PortChart.Exit.Reopen.Gauge.Device.slotsBound v (fun i hi=>(
          Alumni.aliasing (WordRAM.Native.Low32.Chrono.Tint.Archive.reached chain.orderNow) good reachable hi).1)
      have pay := touchBill (j:=j) a dim coef exponent (liveOpposite c xs k).length slots
      have rounded : Alumni.loaderFee c M k≤Alumni.loaderFee c M (count c) := by
        unfold Alumni.loaderFee Alumni.charge
        have q:=chain.limit
        omega
      refine ⟨state C Z (jump y head.length),T,(liveOpposite c xs k).length,j,steps,?_,arch,
        ⟨⟨y,rfl,l0,stow,mat,raiseStart ready order,fr.trans slab⟩,stock,b0,ti,rank⟩,keep,credit,slots,?_⟩
      · rw [eq]; exact run
      unfold sweepCharge
      omega
    obtain ⟨Z,q,run,bill,b0,stock,ti,new,rank,keep⟩ :=
      retainedSigned (halt:=halt) a C H weights head back start hi.longer fit data.boot data.stock
        data.cursor chain good reachable fresh data.rank
    have matrix : agrees (more c (xs++[fromCut c k])).tray.M (FiveStore.eval S)
        (more c (xs++[fromCut c k])).tray.rows (more c (xs++[fromCut c k])).tray.cols := by
      rw [moreOld (oldFinder fresh)]
      exact model
    have order' : visited a c M n (k+1)≤visited a c M n k := Nat.le_trans (by omega) order
    refine ⟨state C Z (jump x head.length),S,physical u.n,0,q,?_,new,
      ⟨⟨x,rfl,live,deck,matrix,raiseStart start order',fr⟩,stock,b0,ti,rank⟩,keep,by simp,rfl.le,?_⟩
    · rw [eq];exact run
    unfold sweepCharge extraTouch Alumni.loaderFee
    omega
  · intro xs S Y chain data
    obtain ⟨x,eq,live,deck,model,start,fr⟩:=data.state
    have fit : Small b (head.length+75) := large.down (by have v:=bounds.longer;have e:=startLe 0;omega)
    have leave := Alumni.leave (codec:=C) (I:=⟨image b C u,weights⟩) (halt:=halt) (σ:=lower b C x)
      a head back fit data.cursor
    have post:=raiseStart start (Nat.le_max_right halt _)
    refine ⟨state C Y.file (jump x halt),6,?_,chain,⟨x,rfl,live,deck,model,data.cursor,fr,
      ⟨⟨Nat.le_max_left ..,post.moves.2⟩,post.prog,post.rows,post.pairs,post.columns⟩⟩,Protect.refl _,Nat.le_refl _⟩
    rw [eq]
    exact leave

end WordRAM.FieldCPU.DonorScan


namespace WordRAM.FieldCPU.DonorScan
open Lean.Grind WordRAM Ordinary Native ParityCode ParityRectRun
open PortChart.Exit.RoundState.Rotor (Cursor)
open PortChart.Exit.Reopen.Gauge.Device (required)
open PortChart.Exit.Reopen.Gauge.Heritage (post)
open PortClip (Live)
open RollKernel (Recipe)
open FiveBound (width)
open PortBill (physical)
open StencilClipSpec (agrees)
open WordRelative.Source (contactAt after Reach)
open WordRAM.Native.Low32.Chrono.Tint
open WordRAM.Native.Low32.Chrono.Tint.Archive (Chain more count size)
open WordRAM.Native.Low32.Flat (fromCut fromAxis axes)

set_option maxRecDepth 9500
set_option maxHeartbeats 290000
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {c : Cursor sc u} {b f l M p m halt : Nat}
  {C : Codec F f} {r : Nat→Nat} {S : FiveStore.Store F} {H : File b} {x : Ctrl F P}

theorem sweepSigned {root:Ctrl F P} (a : Recipe .rect (2*l) (4*l+1)) (C : Codec F f)
    (weights : Ix b→Word b) (head back : List Code) (n coefficient exponent R : Nat)
    (bounds : DriveBounds a head halt n) (large : Small b (visited a c M n 0))
    (good : u.Legal) (reachable : Reach a.tab sc u (contactAt c).x) (coef : required a≤coefficient)
    (rankSize : m=size c+count c)
    (price : ∀ i k,k<(after c).book.cs.length→(after c).book.sets k i=true→
      (r i=r ((axes (after c)).length+k) ↔ (activeQuery c k).target=(activeQuery c k).score (fromAxis c i)))
    (chain : Chain H.main (physical u.n) c [] (count c))
    (init : LoopFrame root a C c weights head back halt p M n m r [] (count c) S (state C H (jump x head.length)))
    (positive : 0<u.n) (width0 : FiveStore.width S≤width u.n)
    (cuts : count c≤physical u.n)
    (rect : StencilRepeat.fee a (physical u.n)≤R*(u.n*u.n)) :
    ∃ y Y S' t,Run C ⟨image b C u,weights⟩ (Alumni.image a head back halt)
        (state C H (jump x head.length)) (.step (state C Y (jump y halt))) t ∧
      t≤6+count c*(Alumni.loaderFee c M (count c)+1)+
        PortAdaptive.factor coefficient exponent u.n*((532480+129*R)*(u.n*u.n*width u.n))+
        (19+617*physical u.n)*physical u.n ∧
      Live a.tab u S' y ∧ Alumni.Stowed a.tab y c p M ∧
      agrees (post (contactAt c).x.harvest (contactAt c).x.routes).M (FiveStore.eval S')
        (post (contactAt c).x.harvest (contactAt c).x.routes).rows
        (post (contactAt c).x.harvest (contactAt c).x.routes).cols ∧
      WordRAM.Native.Low32.Chrono.Record.Data Y.main (physical u.n) (after c) ∧ atReg Y.env .ti 0 ∧ Protect H Y ∧ Slab a.tab u p M root y ∧
      Start (Alumni.image a head back halt) u (jump y halt) (max halt (visited a c M n 0)) := by
  have v := visitsSigned (root:=root) (halt:=halt) (p:=p) (m:=m) a C weights head back n coefficient exponent
    bounds large good reachable coef rankSize price
  obtain ⟨ys,T,Z,t,run,arch,done,keep,fee⟩:=v.billed chain init positive width0 cuts rect
  obtain ⟨y,eq,live,deck,model,cursor,fr,post⟩:=done
  rw [moreComplete arch] at model
  have eq' : Z=state C Z.file (jump y halt) := eq
  rw [eq'] at run
  exact ⟨y,Z.file,T,t,run,fee,live,deck,model,arch.finish,cursor,keep,fr,post⟩

end WordRAM.FieldCPU.DonorScan


namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 480000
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

open Reopen.Gauge.Device (required)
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

open WordRAM.FieldCPU.DonorScan.Deck (Filled)

open WordRAM.FieldCPU.DonorScan (afterNormalize normalizeLen normalizeTape sweepSigned visited
  withNormalize normalizeSuffix driveBounds_ofLength LoopFrame Slab raiseStart)
open Flat.Main (degree billOf total offset)
open StencilClipSpec (agrees)
open FiveBound (width)
open Reentry (Chart)
variable {W R:Nat} {L:Nat→Nat→Int} {weights:Ix b→Word b}

theorem contactSigned (a:Recipe .rect (2*l) (4*l+1)) (codec:Codec F f₀) (weights:Ix b→Word b)
    (front back:List Code) (n coefficient exponent R:Nat)
    (legal:u.Legal) (re:Reach a.tab sc u (contactAt c).x) (next:Reach a.tab sc u (after c))
    (w:W≤(u.n+2)^d) (z:Charged c H file L R₀ w₀ (WordRenewRoom.cap u W))
    (m:Hints H.main (src c)) (r:Record.Data H.main (physical u.n) (contactAt c).x)
    (g:X.index 16=grand u) (phys:X.index (header a.tab)=physical u.n)
    (live:Live a.tab u S X) (bound:block a.tab u+physical u.n≤X.index (header a.tab+1))
    (pre:WordRAM.FieldCPU.Start (image a (contactHead a.tab front d) back halt) u (jump X front.length) n)
    (model:agrees (rack (src c).board).M (FiveStore.eval S)
      (rack (src c).board).rows (rack (src c).board).cols)
    (length:(image a (contactHead a.tab front d) back halt).length≤n)
    (space:Small b (2*Flat.Main.offset d u.n)) (sp:Small b (peak a.tab u))
    (large:Small b (visited a c (block a.tab u) (contactStart a.tab c n) 0))
    (cost:required a≤coefficient) (width0:FiveStore.width S≤width u.n)
    (rect:StencilRepeat.fee a (physical u.n)≤R*(u.n*u.n)):
    let head:=contactHead a.tab front d
    ∃y Y S' t,Run codec ⟨Ordinary.image b codec u,weights⟩ (image a head back halt)
      (state codec file (jump X front.length)) (.step (state codec Y (jump y halt))) t ∧
      t≤contactFee a.tab c d coefficient exponent R ∧
      Live a.tab u S' y ∧ Stowed a.tab y c (room a.tab u) (block a.tab u) ∧
      agrees (post (src c) (contactAt c).x.routes).M (FiveStore.eval S')
        (post (src c) (contactAt c).x.routes).rows (post (src c) (contactAt c).x.routes).cols ∧
      Record.Data Y.main (physical u.n) (after c) ∧ atReg Y.env .ti 0 ∧
      Reentry.Frame file Y ∧ Chart (after c) Y.main (physical u.n+1) ∧
      Slab a.tab u (room a.tab u) (block a.tab u) X y ∧
      (∀i,get Y.main .gram 8 4 i=get file.main .gram 8 4 i) ∧
      WordRAM.FieldCPU.Start (image a head back halt) u (jump y halt)
        (max halt (visited a c (block a.tab u) (contactStart a.tab c n) 0)):=by
  intro head
  let N:=contactStart a.tab c n
  have high:front.length+106≤n:=by
    have h:=(driveBounds_ofLength a head back halt length).longer
    rw [show head.length=front.length+106 from
      (launchLength ..).trans (by rw [normalizeLen])] at h
    omega
  have fit:Small b n:=large.down (by unfold visited contactStart;omega)
  obtain ⟨y,Y,t,rank,run,fee,pr,v,deck,stock,ch,boot,sl,ranks,keep,chart,slab,pulse,prices⟩:=
    seededGuard (codec:=codec) (I:=⟨Ordinary.image b codec u,weights⟩)
      (halt:=halt) a front back legal re next w z m r g phys live bound pre high fit space sp
  have h:n≤N:=Nat.le_add_right _ _
  have limits:=driveBounds_ofLength a head back halt (Nat.le_trans length h)
  have loop:LoopFrame X a codec c weights head back halt (room a.tab u) (block a.tab u) N
      (totalT c+totalC c) rank [] (totalC c) S (state codec Y (jump y head.length)):=by
    refine ⟨⟨y,rfl,v,deck,model,?_,slab⟩,stock,boot,sl,ranks⟩
    rw [visited,Nat.sub_self,Nat.zero_mul,Nat.add_zero];exact pr
  have pos:0<u.n:=by
    obtain ⟨h₁,h₂,_⟩:=WordAudit.sizes legal
    unfold physical at h₂;omega
  have cuts:totalC c≤physical u.n:=Nat.le_trans (show totalC c≤totalT c by
    change totalC c≤span u+2*totalC c;omega) (fits legal next)
  obtain ⟨z,Z,G',k,done,pay,live',stowed,ag,data,atEnd,same,fr',post⟩:=
    sweepSigned a codec weights head back N coefficient exponent R limits large
      legal re cost rfl prices ch loop pos width0 cuts rect
  have fr:Reentry.Frame Y Z:=⟨same.aux,same.digit,same.allHigh (boot.space.down (by decide))⟩
  have ck:Reentry.Keeps Y.main Z.main:=fun p _ h i j=>
    same.plane p i (boot.space.down (by omega)) (by omega) (by omega) j
  exact ⟨_,_,_,_,run.append done,Nat.add_le_add fee pay,live',stowed,ag,data,atEnd,keep.trans fr,chart.copy ck,fr',fun i=>(same.pulse i).trans (pulse i),post⟩
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono


#print axioms WordRAM.Native.Low32.Chrono.Tint.Alumni.contactSigned

namespace WordRAM.FieldCPU.ContactPeel
open Lean.Grind WordRAM Ordinary Native ParityCode ParityRectRun RollKernel
open PortChart.Exit.RoundState.Rotor (Cursor)
open PortChart.Exit.Reopen.Gauge.Device (required)
open PortChart.Exit.Reopen.Gauge.Heritage (post)
open PortChart.Exit (rack)
open PortChart (setI set_eq set_ne initialLabels)
open PortController (grand)
open ParityPriceDigits (count)
open PortBill (physical)
open StencilPort (header)
open FiveBound (width)
open PortClip (Live)
open StencilClipSpec (agrees)
open WordRelative.Source (contactAt after Reach)
open WordRAM.Native.Low32.Chrono.Tint
open WordRAM.FieldCPU.Gift (Charged)
open ContactPolish (parkGrandRun recoverGrandCtrl)
open DonorScan (rackInput stateIndex stateJump visited)
set_option maxRecDepth 9500
set_option maxHeartbeats 950000
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [OrderedAdd P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {c : Cursor sc u} {b f l d W R₀ w₀ halt : Nat}
  {X : Ctrl F P} {S : FiveStore.Store F} {p₀ : PortGauge.Trim.Region}
  {A H : File b} {L : Nat→Nat→Int}


theorem contactGuardInstalled (a : Recipe .rect (2*l) (4*l+1)) (C : Codec F f) (weights : Ix b→Word b)
    (front back : List Code) (n coefficient exponent R : Nat)
    (legal : u.Legal) (re : Reach a.tab sc u (contactAt c).x) (next : Reach a.tab sc u (after c))
    (ok : (Alumni.src c).Contact sc u)
    (range : ∀i∈(Alumni.src c).board.src++((Alumni.src c).board.beforeCols++(Alumni.src c).board.T),i<physical u.n)
    (installed : StencilClipSpec.agrees ((Alumni.src c).board.installed (Alumni.src c).board.matching)
      (FiveStore.eval S) (Alumni.src c).board.src ((Alumni.src c).board.beforeCols++(Alumni.src c).board.T))
    (flags : PortBitmap.Marked (physical u.n) (PortChart.queueBase a.tab u)
      ((Alumni.src c).board.X++(Alumni.src c).board.C) ((Alumni.src c).board.Y++(Alumni.src c).board.T) (PortChart.tape X))
    (countAt : (PortChart.tape X).ix (StencilPivotCursor.key (StencilStartup.directory a.tab u.n) (physical u.n)+3)=count u)
    (countN : count u≤physical u.n)
    (slots : 5*((Alumni.src c).board.X++(Alumni.src c).board.C).length+1≤2*physical u.n)
    (inputLive : Live a.tab u S X)
    (resident : PortGauge.Trim.Resident a.tab u (Alumni.src c).board p₀ X)
    (w : W≤(u.n+2)^d) (charged : Charged c A H L R₀ w₀ (WordRenewRoom.cap u W))
    (hints : Alumni.Hints A.main (Alumni.src c))
    (routes : Low32.Chrono.Record.Data A.main (physical u.n) (contactAt c).x)
    (sealed : X.index 16=grand u)
    (start : Start (installedImage a d front back halt) u (jump X front.length) n)
    (length : (installedImage a d front back halt).length≤n)
    (fit : Small b n) (budget : Small b (n+boundConstant a.tab R*(u.n*u.n*width u.n))) (room : ∀j,j*width u.n≤2*((Alumni.src c).board.old.length+2*(Alumni.src c).board.new.length) →
      Small b (Alumni.contactStart a.tab c (n+installedNumericFee a c R j)) ∧
      Small b (visited a c (Alumni.block a.tab u) (Alumni.contactStart a.tab c (n+installedNumericFee a c R j)) 0))
    (space : Small b (2*Low32.Flat.Main.offset d u.n)) (sp : Small b (Alumni.peak a.tab u))
    (cost : required a≤coefficient) (rect : StencilRepeat.fee a (physical u.n)≤R*(u.n*u.n)) :
    ∃ y Y S' j t,Run C ⟨Ordinary.image b C u,weights⟩ (installedImage a d front back halt)
      (state C H (jump X front.length)) (.step (state C Y (jump y halt))) t ∧
      t≤20+13*grand u+installedNumericFee a c R j+Alumni.contactFee a.tab c d coefficient exponent R ∧
      Live a.tab u S' y ∧ Alumni.Stowed a.tab y c (Alumni.room a.tab u) (Alumni.block a.tab u) ∧
      agrees (post (Alumni.src c) (contactAt c).x.routes).M (FiveStore.eval S')
        (post (Alumni.src c) (contactAt c).x.routes).rows (post (Alumni.src c) (contactAt c).x.routes).cols ∧
      Low32.Chrono.Record.Data Y.main (physical u.n) (after c) ∧ atReg Y.env .ti 0 ∧
      Reentry.Frame H Y ∧ Reentry.Chart (after c) Y.main (physical u.n+1) ∧
      (∀i,get Y.main .gram 8 4 i=get H.main .gram 8 4 i) ∧
      j*width u.n≤2*((Alumni.src c).board.old.length+2*(Alumni.src c).board.new.length) ∧
      Start (installedImage a d front back halt) u (jump y halt)
        (max halt (visited a c (Alumni.block a.tab u) (Alumni.contactStart a.tab c (n+installedNumericFee a c R j)) 0)) := by
  let prog := installedImage a d front back halt
  let H₁:=WordBootGate.save H .terms (grand u)
  have safe : Small b 66 := charged.reg.fixed.space
  have inputFits : (rackInput front).length≤n := by
    obtain ⟨tail,eq⟩:=installedPivot a d front back halt
    obtain ⟨q,src⟩:=firstPrefix a (rackInput front) tail (renewedRack a front).length
    rw [eq,src,List.length_append] at length
    omega
  have pc₀ : front.length+1≤n := by simpa [rackInput,ContactPolish.parkGrand] using inputFits
  have gSmall : grand u≤n := sealed ▸ start.moves.2 16
  have GR : DonorScan.Deck.read (lower b C X) 16=grand u :=
    (stateIndex C (safe.down (by decide)) (fit.down (start.moves.2 16))).trans sealed
  obtain ⟨first,gr⟩:=parkGrandRun (C:=C) (I:=⟨Ordinary.image b C u,weights⟩) (σ:=lower b C X) (H:=H)
    (installedPark a d front back halt (fit.down pc₀)) GR
  have first' : Run C ⟨Ordinary.image b C u,weights⟩ prog (state C H (jump X front.length))
      (.step (state C H₁ (jump X (rackInput front).length))) 3 := by
    simpa only [stateJump,rackInput,List.length_append,show ContactPolish.parkGrand.length=1 by rfl] using first
  have mid : Start prog u (jump X (rackInput front).length) n :=
    ⟨⟨inputFits,start.moves.2⟩,start.prog,start.rows,start.pairs,start.columns⟩
  have exitFits : (renewedInput a front).length≤n := by
    obtain ⟨tail,eq⟩:=installedSuffix a d front back halt
    rw [eq,List.length_append] at length
    omega
  obtain ⟨tail,eq⟩:=installedPivot a d front back halt
  rw [show prog=installedImage a d front back halt from rfl,eq] at mid
  have pos: (renewedRack a front).length≤n := by rw [renewedInputLen] at exitFits;omega
  have pos' : (beforeRack a (rackInput front)).length≤n := by
    rw [renewedLen,exitPC] at pos;omega
  have positive:=Nat.lt_of_lt_of_le legal.1 legal.2.1
  obtain ⟨z,B,j,k,run,fee,mat,live,bound,rate,_,atExit⟩:=
    pivotRackNative a C H₁ weights (rackInput front) tail legal ok range installed flags countAt countN
      slots inputLive resident mid pos pos' positive R rect budget
      (fun j hj=>(room j hj).1.down (by unfold Alumni.contactStart installedNumericFee;omega))
  rw [←eq] at run atExit
  simp only [Nat.add_assoc] at atExit
  let fuel:=n+installedNumericFee a c R j
  change Start prog u (jump z (renewedRack a front).length) fuel at atExit
  have hj : j*width u.n≤2*((Alumni.src c).board.old.length+2*(Alumni.src c).board.new.length) := by omega
  obtain ⟨H₂,third,st,bl,ma,au,ev⟩:=
    recoverGrandCtrl (C:=C) (I:=⟨Ordinary.image b C u,weights⟩)
      (installedRecover a d front back halt (fit.down (by rw [←renewedInputLen];exact exitFits)))
      safe (show atReg H₁.env .scale (-1) from charged.reg.fixed.neg) gr
      (show atReg H₁.env .hit _ from charged.reg.dst) live atExit
      (by rw [←renewedInputLen];unfold fuel;omega) (gSmall.trans (Nat.le_add_right ..))
  let Z:=setI z 16 (grand u)
  have charged' := charged.keepOuterTerms (show H₂.main=H.main from ma) (show H₂.aux=H.aux from au)
    (fun r o e=>(ev r o).trans (WordBootGate.sameEnv H e _))
  have gd : Z.index 16=grand u := set_eq ..
  have phys : Z.index (header a.tab)=physical u.n := bl.live.dim
  have bnd : Alumni.block a.tab u+physical u.n≤Z.index (header a.tab+1) := by
    rw [set_ne _ _ (by have:=StencilQuiet.low a.tab;omega)]
    exact bound
  have theRack : agrees (rack (Alumni.src c).board).M (FiveStore.eval B)
      (rack (Alumni.src c).board).rows (rack (Alumni.src c).board).cols := by rw [mat]; intro i _ j _;rfl
  rw [←renewedInputLen] at third st
  obtain ⟨y,Y,S',t,last,pay,new,stow,model,data,cur,frame,chart,_,pulse,restart⟩:=
    Alumni.contactSigned (halt:=halt) a C weights (renewedInput a front) back fuel coefficient exponent R
      legal re next w charged' hints routes gd phys bl bnd st theRack (length.trans (Nat.le_add_right ..))
      space sp (room j hj).2 cost (Nat.le_of_lt bl.small) rect
  have frame' : Reentry.Frame H Y := ⟨frame.aux.trans au, by rw [←show H₂.main=H.main from ma];exact frame.digit,
    by rw [←show H₂.main=H.main from ma];exact frame.high⟩
  refine ⟨y,Y,S',j,3+(k+((16+13*grand u)+t)),first'.append (run.append (third.append last)),
    by unfold installedNumericFee at *;omega,new,stow,model,data,cur,frame',chart,(by rw [←show H₂.main=H.main from ma];exact pulse),hj,restart⟩

end WordRAM.FieldCPU.ContactPeel


namespace WordRAM.FieldCPU.ContactSeed
open Lean.Grind WordRAM Ordinary Native ParityCode ParityRectRun RollKernel
open RollCode (Tape pack)
open PortChart (tape queueBase)
open PortChart.Exit (Harvest)
open PortClip (Live)
open PortTwin.Seed (Form Arrival total)
open StencilClipSpec (agrees)
open FiveBound (width)
open PortBill (physical)
open ParityPriceDigits (count)
open StencilStartup (directory)
open StencilPort (header)
open ContactPeel (afterPeel peelLength bitmapNative bitmapImage bitmapCost)
set_option maxRecDepth 9200
set_option maxHeartbeats 1250000
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {h : Harvest F P} {S : FiveStore.Store F} {X : Ctrl F P}
  {l b f n ret A J : Nat}

open Native.Low32.Chrono.Tint.Alumni
open WordRelative.Source (contactAt Reach)
open PortChart.Exit.RoundState.Rotor (Cursor)
open PortController (grand)
open Gift (Charged)
variable {c: Cursor sc u} {L₀:Nat→Nat→Int} {R w K:Nat} {name:Nat→Nat}

open WordRelative.Source (after)
open PortChart.Exit.Reopen.Gauge.Device (required)
open PortChart.Exit.Reopen.Gauge.Heritage (post)
open DonorScan (raiseStart visited)
open ContactPeel (contactGuardInstalled installedNumericFee boundConstant)
open WordRAM.Native.Low32.Chrono.Tint
variable {W d halt : Nat}
set_option maxHeartbeats 3500000
set_option maxRecDepth 13000

theorem resolvedContactGuard (a : Recipe .rect (2*l) (4*l+1)) (C : Codec F f)
    (H : File b) (weights : Ix b→Word b) (front back : List Code)
    (legal : u.Legal) (re : Reach a.tab sc u (contactAt c).x)
    (w₀:Charged c H H L₀ R w (WordRenewRoom.cap u W)) (s:Flag.Panels H.main c name)
    (hints:Hints H.main (src c))
    (route:Low32.Chrono.Record.Data H.main (physical u.n) (contactAt c).x)
    (live : Live a.tab u S X)
    (matrix : agrees (src c).front.desk.shelf.M (FiveStore.eval S)
     (src c).front.desk.shelf.rows (src c).front.desk.shelf.cols)
    (next:Reach a.tab sc u (after c))
    (flags : PortBitmap.Marked (physical u.n) (queueBase a.tab u) (src c).board.X (src c).board.Y (tape X))
    (countAt : (tape X).ix (StencilPivotCursor.key (directory a.tab u.n) (physical u.n)+3)=count u)
    (seedSeal:X.index (Seal.slot (directory a.tab u.n) (physical u.n)+1)=count u)
    (form : Form a.tab u (region a.tab u (src c)).A (region a.tab u (src c)).J X (src c).board.newGates)
    (vacant : PortTwin.Vacant (FiveStore.eval S) (src c).board.newGates)
    (resolve:ResolvedRetain a.tab u S X (src c))
    (n₀ n coefficient exponent R₁:Nat)
    (ww : W≤(u.n+2)^d)
    (pre : Start (repairImage a d front back halt) u (jump X front.length) n₀)
    (size : (repairImage a d front back halt).length≤n₀)
    (expand : ∀j,j*width u.n≤FiveStore.width S+2*(src c).board.newGates.length →
      n₀+repairBase a c j+Flag.Fresh.fullFee a.tab true c≤n)
    (fit : Small b n) (budget : Small b (n+boundConstant a.tab R₁*(u.n*u.n*width u.n))) (room : ∀j,j*width u.n≤2*((Alumni.src c).board.old.length+2*(Alumni.src c).board.new.length) →
      Small b (Alumni.contactStart a.tab c (n+installedNumericFee a c R₁ j)) ∧
      Small b (visited a c (Alumni.block a.tab u) (Alumni.contactStart a.tab c (n+installedNumericFee a c R₁ j)) 0))
    (space : Small b (2*Low32.Flat.Main.offset d u.n)) (sp : Small b (Alumni.peak a.tab u))
    (cost : required a≤coefficient) (rect : StencilRepeat.fee a (physical u.n)≤R₁*(u.n*u.n)) :
    ∃ y Y S' j t m₀,Run C ⟨Ordinary.image b C u,weights⟩ (repairImage a d front back halt)
      (state C H (jump X front.length)) (.step (state C Y (jump y halt))) t ∧
      m₀*width u.n≤FiveStore.width S+2*(src c).board.newGates.length ∧
      t≤repairBase a c m₀+4+Flag.Fresh.fullFee a.tab true c+(20+13*grand u+installedNumericFee a c R₁ j+Alumni.contactFee a.tab c d coefficient exponent R₁) ∧
      Live a.tab u S' y ∧ Alumni.Stowed a.tab y c (Alumni.room a.tab u) (Alumni.block a.tab u) ∧
      agrees (post (Alumni.src c) (contactAt c).x.routes).M (FiveStore.eval S')
        (post (Alumni.src c) (contactAt c).x.routes).rows (post (Alumni.src c) (contactAt c).x.routes).cols ∧
      Low32.Chrono.Record.Data Y.main (physical u.n) (after c) ∧ atReg Y.env .ti 0 ∧
      Reentry.Frame H Y ∧ Reentry.Chart (after c) Y.main (physical u.n+1) ∧
      (∀i,get Y.main .gram 8 4 i=get H.main .gram 8 4 i) ∧
      j*width u.n≤2*((Alumni.src c).board.old.length+2*(Alumni.src c).board.new.length) ∧
      Start (repairImage a d front back halt) u (jump y halt)
        (max halt (visited a c (Alumni.block a.tab u) (Alumni.contactStart a.tab c (n+installedNumericFee a c R₁ j)) 0)) := by
  have ok:(src c).Contact sc u:=(WordRelative.Source.cycle c).1.restart.contact
  obtain ⟨bound,slots,more⟩:=aperture legal re next
  obtain ⟨suffix,eq⟩:=repairSuffix a d front back halt
  have hi:(afterRepair a front).length≤n₀:=by
    rw [eq,List.length_append] at size;omega
  have room₀ (j) (mj:j*width u.n≤FiveStore.width S+2*(src c).board.newGates.length):
      Small b (n₀+repairBase a c j+Flag.Recover.fee a.tab true u):=by
    have h:=expand _ mj
    unfold Flag.Fresh.fullFee at h
    exact fit.down (by omega)
  rw [eq] at pre
  obtain ⟨mid,dst,y,B,S',m₀,t,k,first,price,charge,arr,built,pointers,ag,st,live',key,_,marks,money,main,aux,
      h,r,fixed,height,_,_,sealedIn⟩:=repairedNativeRetain a C H weights front suffix legal re w₀ s hints route live
    matrix bound flags countAt seedSeal form vacant slots pre hi room₀
  rw [←eq] at first st
  have used:=Nat.le_trans (Nat.le_add_right ..) built.budget
  have bound₀:=expand _ used
  have cap:n₀≤n:=by omega
  have rs:=(resolve arr built pointers).plug
  let zone:=region a.tab u (src c)
  let G:=assign dst (src c).board.p zone.B ((src c).board.old++(src c).board.new)
  let y':={y with value:=G.value}
  have ix:G.index=dst.index:=(locals _).2.1
  have res:PortGauge.Trim.Resident a.tab u (src c).board zone y':=
    restore (h:=src c) rs (fun i m=>(fixed i m).trans (congrFun ix.symm i))
      (height.trans (congrFun ix.symm _)) rfl
  have countN:count u≤physical u.n:=by
    have z:=legal.2.1;unfold physical ParityPriceDigits.count;unfold Input.n at *;omega
  have init:Start (repairImage a d front back halt) u (jump y' (afterRepair a front).length) n:=
    by
      have p:=raiseStart st (show n₀+repairBase a c m₀+k≤n by omega)
      exact ⟨⟨p.moves.1,p.moves.2⟩,p.prog,p.rows,p.pairs,p.columns⟩
  obtain ⟨z,Y,V,j,due,last,bill,buf,deck,model,route',zero,frame,chart,pulse,jb,finished⟩:=
    contactGuardInstalled (X:=y') (halt:=halt) a C weights (afterRepair a front) back n coefficient exponent R₁
      legal re next ok (freshRange legal re arr) ag marks key countN more live' res ww money h r sealedIn init
      (Nat.le_trans size cap) fit budget room space sp cost rect
  have before:Reentry.Frame H B:=⟨aux,by rw [main],by rw [main];intros;rfl⟩
  exact ⟨z,Y,V,j,_,m₀,first.append last,used,Nat.add_le_add (Nat.add_le_add price charge) bill,
    buf,deck,model,route',zero,before.trans frame,chart,(by rw [←main];exact pulse),jb,finished⟩

end WordRAM.FieldCPU.ContactSeed


namespace WordRAM.FieldCPU.ContactSeed
open Lean.Grind WordRAM Ordinary Native ParityCode ParityRectRun RollKernel
open RollCode (Tape pack)
open PortChart (tape queueBase)
open PortChart.Exit (Harvest)
open PortClip (Live)
open PortTwin.Seed (Form Arrival total)
open StencilClipSpec (agrees)
open FiveBound (width)
open PortBill (physical)
open ParityPriceDigits (count)
open StencilStartup (directory)
open StencilPort (header)
open ContactPeel (afterPeel peelLength bitmapNative bitmapImage bitmapCost)
set_option maxRecDepth 9200
set_option maxHeartbeats 1250000
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {h : Harvest F P} {S : FiveStore.Store F} {X : Ctrl F P}
  {l b f n ret A J : Nat}

open Native.Low32.Chrono.Tint.Alumni
open WordRelative.Source (contactAt Reach)
open PortChart.Exit.RoundState.Rotor (Cursor)
open PortController (grand)
open Gift (Charged)
variable {c: Cursor sc u} {L₀:Nat→Nat→Int} {R w K:Nat} {name:Nat→Nat}

open WordRelative.Source (after)
open PortChart.Exit.Reopen.Gauge.Device (required)
open PortChart.Exit.Reopen.Gauge.Heritage (post)
open DonorScan (raiseStart visited)
open ContactPeel (contactGuardInstalled installedNumericFee boundConstant)
open WordRAM.Native.Low32.Chrono.Tint
variable {W d halt : Nat}
set_option maxHeartbeats 3500000
set_option maxRecDepth 13000


theorem onCanonicalGuard (a : Recipe .rect (2*l) (4*l+1)) (C : Codec F f)
    (H : File b) (weights : Ix b→Word b) (front back : List Code)
    (legal : u.Legal) (re : Reach a.tab sc u (contactAt c).x)
    (w₀:Charged c H H L₀ R w (WordRenewRoom.cap u W)) (s:Flag.Panels H.main c name)
    (hints:Hints H.main (src c))
    (route:Low32.Chrono.Record.Data H.main (physical u.n) (contactAt c).x)
    (live : Live a.tab u (FiveStore.initial (src c).front.desk.shelf.M) X)
    (next:Reach a.tab sc u (after c))
    (flags : PortBitmap.Marked (physical u.n) (queueBase a.tab u) (src c).board.X (src c).board.Y (tape X))
    (countAt : (tape X).ix (StencilPivotCursor.key (directory a.tab u.n) (physical u.n)+3)=count u)
    (seedSeal:X.index (Seal.slot (directory a.tab u.n) (physical u.n)+1)=count u)
    (form : Form a.tab u (region a.tab u (src c)).A (region a.tab u (src c)).J X (src c).board.newGates)
    (resolve:ResolvedRetain a.tab u (FiveStore.initial (src c).front.desk.shelf.M) X (src c))
    (n₀ n coefficient exponent R₁:Nat)
    (ww : W≤(u.n+2)^d)
    (pre : Start (repairImage a d front back halt) u (jump X front.length) n₀)
    (size : (repairImage a d front back halt).length≤n₀)
    (expand : ∀j,j*width u.n≤freshLimit c →
      n₀+repairBase a c j+Flag.Fresh.fullFee a.tab true c≤n)
    (fit : Small b n) (budget : Small b (n+boundConstant a.tab R₁*(u.n*u.n*width u.n))) (room : ∀j,j*width u.n≤2*((Alumni.src c).board.old.length+2*(Alumni.src c).board.new.length) →
      Small b (Alumni.contactStart a.tab c (n+installedNumericFee a c R₁ j)) ∧
      Small b (visited a c (Alumni.block a.tab u) (Alumni.contactStart a.tab c (n+installedNumericFee a c R₁ j)) 0))
    (space : Small b (2*Low32.Flat.Main.offset d u.n)) (sp : Small b (Alumni.peak a.tab u))
    (cost : required a≤coefficient) (rect : StencilRepeat.fee a (physical u.n)≤R₁*(u.n*u.n)) :
    ∃ y Y S' j t m₀,Run C ⟨Ordinary.image b C u,weights⟩ (repairImage a d front back halt)
      (state C H (jump X front.length)) (.step (state C Y (jump y halt))) t ∧
      m₀*width u.n≤freshLimit c ∧
      t≤repairBase a c m₀+4+Flag.Fresh.fullFee a.tab true c+(20+13*grand u+installedNumericFee a c R₁ j+Alumni.contactFee a.tab c d coefficient exponent R₁) ∧
      Live a.tab u S' y ∧ Alumni.Stowed a.tab y c (Alumni.room a.tab u) (Alumni.block a.tab u) ∧
      agrees (post (Alumni.src c) (contactAt c).x.routes).M (FiveStore.eval S')
        (post (Alumni.src c) (contactAt c).x.routes).rows (post (Alumni.src c) (contactAt c).x.routes).cols ∧
      Low32.Chrono.Record.Data Y.main (physical u.n) (after c) ∧ atReg Y.env .ti 0 ∧
      Reentry.Frame H Y ∧ Reentry.Chart (after c) Y.main (physical u.n+1) ∧
      (∀i,get Y.main .gram 8 4 i=get H.main .gram 8 4 i) ∧
      j*width u.n≤2*((Alumni.src c).board.old.length+2*(Alumni.src c).board.new.length) ∧
      Start (repairImage a d front back halt) u (jump y halt)
        (max halt (visited a c (Alumni.block a.tab u) (Alumni.contactStart a.tab c (n+installedNumericFee a c R₁ j)) 0)) := by
  have present:agrees (src c).front.desk.shelf.M
      (FiveStore.eval (FiveStore.initial (src c).front.desk.shelf.M))
      (src c).front.desk.shelf.rows (src c).front.desk.shelf.cols:=by
    rw [FiveStore.initial_exact];intro _ _ _ _;rfl
  have q:=resolvedContactGuard a C H weights front back legal re w₀ s hints route live present next flags
    countAt seedSeal form (canonicalFree c) resolve n₀ n coefficient exponent R₁ ww pre size
    (fun j mj=>expand _ (by rw [←freshExact];exact mj)) fit budget room space sp cost rect
  rw [freshExact] at q
  exact q

end WordRAM.FieldCPU.ContactSeed




#print axioms WordRAM.FieldCPU.ContactSeed.onCanonicalGuard

