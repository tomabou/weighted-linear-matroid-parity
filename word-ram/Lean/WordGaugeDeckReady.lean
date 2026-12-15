import WordGaugeDeckGather
import WordGaugeDeckSyn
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

def refresh (T:TensorBlocks.Table):List Code:=[
  .compute false .ti (.reg .terms),.compute false .old (.reg .terms),.capture .terms (.reg (header T))]
theorem refreshRun (loc:Site prog b n (refresh T)) (a:Counts file.env c)
    (phys:read σ (header T)=physical u.n) (sp:Small b (peak T u)) (fit:totalT c≤physical u.n):
    ∃Y,Run codec I prog (atPC σ file n) (.step (atPC σ Y (n+3))) 9 ∧
      Packed Y.env T c ∧ atReg Y.env .old (totalT c) ∧ Y.main=file.main ∧ Y.aux=file.aux:=by
  have pos (i:Nat) (hi:i<3):Small b (n+i):=loc.cap.down (by change n+i≤n+3;omega)
  let A:=save file .ti (totalT c)
  let B:=save A .old (totalT c)
  let Y:=save B .terms (physical u.n)
  have sz:=sp.down (show physical u.n≤peak T u by unfold peak;omega)
  have f₁:=compute (C:=codec) (I:=I) (σ:=σ) (H:=file) (dst:=.ti)
    (pos 0 (by decide)) (loc.line 0 (by change 0<3;decide)) (var_read a.count) a.count.fit
  have f₂:=compute (C:=codec) (I:=I) (σ:=σ) (H:=A) (dst:=.old)
    (pos 1 (by decide)) (loc.line 1 (by change 1<3;decide))
    (var_read (show atReg A.env .terms (totalT c) from a.count)) a.count.fit
  have f₃:=captureAt (C:=codec) (I:=I) (σ:=σ) (H:=B) (dst:=.terms) (a:=.reg (header T))
    (pos 2 (by decide)) (loc.line 2 (by change 2<3;decide))
  change labelAt σ (.reg (header T))=_ at phys
  rw [phys] at f₃
  exact ⟨Y,.more f₁ (.more f₂ (.one f₃)),
    ⟨⟨⟨a.one,a.neg,a.space⟩,ownEnv file .ti a.count.fit,a.cuts,sz⟩,ownEnv B .terms (nat_fits sz),
    a.grandAt,a.plane,sp,fit⟩,ownEnv A .old a.count.fit,rfl,rfl⟩

def prologue (T:TensorBlocks.Table):List Code:=
  gather++([.execute false Archive.stageCmd]++(refresh T++([.execute false Archive.prepCmd]++aliasCmd)))
def prepFee (c:Cursor sc u):=54+(5+totalC c*(7+117*totalT c))+9+
      (13+94*physical u.n+30*totalT c)+aliasFee c
theorem prologueLength (T:TensorBlocks.Table):(prologue T).length=13:=rfl

theorem preludeRun (loc:Site prog b n (prologue T)) (s:Sources file.main c)
    (plane:atReg file.env .seen 22) (neg:atReg file.env .scale (-1))
    (g:read σ 16=grand u) (phys:read σ (header T)=physical u.n)
    (legal:u.Legal) (re:Reach T sc u (contactAt c).x) (next:Reach T sc u (after c))
    (sp:Small b (peak T u)):
    ∃Y t,Run codec I prog (atPC σ file n) (.step (atPC σ Y (n+13))) t ∧
      t≤prepFee c ∧ Clear file.main Y.main ∧ Y.aux=file.aux ∧ Packed Y.env T c ∧
      Supply Y.main c ∧ Chain Y.main (physical u.n) c [] (totalC c) ∧ Found Y.main c:=by
  have dim:=fits legal next
  obtain ⟨E,r₁,a,m,e⟩:=gatherRun (codec:=codec) (I:=I) loc.left s plane neg g
    (sp.down (by unfold peak;omega)) (sp.down (by unfold peak;omega))
  obtain ⟨z,r₂,k,grid⟩:=routeRun (codec:=codec) (I:=I) (σ:=σ) (file:=E) a.toConfig
    (by rw [m];exact s.routes) legal re loc.right.left
  rw [m] at k
  obtain ⟨G,r₃,v,used,m',e'⟩:=refreshRun (codec:=codec) (I:=I) (file:={E with main:=z})
    loc.right.right.left a phys sp dim
  change G.main=z at m'
  rw [←m'] at grid k
  have idx:=preserve k.stays a.space s.flat
  obtain ⟨y,r₄,j,current⟩:=renewRun (codec:=codec) (I:=I) (file:=G) (σ:=σ) next
    idx grid v.toConst v.count used loc.right.right.right.left
  have l:=k.step j
  obtain ⟨u₀,cost,r₅,c₀,v₀,cur,fee⟩:=aliasRun (codec:=codec) (I:=I) (file:={G with main:=y})
    (σ:=σ) v.toPlan v.count (l.names s.names a.space) legal re (preserve l.stays a.space s.flat)
    current loc.right.right.right.right
  exact ⟨_,_,r₁.append (r₂.append (r₃.append (r₄.append r₅))),by unfold prepFee;omega,
    l.step c₀,e'.trans e,v,v₀,cur,(l.step c₀).names s.names a.space⟩

def readyCode (T:TensorBlocks.Table) (n:Nat):List Code:=
  prologue T++(forceCode T++installCmd (n+20))
theorem readyLength (T:TensorBlocks.Table) (n:Nat):(readyCode T n).length=84:=rfl
def readyFee (T:TensorBlocks.Table) (c:Cursor sc u):=prepFee c+155+
  installFee (physical u.n) (block T u) (room T u) (totalT c)

theorem readyRun (loc:Site prog b n (readyCode T n)) (s:Sources file.main c)
    (plane:atReg file.env .seen 22) (neg:atReg file.env .scale (-1))
    (g:read σ 16=grand u) (phys:read σ (header T)=physical u.n)
    (legal:u.Legal) (re:Reach T sc u (contactAt c).x) (next:Reach T sc u (after c))
    (sp:Small b (peak T u)):
    ∃τ Y t,Run codec I prog (atPC σ file n) (.step (atPC τ Y (n+84))) t ∧
      t≤readyFee T c ∧ Clear file.main Y.main ∧ Y.aux=file.aux ∧
      Boot Y.env c (room T u) (block T u) ∧ atReg Y.env .ti (totalC c) ∧
      Supply Y.main c ∧ Chain Y.main (physical u.n) c [] (totalC c) ∧
      Filled τ (block T u) (room T u) 0 (totalT c) (logical c) (dense c) ∧
      Changes σ τ (room T u) (4*totalT c):=by
  obtain ⟨E,t₁,r₁,h₁,f,d,a,m,cur,found⟩:=preludeRun (codec:=codec) (I:=I)
    loc.left s plane neg g phys legal re next sp
  obtain ⟨G,r₂,boot,plan,h,k⟩:=force (codec:=codec) (I:=I) (σ:=σ) (file:=E) loc.right.left a
  rw [←h] at m found
  obtain ⟨τ,Y,t₂,r₃,fields,keep,l,y,b,pos,fee⟩:=stage (codec:=codec) (I:=I) (σ:=σ)
    boot plan found m.map legal re next loc.right.right
  rw [←l] at m
  rw [←h,←l] at f cur
  exact ⟨τ,Y,_,r₁.append (r₂.append r₃),by unfold readyFee;omega,f,y.trans (k.trans d),
    b,pos,m,cur,fields,keep⟩
#print axioms readyRun
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
