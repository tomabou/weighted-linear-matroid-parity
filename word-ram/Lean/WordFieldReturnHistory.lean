import WordFieldReturnShadow
import WordFieldContactCopyHistory
import WordFieldReturnLayout
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 590000
set_option maxRecDepth 8000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat→Nat} {g : Birth F P}

namespace Tint.Return
open Ordinary WordRelative.Source WordOrbit.Stamp.Color
variable {f₀ : Nat} {codec : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code} {T : TensorBlocks.Table}
    {G : Book P} {s : Frontline F P}
    {e e₁ e₂ : Expr} {x₁ x₂ z₁ z₂ : Int}
    {group:Bool}

open WordOrbit.Address (axes)
open Reopen
open Ingest (Same Grid)
open PortBill (physical)
variable {c:Cursor sc u} {H:File b}
local notation "C₀" => WordRAM.Native.Low32.Chrono.Tint.Archive.count
local notation "T₀" => WordRAM.Native.Low32.Chrono.Tint.Archive.size


namespace Inactive


open _root_.WordRAM.FieldCPU.ContactSeed.Returning (Fresh)
open _root_.WordRAM.FieldCPU.ContactSeed.CopyMap (History)
open WordRAM.Native.Bias.Account
open WordRAM.Native.Bias.Pay.Cycle (Fixed labelAtRow)
open WordRAM.Native.Bias.Pay (Current)
open Salary.Roster.Journal (Placed)
open WordRAM.Native.Reentry (Chart)
open WordBootGate (save ownEnv)
open WordBootAuxCPU (atPC)
variable {D:File b} {K R₀ w₀:Nat}

def loaded (H:File b) (N:Nat) (out:Mem b):File b:={save H .terms N with main:=out}

theorem keepFresh (f:Fresh sc u c H R₀ w₀ K) (s:Keep H.main out (after c).book.cs.length):
    Fresh sc u c (loaded H (physical u.n) out) R₀ w₀ K:=by
  let A:=loaded H (physical u.n) out
  obtain ⟨cfg,⟨V,M,buf,bank,tab,ledger,fixed,focus⟩,ptr,archive,md⟩:=f
  have sm:=cfg.constants.space
  have hi:=s.gr 13 (sm.down (by decide)) (by decide)
  have reg: Reentry.ReadyFile A (Rise.beginAt c):=
    ⟨cfg.hit,cfg.blk,cfg.dig,cfg.constants.one,cfg.constants.neg,sm⟩
  have rd:Ready sc u (after c):=(WordRelative.Source.cycle c).2.2.2.2.1
  have tt:TripleTable A V M (Rise.beginAt c) R₀ w₀ K:=by
    refine ⟨tab.br,tab.bw,tab.aux,?_,tab.norm,tab.size⟩
    intro i mi
    change get out .digit 0 i 0=_
    unfold get
    rw [s.other _ (by decide)]
    exact tab.main _ mi
  refine ⟨reg,⟨V,M,buf,bank,tt,ledger.frame (D:=A) (V':=V) (M':=M) rd (Nat.le_refl _) (fun _ _=>⟨rfl,rfl⟩)
    (fun _ _ _ _=>hi _ _),?_,focus⟩,(hi _ _).trans ptr,⟨(hi _ _).trans archive.anchor,
      fun _ m=>(hi _ _).trans (archive.whereAt _ m)⟩,output md s sm⟩
  have atEq (slot:Nat):labelAtRow out slot=labelAtRow H.main slot:=by
    funext i;unfold labelAtRow;rw [hi]
  change Fixed sc u (after c) (after c) buf V M (Salary.Gather.desc w₀ (grand u)) (Rise.beginAt c) (Rise.baseOf c) out
  unfold Fixed
  rw [atEq,atEq]
  exact ⟨fixed.1,fun _ m i=>(hi _ _).trans (fixed.2.1 _ m i),
    fun _ m i j=>(hi _ _).trans (fixed.2.2 _ m i j)⟩

#print axioms keepFresh

open StencilPort (header)

def program (T:TensorBlocks.Table):List Code:=[.capture .terms (.reg (header T)),.execute false paint]

theorem native (T:TensorBlocks.Table) (front tail:List Code) (pc:Small b (front.length+1))
    (wide:Probe.index σ (header T)=N) (sp:Small b N) (ka:Const H.env)
    (k:get H.main .gram 5 0 9=m) (le:m≤N):
    ∃out, Run codec I (front++program T++tail) (atPC σ H front.length)
       (.step (atPC σ (loaded H N out) (front.length+2))) (43+(N-m)*87) ∧ Done H.main out m (N-m):=by
  have op:=WordBootGate.captureAt (C:=codec) (I:=I) (H:=H) (σ:=σ) (dst:=.terms) (a:=.reg (header T))
    (pc.down (show front.length+0≤front.length+1 by omega))
    (WordBootCell.embedded front (program T) tail 0 (by rw [show (program T).length=2 from rfl];decide))
  change labelAt σ (.reg (header T))=N at wide
  rw [wide] at op
  let A:=save H .terms N
  have cn:Const A.env:=⟨ka.one,ka.neg,ka.space⟩
  obtain ⟨y,run,done⟩:=draw (h:=A.main) cn (ownEnv H .terms (nat_fits sp)) k le
  have op':=Salary.Gather.putMem (C:=codec) (I:=I) (σ:=σ) (file:=A) pc
    (WordBootCell.embedded front (program T) tail 1 (by rw [show (program T).length=2 from rfl];decide)) run
  rw [show 43+(N-m)*87=3+(39+(N-m)*87+1) by omega]
  exact ⟨_,(Run.one op).append (.one op'),done⟩

theorem fresh (T:TensorBlocks.Table) (front tail:List Code) (pc:Small b (front.length+1))
    (wide:Probe.index σ (header T)=physical u.n) (sp:Small b (physical u.n))
    (legal:u.Legal) (re:Reach T sc u (after c)) (f:Fresh sc u c H R₀ w₀ K):
    ∃D, Run codec I (front++program T++tail) (atPC σ H front.length)
       (.step (atPC σ D (front.length+2))) (43+(physical u.n-(after c).book.cs.length)*87) ∧
       Fresh sc u c D R₀ w₀ K ∧ History D.main (after c).book (physical u.n) ∧
       Keep H.main D.main (after c).book.cs.length ∧ D.aux=H.aux ∧ atReg D.env .terms (physical u.n):=by
  have le:(after c).book.cs.length≤physical u.n:=by
    rw [cs]
    have e:=Alumni.fits legal re
    apply Nat.le_trans _ e
    change C₀ c≤span u+2*C₀ c;omega
  obtain ⟨y,v,d⟩:=native (codec:=codec) (I:=I) T front tail pc wide sp f.openAt.constants
    f.metadata.seeded.count le
  have eq:=all f.metadata.mask le d
  exact ⟨_,v,keepFresh f d.toKeep,
    ⟨fun _ m=>(eq _ m).1,fun _ m=>(eq _ m).2,enough legal re⟩,
    d.toKeep,rfl,ownEnv H .terms (nat_fits sp)⟩

theorem cold (T:TensorBlocks.Table) (sc:Scalars P) (u:Input F P) (Y:Ctrl F P) (front tail:List Code)
    (pc:Small b (front.length+1)) (wide:Probe.index σ (header T)=physical u.n)
    (sp:Small b (physical u.n)) (ka:Const H.env) (n:get H.main .gram 5 0 9=0):
    ∃out,Run codec I (front++program T++tail) (atPC σ H front.length)
       (.step (atPC σ (loaded H (physical u.n) out) (front.length+2))) (43+physical u.n*87) ∧
       Keep H.main out 0 ∧ History out (initialSheet T sc u Y).book (physical u.n):=by
  have h:get H.main .gram 5 0 9=(0:Nat):=n
  obtain ⟨out,v,d⟩:=native (codec:=codec) (I:=I) T front tail pc wide sp ka h (Nat.zero_le _)
  have e:∀i<physical u.n,get out .gram 2 i 0=1 ∧ get out .gram 2 i 1=1:=by
    intro i mi;simpa using d.later i mi
  exact ⟨out,v,d.toKeep,fun _ m=>(e _ m).1,fun _ m=>(e _ m).2,
    fun _ m=>⟨Nat.zero_lt_of_lt m,Nat.zero_lt_of_lt m⟩⟩

#print axioms fresh
#print axioms cold

end Inactive
end Tint.Return
end WordRAM.Native.Low32.Chrono
