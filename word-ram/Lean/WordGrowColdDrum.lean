import WordGrowColdLink
import WordCPUColdNumbers
import WordCPUColdDimensions
import WordGrowColdReady
import WordGaugeBitmapRise
import WordRepackFirst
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

def reset : List Code := [.lit .dig 0]++(restoreGrand ++ [.compute false .outer outerExpr])
def film (T:TensorBlocks.Table) (p:Nat):List Code:=
  Tint.Cold.code T++(dims T (p+5)++(seedNumbers T++(plan T (p+31)++reset)))
theorem filmLen (T:TensorBlocks.Table) (p:Nat):(film T p).length=82:=rfl
def toll (T:TensorBlocks.Table) (u:Input F P):Nat:=
   Tint.Cold.fee (physical u.n)+17+(Alumni.Flag.Recover.fee T true u+1)+221+
     (78*physical u.n+31)+20

theorem dimmed (site:At p (dims T p) prog) (leg:u.Legal) (even:u.m%2=0)
    (cfg:Const H.env) (dim:index σ (header T)=physical u.n)
    (cnt:index σ (slot (directory T u.n) (physical u.n)+1)=ParityPriceDigits.count u)
    (bounds:Small b (slot (directory T u.n) (physical u.n)+1))
    (pc:Small b (p+19)):
    ∃τ G,Run codec I prog (atPC σ H p) (.step (atPC τ G (p+20))) (Alumni.Flag.Recover.fee T true u+1) ∧
      index τ 16=grand u ∧ index τ 19=physical u.n ∧ index τ (header T)=physical u.n ∧
      (∀i,Small b i→i≠16→i≠19→index τ i=index σ i) ∧
      τ.data=σ.data ∧ τ.out=σ.out ∧ G.main=H.main ∧ Steady H G := by
  obtain ⟨front,back,rfl,rfl⟩:=site
  obtain ⟨G,run,g,n,d,e,h,j,m,a,s⟩:=FieldCPU.Cold.dimsAt (C:=codec) (I:=I) T front back leg even
    cfg dim cnt bounds pc
  rw [List.append_assoc] at run
  exact ⟨_,G,run,g,n,d,e,h,j,m,⟨a,fun r i j k l w v _=>Subtype.ext (s.reg _ i j k l w v)⟩⟩

theorem counters (site:At p (seedNumbers T) prog) (leg:u.Legal)
    (cfg:Const H.env) (hasG:index σ 16=grand u)
    (hasN:index σ (header T)=physical u.n) (room:Small b (p+5))
    (ok:Good T sc u (boot T sc u)):
    ∃ G,Run codec I prog (atPC σ H p) (.step (atPC σ G (p+6))) 221 ∧
      Numbers G.main (seed ok).x (span u) ∧ Flow.Fuse.Counter.Frame H.main G.main ∧
      Steady H G ∧ atReg G.env .ti u.m ∧ atReg G.env .tj (seed ok).x.line.desk.shelf.N.length ∧
      atReg G.env .inner 0:=by
  obtain ⟨front,back,rfl,rfl⟩:=site
  have ready:=(seed ok).ok
  obtain ⟨G,run,num,fr,aux,_,ti,tj,zero,s⟩:=FieldCPU.Cold.seedNumbersAt (C:=codec) (I:=I)
    (σ:=σ) (T:=T) front back leg ready.state.even ready rfl cfg hasG hasN room
  rw [List.append_assoc] at run
  have count:=RoundState.countAxes ready.state.mounted.st ready.state.even
  have f:(seed ok).x.book.cs=[]:=rfl
  rw [f,List.length_nil,Nat.add_zero,PortController.totalColumns u ready.state.even] at count
  change (axes (seed ok).x).length=span u at count
  rw [count] at num
  exact ⟨G,run,num,fr,⟨aux,fun r i j k l _ v _=>s r v k i j l⟩,ti,tj,zero⟩

theorem restored (site:At p reset prog) (room:Small b (p+4))
    (orig:Native.Birth.Live H (grand u) k i) (s:Steady H G) (hasG:index σ 16=grand u):
    ∃Z,Run codec I prog (atPC σ G p) (.step (atPC σ Z (p+4))) 20 ∧ Z.main=G.main ∧
      Steady H Z ∧ Native.Birth.Live Z (grand u) k i:=by
  have lines:=site.lines (n:=4) rfl room
  have z:=WordBootWeightInit.litAt (C:=codec) (I:=I) (σ:=σ) (H:=G) (dst:=.dig) (z:=0)
    (room.down (show p≤p+4 by omega)) (lines.line 0 (by change 0<4;decide)) fits_zero
  let B:=WordBootGate.save G .dig 0
  have keep:Steady H B:=by
    refine s.trans ⟨rfl,?_⟩
    intro r _ _ _ _ _ _ nd
    change WordRAM.bind G.env .dig _ r=_
    rw [WordRAM.bind,ite_eq_right nd]
  have h:∃J,Run codec I prog (atPC σ B (p+1)) (.step (atPC σ J (p+3))) 6 ∧
     atReg J.env .inner (grand u) ∧ atReg J.env .terms (grand u) ∧
     J.main=B.main ∧ J.aux=B.aux ∧ (∀ (r:Reg),r≠.inner → r≠.terms → J.env r=B.env r):=by
    unfold reset at site
    obtain ⟨_,tail⟩:=site.split (n:=1) rfl
    obtain ⟨res,_⟩:=tail.split (n:=2) rfl
    obtain ⟨front,back,e,eq⟩:=res
    have x:=FieldCPU.Cold.restoreGrandAt (C:=codec) (I:=I) (H:=B) (σ:=σ) (u:=u) front back hasG
      (room.down (by omega))
    rw [eq,←List.append_assoc,e,show p+3=front.length+2 by omega]
    exact x
  obtain ⟨J,a,v,t,m,aux,q⟩:=h
  have steady:Steady H J:=keep.trans ⟨aux,fun r _ _ t i _ _ _=>q r i t⟩
  have dig:atReg J.env .dig 0:=by
    unfold atReg;rw [q _ (by decide) (by decide)]
    exact ownEnv G .dig fits_zero
  obtain ⟨Z,c,w,e,k⟩:=restoreOuter (codec:=codec) (I:=I) (σ:=σ)
    (room.down (show p+3≤p+4 by omega)) (lines.line 3 (by change 3<4;decide)) orig steady v t dig
  exact ⟨Z,(Run.one z).append (a.append c),w.trans m,e,k⟩

#print axioms counters
#print axioms restored
#print axioms dimmed
end WordRAM.Native.Consult.Track.ColdRows
