import WordFieldReturnFirst
import WordGaugeRedirect
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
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

open StencilPort (header)
open _root_.WordRAM.Native.Repack.Active (Directory)
open _root_.WordRAM.Native.Birth (First shift)
variable {L:Nat→Int} {D₀:Nat→Nat}

theorem firstRelay (front tail:List Code) (pc:Small b (front.length+3))
    (ok:Good T sc u (boot T sc u))
    (wide:Probe.index σ (header T)=physical u.n) (sp:Small b (physical u.n))
    (ready:WordRAM.Native.Birth.First ok L K H)
    (table:WordRAM.Native.Low32.Chrono.Relay.Table H.main)
    (cash:Salary.Cash.Live sc H.main (grand u) j (seed ok).x D₀)
    (adr:Directory H.main (fun i=>WordRAM.Native.Birth.shift (grand u)+grand u+i) (seed ok).x.line.desk.shelf.axes
        (WordRAM.Native.Birth.shift (grand u)+grand u+span u)):
    ∃B,Run codec I (front++coldPlan T++tail) (atPC σ H front.length)
       (.step (atPC σ B (front.length+4))) (80+physical u.n*87) ∧
       WordRAM.Native.Birth.First ok L K B ∧ Salary.Cash.Live sc B.main (grand u) j (seed ok).x D₀ ∧
       Directory B.main (fun i=>WordRAM.Native.Birth.shift (grand u)+grand u+i) (seed ok).x.line.desk.shelf.axes
        (WordRAM.Native.Birth.shift (grand u)+grand u+span u) ∧
       History B.main (seed ok).x.book (physical u.n) ∧ B.aux=H.aux ∧
       get B.main .gram 5 0 9=0 ∧ WordRAM.Native.Low32.Chrono.Relay.Table B.main:=by
  obtain ⟨low,rich,J,y,prog,M,V,scJ,uJ,ini,started,build,slots⟩:=ready
  have cn:=build.ready.fixed
  have sr:=cn.space
  let A:File b:={H with main:=put H.main .gram 5 0 9 0}
  have e:Exec H.main H.env clear A.main 33:=
    .store (cn.literal _ (by decide)) zero_read (cn.literal _ (by decide)) zero_read
  have entry (i:Nat) (hi:i<4):=WordBootCell.embedded front (coldPlan T) tail i hi
  have v:=Salary.Gather.putMem (C:=codec) (I:=I) (σ:=σ) (file:=H)
    (pc.down (show front.length+0≤front.length+3 by omega)) (entry 0 (by decide)) e
  have zero:get A.main .gram 5 0 9=0:=
    WordRAM.written (sr.down (by decide)) small_zero (sr.down (by decide)) fits_zero
  let hd:=front++[Code.execute false clear]
  have le:hd.length=front.length+1:=by simp [hd]
  obtain ⟨out,run,keep,hist⟩:=cold (codec:=codec) (I:=I) (H:=A) T sc u y hd
    ([.compute false .terms (.reg .inner)]++tail)
    (pc.down (by rw [le];omega)) wide sp cn zero
  rw [le] at run
  let D:=loaded A (physical u.n) out
  have rg:atReg D.env .inner (grand J.u):=build.ready.grand
  have w:=WordBootWeightAbs.compAt (C:=codec) (I:=I) (σ:=σ) (H:=D) (r:=.terms)
    pc (entry 3 (by decide)) (var_read rg) rg.fit
  let B:=save D .terms (grand J.u)
  have e₀:Run codec I (front++coldPlan T++tail) (atPC σ H front.length)
      (.step (atPC σ B (front.length+4))) (80+physical u.n*87):=by
    rw [show 80+physical u.n*87=34+(43+physical u.n*87+3) by omega]
    simp only [hd,coldPlan,List.append_assoc] at v run w ⊢
    exact (Run.one v).append (run.append (.one w))
  have eq:(initialSheet T sc u y)=(seed ok).x:=by rw [scJ,uJ] at ini;exact ini
  rw [eq] at hist
  have fs:Frame H.main A.main 5 0:=Frame.id.put 9 0
  have frame (p:Nat) (sp:Small b p) (ne:p≠2) (nt:p≠5) (i k:Nat):
      get out .gram p i k=get H.main .gram p i k:=
    (keep.gr p sp ne i k).trans ((erasedFrame fs).gr p sp nt i k)
  have r6:=frame 6 (sr.down (by decide)) (by decide) (by decide)
  have r10:=frame 10 (sr.down (by decide)) (by decide) (by decide)
  have r13:=frame 13 (sr.down (by decide)) (by decide) (by decide)
  have r5 (i k:Nat) (lt:k<5):get out .gram 5 i k=get H.main .gram 5 i k:=by
    rw [keep.gr 5 (sr.down (by decide)) (by decide)]
    change get (put H.main .gram 5 0 9 0) .gram 5 i k=_
    simp only [get,put,idx_eq (sr.down (show 5≤66 by decide)),idx_eq (sr.down (show k≤66 by omega))]
    split
    · omega
    · rfl
  have dig:out .digit=H.main .digit:=(keep.other _ (by decide)).trans (fs.other _ (by decide))
  have has {n i:Nat} {X:ParityPrice.Lex P} (p:Has sc H.main n i X):Has sc out n i X:=by
    obtain ⟨α,r,d⟩:=p.present
    exact ⟨α,⟨r.addr,fun _ m=>(frame 0 small_zero (by decide) (by decide) _ _).trans (r.read _ m),r.bound⟩,d⟩
  refine ⟨B,e₀,⟨⟨fun i hi=>⟨(low.base _ hi).1,has (low.base _ hi).2⟩,
    low.zero.1,has low.zero.2⟩,?_,J,y,prog,M,V,scJ,uJ,ini,started,?_,slots⟩,
    ⟨⟨fun i hi=>⟨(cash.ready.1 i hi).1,has (cash.ready.1 i hi).2⟩,
      cash.ready.2.1,has cash.ready.2.2⟩,fun i hi=>(r10 i 0).trans (cash.alias _ hi)⟩,
    ⟨adr.zero,adr.addr,fun _ m=>(r13 _ _).trans (adr.row _ m),adr.bound⟩,hist,rfl,
    (keep.gr 5 (sr.down (by decide)) (by decide) _ _).trans zero,
    fun i si=>by rw [show get B.main .gram 8 4 i=get H.main .gram 8 4 i from
      frame 8 (sr.down (by decide)) (by decide) (by decide) 4 i];exact table i si⟩
  · obtain ⟨J',v,c,o₁,o₂,o₃,o₄,md⟩:=rich
    refine ⟨J',v,c,o₁,o₂,o₃,o₄,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> intros <;> change get out _ _ _ _=_
    · rw [r5 _ 0 (by decide)];apply md.coord;assumption
    · rw [r5 _ 1 (by decide)];apply md.buddy;assumption
    · rw [r5 _ 2 (by decide)];apply md.direct;assumption
    · rw [r5 _ 3 (by decide)];apply md.indirect;assumption
    · rw [r5 _ 4 (by decide)];apply md.swing;assumption
    · rw [r6];exact md.line
    · rw [r6];exact md.top
    · rw [r6];exact md.mate
  · refine ⟨⟨build.table.br,build.table.bw,build.table.aux,?_,build.table.norm,build.table.size⟩,
      build.supply,⟨⟨build.ready.grand,build.ready.shift,build.ready.next,build.ready.ix,
        build.ready.blk,build.ready.dig⟩,ownEnv D .terms rg.fit,⟨cn.one,cn.neg,cn.space⟩⟩,build.rows⟩
    intro i hi;change get out _ _ _ _=_;unfold get;rw [dig];exact build.table.main _ hi

#print axioms firstRelay

end Inactive
end Tint.Return
end WordRAM.Native.Low32.Chrono
