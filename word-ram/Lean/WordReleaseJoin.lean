import WordReleaseCycle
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
  {R : Reg} {a f : Nat → Nat} {g : Birth F P}

namespace Relay
open WordOrbit.Parent Double
variable {d e : Nat} {A : Agenda} {oldBook newBook : Book P}

open Ordinary
open WordOrbit.Address (axes)
variable {loss : Option Nat} {f₀ : Nat} {codec : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code}

open WordRAM.FieldCPU.ContactSeed.CopyMap (History)
open WordRelative.Source WordOrbit.Stamp.Color
open Tint.Return.Inactive (preserve)
variable {rd:Ready sc u x} {bill:Bill} {D E:PortLedger.Record}


open Salary.Roster.Journal (Shield Placed Settings moduleCode issue)
open Reopen
open PortBill (physical)
open WordBootAuxCPU (atPC)
open ParityUnits WordOrbit.Stamp.Arm
variable {T:TensorBlocks.Table}


namespace Wing
open Salary.Roster.Journal (Keyed keyAt lossWord except)
open WordBootGate (save ownEnv)
variable {R L:Nat} {H A:File b} {rel:Bool}
variable {U:Units g.desk.s.g Nat}

open Alarm.TriggerBit (replay replayAt Holds)
open WordBootWeightAbs (compAt)

/- A common frame for both outcomes. In the no-fold case the slot is not
    used: zero is a harmless value and no dummy link is overwritten. -/
open WordAudit.Schur (FoldData)
open WordAudit.Schur.FoldData (post)
open Tint.Entry (Wired view)
open Grant (Decorated)

structure Enrolled (H Y:File b) (N:Nat) (x y:Sheet F P) (k R L:Nat) (g:Birth F P) (paid:Bool):Prop where
  decor:Decorated Y.main N y
  aside:Aside H.main Y.main
  gate:Wired H.main g.desk.s → Wired Y.main y.line.desk.s
  const:Const Y.env
  len:atReg Y.env .terms N
  aux:Y.aux=H.aux
  cell:atReg Y.env .ti (if paid then slot x.book (some k) else 0 : Nat)
  bl:atReg Y.env .blocks R
  wi:atReg Y.env .width L
  other:∀a,a≠.gram → Y.main a=H.main a
  rest:∀p,Small b p → p≠2 → p≠5 → p≠7 → p≠8 → p≠14 → ∀j k,get Y.main .gram p j k=get H.main .gram p j k

def dimRun (dest:Nat):List Code:=[.compute false .terms (.reg .seen),.lit .blk 0]++
    moduleCode++[.execute false Tint.Marker.mark,.ordinary (.jump dest)]

theorem loadedDim (front tail:List Code) (dest:Nat) (room:Small b (front.length+7))
    (step:Debit rd D y E bill) (tr:Tracked u x D) (legal:u.Legal)
    (reach:Reach T sc u x) (reach':Reach T sc u y)
    (s:Placed file.main x) (patch:Patch (F:=F) x.book y.book (some k) none)
    (desk:y.line.desk=g.desk)
    (held:Holds file.env (physical u.n) i j t k)
    (br:atReg file.env .blocks R) (bw:atReg file.env .width L)
    (base:Panel file.main (physical u.n) u x.book (some k) g):
    ∃Y fee,Run codec I (front++dimRun dest++tail) (atPC σ file front.length)
      (.step (atPC σ Y dest)) fee ∧ fee≤204*physical u.n+45+409*y.book.cs.length ∧
      Enrolled file Y (physical u.n) x y k R L g false:=by
  let two:List Code:=[.compute false .terms (.reg .seen),.lit .blk 0]
  let f:=front++two
  let v:=f++moduleCode
  let A:=save file .terms (physical u.n)
  let B:=save A .blk 0
  have lf:f.length=front.length+2:=by unfold f;rw [List.length_append];rfl
  have lv:v.length=front.length+6:=by unfold v;rw [List.length_append,lf];rfl
  have entry (a:Nat) (h:a<2):=WordBootCell.embedded front two (moduleCode++[.execute false Tint.Marker.mark,.ordinary (.jump dest)]++tail) a h
  have r₀:=compAt (C:=codec) (I:=I) (σ:=σ) (H:=file) (r:=.terms)
    (room.down (show front.length+0≤front.length+7 by omega))
    (entry 0 (by decide)) (var_read held.size) held.size.fit
  have r₁:=WordBootWeightInit.litAt (C:=codec) (I:=I) (σ:=σ) (H:=A) (dst:=.blk)
    (room.down (show front.length+1≤front.length+7 by omega))
    (entry 1 (by decide)) fits_zero
  have armed:Settings B.env (physical u.n) (some k) (none:Option (Birth F P)):=
    ⟨⟨held.one,held.neg,held.space⟩,ownEnv file .terms held.size.fit,held.cut,ownEnv A .blk fits_zero⟩
  obtain ⟨Y,c,r₂,le,sh,z,aux,cell,regs⟩:=issue (C:=codec) (I:=I) (σ:=σ)
    (file:=B) f ([.execute false Tint.Marker.mark,.ordinary (.jump dest)]++tail) (room.down (by omega)) step tr legal reach s patch armed
  have post:=base.keep sh held.space
  have ys:=full step.after
  rw [afterDrop patch] at ys
  have idx:=post.idx.drop patch
  have hist:=Tint.Return.Inactive.unborn step post.his (WordOrbit.Packed.high legal reach').2 post.idx patch
  have kept {r:Reg} {n:Int} (h:atReg B.env r n) (m:r≠.inner) (l:r≠.ti):atReg Y.env r n:=by
    unfold atReg;rw [regs _ m l];exact h
  have c₀:Const Y.env:=⟨kept armed.one (by decide) (by decide),kept armed.neg (by decide) (by decide),held.space⟩
  have len:=kept armed.width (by decide) (by decide)
  have state:Grant.Base Y.main (physical u.n) y:=⟨z,idx,post.present.same ys.symm,hist⟩
  have lv₀:Live Y.main (physical u.n) y.line.desk.s:=by rw [desk];exact post.live
  have tr₀:tracks Y.main 0 (physical u.n) (Tint.number y.line.desk):=by rw [desk];exact post.rows
  obtain ⟨o,e,decor,fr,wire⟩:=Grant.indexLabels c₀ len state lv₀ tr₀ (WordOrbit.Packed.high legal reach').2 step.after
  let Z:File b:={Y with main:=o}
  have r₃:=Salary.Gather.putMem (C:=codec) (I:=I) (σ:=σ) (file:=Y)
    (room.down (show v.length≤front.length+7 by omega))
    (WordBootCell.embedded v [.execute false Tint.Marker.mark,.ordinary (.jump dest)] tail 0 (by simp)) e
  have jump:=WordBootAuxCPU.jumpAt (C:=codec) (I:=I) (σ:=σ) (H:=Z) (dest:=dest)
    (pr:=v++[.execute false Tint.Marker.mark,.ordinary (.jump dest)]++tail)
    (room.down (show v.length+1≤front.length+7 by omega))
    (WordBootCell.embedded v [.execute false Tint.Marker.mark,.ordinary (.jump dest)] tail 1 (by simp))
  rw [lf] at r₂
  rw [lv] at r₃ jump
  simp only [dimRun,v,f,two,List.append_assoc] at r₀ r₁ r₂ r₃ jump ⊢
  refine ⟨Z,_,.more r₀ (.more r₁ (r₂.append (.more r₃ (.one jump)))),by omega,
    ⟨decor,?_,?_,c₀,len,aux,cell,kept (show atReg B.env .blocks R from br) (by decide) (by decide),
      kept (show atReg B.env .width L from bw) (by decide) (by decide),
      fun _ n=>(fr.other _ n).trans (sh.other _ n),?_⟩⟩
  · intro j l m i
    exact (fr.gr 8 (held.space.down (by decide)) j (held.space.down (by omega))
      (.inr (by omega)) i).trans (shieldEight sh held.space j i)
  · intro w;apply wire;rw [desk]
    intro i m;unfold view;rw [shieldEight sh held.space];exact w i m
  intro p sp _ n _ eight e i j
  refine ((Grant.Guard.byFrame fr (by decide)).all sp eight i j).trans ?_
  have fit:Small b (WordRAM.idx b j).val:=(WordRAM.idx b j).isLt
  have f':=sh.data _ sp i _ fit e (.inl n)
  have eq:WordRAM.idx b (WordRAM.idx b j).val=WordRAM.idx b j:=Fin.ext (idx_eq fit)
  unfold get at f';rw [eq] at f';exact f'

#print axioms loadedDim
def commitDone (pos:Nat):List Code:=dimRun (pos+28)++replay++bright
theorem commitDoneLength (pos:Nat):(commitDone pos).length=28:=rfl

theorem splitDone (front tail:List Code) (paid:Bool) (room:Small b (front.length+27))
    (step:Debit rd D y E bill) (tr:Tracked u x D) (legal:u.Legal)
    (reach:Reach T sc u x) (reach':Reach T sc u y)
    (s:Placed file.main x)
    (onPay:paid=true→Patch x.book y.book (some k) (some g))
    (onSave:paid=false→Patch (F:=F) x.book y.book (some k) none)
    (sn:Small b (physical u.n+1))
    (held:Holds file.env (physical u.n) g.root j g.tip k)
    (br:atReg file.env .blocks R) (bw:atReg file.env .width L)
    (brief:FoldData g (physical u.n) j)
    (desk:y.line.desk=if paid then post g else g.desk)
    (bud:g.bud=g.tip+1)
    (side:get file.main .gram 8 14 g.root=if g.root∈g.desk.shelf.rows then 0 else 1)
    (tip:Small b (g.tip+2))
    (valid:Double.Valid (physical u.n) g U) (tree:Fork U g.root j g.fork)
    (base:Panel file.main (physical u.n) u x.book (some k) g):
    ∃Y fee,Run codec I (front++commitDone front.length++tail)
      (atPC σ file (if paid then front.length+8 else front.length))
      (.step (atPC σ Y (front.length+28))) fee ∧ fee≤1003*physical u.n+554+409*y.book.cs.length ∧
      Enrolled file Y (physical u.n) x y k R L g paid:=by
  cases paid with
  | false=>
    obtain ⟨Y,c,r,l,end₀⟩:=loadedDim (codec:=codec) (I:=I) (σ:=σ) front
      (replay++bright++tail) (front.length+28) (room.down (by omega))
      step tr legal reach reach' s (onSave rfl) desk held br bw base
    simp only [commitDone,List.append_assoc] at r ⊢
    exact ⟨Y,c,r,by omega,end₀⟩
  | true=>
    let f:=front++dimRun (front.length+28)
    let f₂:=f++replay
    have l:f.length=front.length+8:=by unfold f;rw [List.length_append];rfl
    have l₂:f₂.length=front.length+12:=by unfold f₂;rw [List.length_append,l];rfl
    obtain ⟨A,r,m,a,beg,lost⟩:=replayAt (C:=codec) (I:=I) (σ:=σ) f (bright++tail)
      (room.down (by omega)) held br bw
    have src:Source A g g.root j R L:=⟨beg.blocks,beg.width,beg.left,beg.right,beg.stem,beg.tip,
      beg.toConst,bud,by rw [m];exact side,tip⟩
    obtain ⟨Y,c,r₂,le,decor,aside,gate,aux,cell,bl,wi,c₀,len,oth,fr⟩:=
      loadedBright (codec:=codec) (I:=I) (σ:=σ) f₂ tail (room.down (by omega)) step tr legal reach reach'
        (by rw [m];exact s) (onPay rfl) sn beg.terms lost src valid tree brief desk (by rw [m];exact base)
    rw [l] at r
    rw [l₂] at r₂
    simp only [commitDone,f₂,f,List.append_assoc] at r r₂ ⊢
    rw [m] at oth fr aside gate
    exact ⟨Y,_,r.append r₂,by omega,decor,aside,gate,c₀,len,aux.trans a,cell,bl,wi,oth,fr⟩
#print axioms splitDone
end Wing
end Relay
end WordRAM.Native.Low32.Chrono
