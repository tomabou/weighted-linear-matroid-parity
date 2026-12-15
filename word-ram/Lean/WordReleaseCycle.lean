import WordReleaseGrant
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


open WordAudit.Schur (FoldData)
open WordAudit.Schur.FoldData (post hotKey)
open Tint.Entry (Wired view assign)
open Grant (Decorated)
def Aside (h out:Mem b):Prop:=∀j,14≤j→j≤17→∀i,get out .gram 8 j i=get h .gram 8 j i
theorem shieldEight (v:Shield h out) (s:Small b 66) (j i:Nat):
    get out .gram 8 j i=get h .gram 8 j i:=by
  have sm:Small b (idx b i).val:=(idx b i).isLt
  have r:=v.data 8 (s.down (by decide)) j _ sm (by decide) (.inl (by decide))
  have eq:idx b (idx b i).val=idx b i:=Fin.ext (idx_eq sm)
  unfold get at r;rw [eq] at r;exact r

theorem snapAlong (a : Ready sc u y) (p : Patch w y.book loss (some g))
    (s : Double.Boot ρ N (slot w loss) g) (m : tracks h 0 N (block g)) (v : Live h N g.desk.s)
    (prior : Index h N w) (labels : ∀j∈w.cs,Small b j)
    (xs : Present h N (domain u w (WordOrbit.Stamp.rest w.cs loss))) :
    ∃z,Exec h ρ capture z (649*N+235) ∧ Index z N y.book ∧ Present z N (axes y) ∧
      Live z N g.desk.s ∧ tracks z 0 N (block g) ∧
      (∀j,14≤j→j≤19→∀i,get z .gram 8 j i=get h .gram 8 j i) ∧
      (∀i<N,i≠slot w loss→∀p,get z .gram 2 i p=get h .gram 2 i p) ∧
      (∀p,Small b p→p≠2→p≠7→p≠8→∀j l,get z .gram p j l=get h .gram p j l) ∧
      ∀a,a≠.gram→z a=h a := by
  have ss : Small b 8:=s.space.down (by decide)
  obtain ⟨r,z,run,f,t,edges,lv⟩:=close s m v
  have base:=((prior.keep f labels ss (by decide)).keep t labels ss (by decide))
  obtain ⟨q,e,fr,idx⟩:=Double.renew base p s edges
  have keep:=fr.gr 8 ss 3 (ss.down (by decide)) (by decide) (.inl (by decide))
  have alive : Present q N (domain u w (WordOrbit.Stamp.rest w.cs loss)):=by
    intro i l
    rw [keep,t.gr _ ss _ (ss.down (by decide)) (.inr (by decide)),
      f.gr _ ss _ (ss.down (by decide)) (.inr (by decide)),xs i l]
  obtain ⟨o,done,delta,new⟩:=attach a s.toConst p s.cut idx alive s.wide.small
  have labels' : ∀j∈y.book.cs,Small b j:=by
    intro j mj;rw [p.order] at mj
    have l : j=slot w loss ∨ j∈WordOrbit.Stamp.rest w.cs loss:=List.mem_cons.mp mj
    rcases l with rfl|old
    · exact s.cut.small
    exact labels _ (WordOrbit.Stamp.sub _ _ old)
  have live : Live q N g.desk.s:=by
    have eq:=fr.gr 8 ss 4 (ss.down (by decide)) (by decide) (.inl (by decide))
    refine ⟨fun k sk=>by rw [eq];exact lv.toTable k sk,?_,lv.room⟩
    intro i mi;unfold parent key;rw [eq];exact lv.valid i mi
  rw [Double.charge] at e
  have eq : 649*N+235=21+29+(649*N+107+78):=by omega
  rw [eq]
  refine ⟨o,.both run (.both e done),idx.keep delta labels' ss (by decide),new,
    maintained live ss delta (by decide),?_,?_,?_,?_,?_⟩
  · intro i hi
    rw [delta.gr _ ss 0 small_zero (.inr (by decide)),fr.gr _ ss _ small_zero (by decide) (.inl (by decide))]
    exact edges.rows _ (by omega)
  · intro j l u i
    have sj:=s.space.down (show j≤66 by omega)
    rw [delta.gr _ ss _ sj (.inr (by omega)),fr.gr _ ss _ sj (.inr (by omega)) (.inl (by decide)),
      t.gr _ ss _ sj (.inr (by omega)),f.gr _ ss _ sj (.inr (by omega))]
  · intro i hi ne p
    have sm:=s.space.down (show 2≤66 by decide)
    have si:=s.room.down (show i≤N+1 by omega)
    rw [delta.gr _ sm _ si (.inl (by decide)),fr.gr _ sm _ si (.inl (by decide)) (.inr ne),
      t.gr _ sm _ si (.inl (by decide)),f.gr _ sm _ si (.inl (by decide))]
  · intro p sp two seven eight j l
    have v (i:Nat) (si:Small b i): get o .gram p i l=get h .gram p i l:=by
      rw [delta.gr _ sp _ si (.inl eight),fr.gr _ sp _ si (.inl eight) (.inl ⟨seven,two⟩),
        t.gr _ sp _ si (.inl eight),f.gr _ sp _ si (.inl eight)]
    have t₀:=v _ (WordRAM.idx b j).isLt
    have z:WordRAM.idx b (WordRAM.idx b j).val=WordRAM.idx b j:=Fin.ext (idx_eq (WordRAM.idx b j).isLt)
    unfold get at t₀;rw [z] at t₀;exact t₀
  intro b eb
  rw [delta.other _ eb,fr.other _ eb,t.other _ eb,f.other _ eb]

def grantPlan:=moduleCode++[Code.execute false (.both capture Grant.grant)]

theorem activatedContact (front tail:List Code) (room:Small b (front.length+4))
    (step:Debit rd D y E bill) (tr:Tracked u x D) (legal:u.Legal)
    (reach:Reach T sc u x) (reach':Reach T sc u y)
    (s:Placed file.main x) (p:Patch x.book y.book loss (some g))
    (arm:Settings file.env (physical u.n) loss (some g)) (sn:Small b (physical u.n+1))
    (fire:Fired file.env (physical u.n) g)
    (brief:FoldData g (physical u.n) j)
    (left:atReg file.env .blocks g.root) (right:atReg file.env .width j)
    (bud:g.bud=g.tip+1) (desk:y.line.desk=post g)
    (base:Panel file.main (physical u.n) u x.book loss g):
    ∃Y fee, Run codec I (front++grantPlan++tail) (atPC σ file front.length)
      (.step (atPC σ Y (front.length+5))) fee ∧ fee≤1003*physical u.n+405+409*y.book.cs.length ∧
      Decorated Y.main (physical u.n) y ∧ Aside file.main Y.main ∧
      (Wired file.main g.desk.s → Wired Y.main y.line.desk.s) ∧ Y.aux=file.aux ∧
      atReg Y.env .ti (slot x.book loss) ∧ (∀r,r≠.inner → r≠.ti → Y.env r=file.env r) ∧
      (∀a,a≠.gram → Y.main a=file.main a) ∧
      (∀p,Small b p → p≠2 → p≠5 → p≠7 → p≠8 → p≠14 → ∀j k,get Y.main .gram p j k=get file.main .gram p j k):=by
  obtain ⟨A,q,run,fee,sh,atY,aux,slotAt,regs⟩:=issue (C:=codec) (I:=I) (σ:=σ) front
    ([.execute false (.both capture Grant.grant)]++tail) (room.down (by omega)) step tr legal reach s p arm
  have held {l:Reg} {z:Int} (a:atReg file.env l z) (m:l≠.inner) (n:l≠.ti):
      atReg A.env l z:=by unfold atReg;rw [regs _ m n];exact a
  have pin:Double.Boot A.env (physical u.n) (slot x.book loss) g:=by
    obtain ⟨U,i,j,v,f,li,rj⟩:=fire.fork
    refine ⟨⟨⟨held arm.one (by decide) (by decide),held arm.neg (by decide) (by decide),arm.space⟩,
      held arm.width (by decide) (by decide),slotAt,held fire.first (by decide) (by decide),
      held fire.last (by decide) (by decide),held fire.tip (by decide) (by decide)⟩,sn,
      U,i,j,v,f,held li (by decide) (by decide),held rj (by decide) (by decide)⟩
  have panel:=base.keep sh arm.space
  obtain ⟨o,e,idx,pr,live,rows,stable,ne,fr,ot⟩:=snapAlong step.after p pin panel.rows panel.live panel.idx
    (fun _ mk=>sn.down (Nat.le_of_lt (Nat.lt_succ_of_lt ((WordOrbit.Stamp.capacity legal reach).2 _ mk).1)))
    panel.present
  have hist:History o y.book (physical u.n):=by
    apply preserve step panel.his (WordOrbit.Packed.high legal reach').2 idx
    intro i mi off
    apply ne _ mi;intro eq;subst i;exact off p.new
  have met:=fr 14 (arm.space.down (by decide)) (by decide) (by decide) (by decide)
  have last:Placed o y:=⟨fun _ m=>(met _ _).trans (atY.left _ m),
    fun _ m=>(met _ _).trans (atY.right _ m),fun _ m=>(met _ _).trans (atY.keys _ m),
    (fr 5 (arm.space.down (by decide)) (by decide) (by decide) (by decide) _ _).trans atY.count⟩
  have conf:Grant.Pins A.env (physical u.n) (slot x.book loss) j g:=
    ⟨pin.toConst,pin.wide,held left (by decide) (by decide),held right (by decide) (by decide),
      slotAt,by rw [bud];exact held fire.tip (by decide) (by decide)⟩
  obtain ⟨u₀,n,run₂,cost,all,both,gate⟩:=Grant.activate conf brief
    ⟨last,idx,pr,hist⟩ live rows p desk (WordOrbit.Packed.high legal reach').2 step.after
  have r:=Salary.Gather.putMem (C:=codec) (I:=I) (σ:=σ) (file:=A) (cmd:=.both capture Grant.grant)
    room (WordBootCell.embedded front grantPlan tail 4 (by decide)) (.both e run₂)
  simp only [grantPlan,List.append_assoc] at run r ⊢
  refine ⟨_,_,run.append (.one r),by omega,all,?_,?_,aux,slotAt,regs,
    fun _ n=>(both.other _ n).trans ((ot _ n).trans (sh.other _ n)),?_⟩
  · intro j lo hi i
    exact (both.gr _ (arm.space.down (by decide)) j (arm.space.down (by omega))
      (by omega) _).trans ((stable j lo (by omega) _).trans (shieldEight sh arm.space _ _))
  · intro w
    apply gate
    intro i l
    unfold view
    rw [stable 19 (by decide) (by decide),shieldEight sh arm.space]
    exact w i l
  intro i si a b' c d e j k
  refine (both.all si d _ _).trans ((fr _ si a c d j k).trans ?_)
  have fit:Small b (WordRAM.idx b k).val:=(WordRAM.idx b k).isLt
  have s':=sh.data _ si j _ fit e (.inl b')
  have hh:WordRAM.idx b (WordRAM.idx b k).val=WordRAM.idx b k:=Fin.ext (idx_eq fit)
  unfold get at s';rw [hh] at s';exact s'
#print axioms activatedContact

namespace Wing
open Salary.Roster.Journal (Keyed keyAt lossWord except)
open WordBootGate (save ownEnv)
variable {R L:Nat} {H A:File b} {rel:Bool}
variable {U:Units g.desk.s.g Nat}

def bright : List Code:=wing++[.lit .blk 1]++grantPlan++reset

theorem loadedBright (front tail:List Code) (room:Small b (front.length+15))
    (step:Debit rd D y E bill) (tr:Tracked u x D) (legal:u.Legal)
    (reach:Reach T sc u x) (reach':Reach T sc u y)
    (s:Placed file.main x) (p:Patch x.book y.book loss (some g))
    (sn:Small b (physical u.n+1))
    (size:atReg file.env .terms (physical u.n)) (lost:atReg file.env .old (except loss))
    (src:Source file g g.root j R L)
    (valid:Double.Valid (physical u.n) g U) (tree:Fork U g.root j g.fork)
    (brief:FoldData g (physical u.n) j) (desk:y.line.desk=post g)
    (base:Panel file.main (physical u.n) u x.book loss g):
    ∃Y fee, Run codec I (front++bright++tail) (atPC σ file front.length)
      (.step (atPC σ Y (front.length+16))) fee ∧ fee≤1003*physical u.n+542+409*y.book.cs.length ∧
      Decorated Y.main (physical u.n) y ∧ Aside file.main Y.main ∧
      (Wired file.main g.desk.s → Wired Y.main y.line.desk.s) ∧ Y.aux=file.aux ∧
      atReg Y.env .ti (slot x.book loss) ∧ atReg Y.env .blocks R ∧ atReg Y.env .width L ∧
      Const Y.env ∧ atReg Y.env .terms (physical u.n) ∧
      (∀a,a≠.gram → Y.main a=file.main a) ∧
      (∀p,Small b p → p≠2 → p≠5 → p≠7 → p≠8 → p≠14 → ∀j k,get Y.main .gram p j k=get file.main .gram p j k):=by
  let f:=front++wing
  let f₂:=f++[Code.lit .blk 1]
  let f₃:=f₂++grantPlan
  have l:f.length=front.length+8:=by rw [show f=front++wing by rfl,List.length_append];rfl
  have l₂:f₂.length=front.length+9:=by unfold f₂;rw [List.length_append,l];rfl
  have l₃:f₃.length=front.length+14:=by unfold f₃;rw [List.length_append,l₂];rfl
  obtain ⟨B,r₁,a,m₁,u₁,w₁,_,w₂⟩:=orient (codec:=codec) (I:=I) (σ:=σ) front
    ([.lit .blk 1]++grantPlan++reset++tail) (room.down (by omega)) src
  let J:=save B .blk 1
  have r₂:Run codec I (f++[.lit .blk 1]++(grantPlan++reset++tail)) (atPC σ B f.length)
      (.step (atPC σ J (f.length+1))) 1:=.one (WordBootWeightInit.litAt
       (room.down (by omega)) (WordBootCell.embedded f [Code.lit .blk 1] (grantPlan++reset++tail) 0
       (by decide)) a.cn.one.fit)
  have m₂:J.main=file.main:=m₁
  have u₂:J.aux=B.aux:=rfl
  have cn:Const J.env:=⟨a.cn.one,a.cn.neg,a.cn.space⟩
  have set:Settings J.env (physical u.n) loss (some g):=
    ⟨cn,show atReg B.env .terms (physical u.n) by unfold atReg;rw [w₁];exact size,
      show atReg B.env .old (except loss) by unfold atReg;rw [w₂];exact lost,
      ownEnv B .blk a.cn.one.fit⟩
  have fire:Fired J.env (physical u.n) g:=⟨a.first,a.last,a.tip,U,g.root,j,valid,tree,a.blocks,a.width⟩
  have park:Stored J.env R L:=⟨a.stored.blocks,a.stored.width⟩
  obtain ⟨Z,n₀,r₃,c₃,decor,aside,gate,u₃,st,reg,ot,fr⟩:=activatedContact
    (codec:=codec) (I:=I) (σ:=σ) f₂ (reset++tail) (room.down (by omega)) step tr legal reach reach'
      (show Placed J.main x by rw [m₂];exact s) p set sn fire brief a.blocks a.width src.bud desk (by rw [m₂];exact base)
  have recover:Stored Z.env R L:=by
    constructor <;> unfold atReg <;> rw [reg _ (by decide) (by decide)]
    · exact park.blocks
    exact park.width
  obtain ⟨Y,r₄,bl,wi,m₄,u₄,regs⟩:=restore (codec:=codec) (I:=I) (σ:=σ)
    f₃ tail (room.down (by omega)) recover
  have still {r:Reg} {n:Int} (h:atReg J.env r n)
      (r₀:r≠.blocks) (r₁:r≠.width) (r₂:r≠.inner) (r₃:r≠.ti):atReg Y.env r n:=by
    unfold atReg;rw [regs _ r₀ r₁,reg _ r₂ r₃];exact h
  have const:Const Y.env:=⟨still cn.one (by decide) (by decide) (by decide) (by decide),
    still cn.neg (by decide) (by decide) (by decide) (by decide),cn.space⟩
  rw [l] at r₂
  rw [l₂] at r₃
  rw [l₃] at r₄
  simp only [bright,f₃,f₂,f,List.append_assoc] at r₁ r₂ r₃ r₄ ⊢
  refine ⟨Y,_,r₁.append (r₂.append (r₃.append r₄)),by omega,?_,?_,?_,
    u₄.trans (u₃.trans (u₂.trans u₁)),?_,bl,wi,const,still set.width (by decide) (by decide) (by decide) (by decide),?_,?_⟩
  · rw [m₄];exact decor
  · rw [m₄,←m₂];exact aside
  · rw [m₄,←m₂];exact gate
  · unfold atReg;rw [regs _ (by decide) (by decide)];exact st
  · rw [m₄,←m₂];exact ot
  rw [m₄,←m₂];exact fr
#print axioms loadedBright
end Wing
end Relay
end WordRAM.Native.Low32.Chrono
