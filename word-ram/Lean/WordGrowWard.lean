import WordGrowLedger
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


namespace Double
open Ordinary ParityUnits WordOrbit.Stamp.Arm

theorem Forest.atRows (m:Forest h N g) (eq:∀j,j=0 ∨ j=5 ∨ j=6→∀k,get out .gram 8 j k=get h .gram 8 j k):
    Forest out N g:=by
  refine ⟨fun i l=>(eq 0 (by decide) i).trans (m.rows i l),?_⟩
  intro i mi li
  rw [eq 5 (by decide),eq 6 (by decide)];exact m.read i mi li

theorem deep (s:Boot ρ N k g) (tr:Links h N g) (run:Exec h ρ solve out (time N)):
    Forest out N g:=by
  obtain ⟨U,i,j,v,tree,left,right⟩:=s.fork
  obtain ⟨q,a,r₀,l₀,f₀,ready⟩:=double s.toConst s.room v tr left right tree s.wide
  obtain ⟨b₀,r₁,f₁,m⟩:=paintRun s.toPins ready
  obtain ⟨c,r₂,f₂,t⟩:=pin s.toPins m
  obtain ⟨d,r₃,f₃,u,v⟩:=links s.toPins c

  have all:Exec h ρ solve d (time N):=.both r₀ (.both r₁ (.both r₂ r₃))
  rw [(run.unique all).1];apply ready.atRows
  intro t ht j
  have ss:Small b 8:=s.space.down (by decide)
  have st:Small b t:=ss.down (by omega)
  rw [f₃.gr 8 ss _ st (.inl (by decide)),f₂.gr 8 ss _ st (.inl (by decide)),f₁.gr 8 ss _ st (.inl (by decide))]
end Double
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



structure Ward (h out:Mem b) (N:Nat) (g:Birth F P):Prop where
  forest:Double.Forest out N g
  keep:∀j,Small b j→j≠0→j≠2→j≠3→j≠4→j≠5→j≠6→∀k,get out .gram 8 j k=get h .gram 8 j k
theorem snapWard (a : Ready sc u y) (p : Patch w y.book loss (some g))
    (s : Double.Boot ρ N (slot w loss) g) (m : tracks h 0 N (block g)) (v : Live h N g.desk.s)
    (prior : Index h N w) (labels : ∀j∈w.cs,Small b j)
    (xs : Present h N (domain u w (WordOrbit.Stamp.rest w.cs loss))) :
    ∃z,Exec h ρ capture z (649*N+235) ∧ Index z N y.book ∧ Present z N (axes y) ∧
      Live z N g.desk.s ∧ Ward h z N g ∧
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
  have deep:=Double.deep s edges e
  rw [Double.charge] at e
  have eq : 649*N+235=21+29+(649*N+107+78):=by omega
  rw [eq]
  refine ⟨o,.both run (.both e done),idx.keep delta labels' ss (by decide),new,
    maintained live ss delta (by decide),⟨?_,?_⟩,?_,?_,?_⟩
  · apply deep.atRows;intro j hj;exact delta.gr 8 ss j (ss.down (by omega)) (.inr (by omega))
  · intro j sj n₀ n₂ n₃ n₄ n₅ n₆ k
    rw [delta.gr 8 ss j sj (.inr n₃),fr.gr 8 ss j sj (by omega) (.inl (by decide)),
      t.gr 8 ss j sj (.inr n₄),f.gr 8 ss j sj (.inr n₀)]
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

theorem activatedWard (front tail:List Code) (room:Small b (front.length+4))
    (step:Debit rd D y E bill) (tr:Tracked u x D) (legal:u.Legal)
    (reach:Reach T sc u x) (reach':Reach T sc u y)
    (s:Placed file.main x) (p:Patch x.book y.book loss (some g))
    (arm:Settings file.env (physical u.n) loss (some g)) (sn:Small b (physical u.n+1))
    (fire:Fired file.env (physical u.n) g)
    (base:Panel file.main (physical u.n) u x.book loss g):
    ∃Y fee, Run codec I (front++litPlan++tail) (atPC σ file front.length)
      (.step (atPC σ Y (front.length+5))) fee ∧ fee≤774*physical u.n+236 ∧
      Placed Y.main y ∧ Index Y.main (physical u.n) y.book ∧
      Present Y.main (physical u.n) (axes y) ∧ Live Y.main (physical u.n) g.desk.s ∧
      History Y.main y.book (physical u.n) ∧ Y.aux=file.aux ∧
      atReg Y.env .ti (slot x.book loss) ∧ (∀r,r≠.inner → r≠.ti → Y.env r=file.env r) ∧
      Ward file.main Y.main (physical u.n) g ∧
      (∀a,a≠.gram → Y.main a=file.main a) ∧
      (∀p,Small b p → p≠2 → p≠5 → p≠7 → p≠8 → p≠14 → ∀j k,get Y.main .gram p j k=get file.main .gram p j k):=by
  obtain ⟨A,q,run,fee,sh,atY,aux,slotAt,regs⟩:=issue (C:=codec) (I:=I) (σ:=σ) front
    ([.execute false capture]++tail) (room.down (by omega)) step tr legal reach s p arm
  have held {l:Reg} {z:Int} (a:atReg file.env l z) (m:l≠.inner) (n:l≠.ti):
      atReg A.env l z:=by unfold atReg;rw [regs _ m n];exact a
  have pin:Double.Boot A.env (physical u.n) (slot x.book loss) g:=by
    obtain ⟨U,i,j,v,f,li,rj⟩:=fire.fork
    refine ⟨⟨⟨held arm.one (by decide) (by decide),held arm.neg (by decide) (by decide),arm.space⟩,
      held arm.width (by decide) (by decide),slotAt,held fire.first (by decide) (by decide),
      held fire.last (by decide) (by decide),held fire.tip (by decide) (by decide)⟩,sn,
      U,i,j,v,f,held li (by decide) (by decide),held rj (by decide) (by decide)⟩
  have panel:=base.keep sh arm.space
  obtain ⟨o,e,idx,pr,live,ward,ne,fr,ot⟩:=snapWard step.after p pin panel.rows panel.live panel.idx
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
  have r:=Salary.Gather.putMem (C:=codec) (I:=I) (σ:=σ) (file:=A) (cmd:=capture)
    room (WordBootCell.embedded front litPlan tail 4 (by decide)) e
  simp only [litPlan,List.append_assoc] at run r ⊢
  refine ⟨_,_,run.append (.one r),by omega,last,idx,pr,live,hist,aux,slotAt,regs,⟨ward.forest,?_⟩,
    fun _ n=>(ot _ n).trans (sh.other _ n),?_⟩
  · intro j sj n₀ n₂ n₃ n₄ n₅ n₆ k
    refine (ward.keep j sj n₀ n₂ n₃ n₄ n₅ n₆ k).trans ?_
    have fit:Small b (WordRAM.idx b k).val:=(WordRAM.idx b k).isLt
    have s':=sh.data 8 (arm.space.down (by decide)) j _ fit (by decide) (.inl (by decide))
    have hh:WordRAM.idx b (WordRAM.idx b k).val=WordRAM.idx b k:=Fin.ext (idx_eq fit)
    unfold get at s';rw [hh] at s';exact s'
  intro i si a b' c d e j k
  refine (fr _ si a c d j k).trans ?_
  have fit:Small b (WordRAM.idx b k).val:=(WordRAM.idx b k).isLt
  have s':=sh.data _ si j _ fit e (.inl b')
  have hh:WordRAM.idx b (WordRAM.idx b k).val=WordRAM.idx b k:=Fin.ext (idx_eq fit)
  unfold get at s';rw [hh] at s';exact s'

namespace Wing
open Salary.Roster.Journal (Keyed keyAt lossWord except)
open WordBootGate (save ownEnv)
variable {R L:Nat} {H A:File b} {rel:Bool}
variable {U:Units g.desk.s.g Nat}

theorem loadedWard (front tail:List Code) (room:Small b (front.length+17))
    (step:Debit rd D y E bill) (tr:Tracked u x D) (legal:u.Legal)
    (reach:Reach T sc u x) (reach':Reach T sc u y)
    (s:Placed file.main x) (p:Patch x.book y.book loss (some g))
    (sn:Small b (physical u.n+1))
    (key:Keyed σ (physical u.n) loss rel)
    (src:Source file g i j R L)
    (valid:Double.Valid (physical u.n) g U) (tree:Fork U i j g.fork)
    (base:Panel file.main (physical u.n) u x.book loss g):
    ∃Y fee, Run codec I (front++arm rel++tail) (atPC σ file front.length)
      (.step (atPC σ Y (front.length+18))) fee ∧ fee≤774*physical u.n+379 ∧
      Placed Y.main y ∧ Index Y.main (physical u.n) y.book ∧
      Present Y.main (physical u.n) (axes y) ∧ Live Y.main (physical u.n) g.desk.s ∧
      History Y.main y.book (physical u.n) ∧ Y.aux=file.aux ∧
      atReg Y.env .ti (slot x.book loss) ∧ atReg Y.env .blocks R ∧ atReg Y.env .width L ∧
      Ward file.main Y.main (physical u.n) g ∧
      (∀a,a≠.gram → Y.main a=file.main a) ∧
      (∀p,Small b p → p≠2 → p≠5 → p≠7 → p≠8 → p≠14 → ∀j k,get Y.main .gram p j k=get file.main .gram p j k):=by
  let f:=front++wing
  let f₂:=f++confirm rel
  let f₃:=f₂++litPlan
  have l:f.length=front.length+8:=by rw [show f=front++wing by rfl,List.length_append];rfl
  have l₂:f₂.length=front.length+11:=by unfold f₂;rw [List.length_append,l];rfl
  have l₃:f₃.length=front.length+16:=by unfold f₃;rw [List.length_append,l₂];rfl
  obtain ⟨B,r₁,a,m₁,u₁,_⟩:=orient (codec:=codec) (I:=I) (σ:=σ) front
    (confirm rel++litPlan++reset++tail) (room.down (by omega)) src
  obtain ⟨J,j₀,r₂,c₂,m₂,u₂,set,fire,park⟩:=confirmed (codec:=codec) (I:=I)
    f (litPlan++reset++tail) (room.down (by omega)) key a valid tree
  rw [m₁] at m₂
  obtain ⟨Z,n₀,r₃,c₃,pl,ix,pr,live,hist,u₃,st,reg,ward,ot,fr⟩:=activatedWard
    (codec:=codec) (I:=I) (σ:=σ) f₂ (reset++tail) (room.down (by omega)) step tr legal reach reach'
      (show Placed J.main x by rw [m₂];exact s) p set sn fire (by rw [m₂];exact base)
  have recover:Stored Z.env R L:=by
    constructor <;> unfold atReg <;> rw [reg _ (by decide) (by decide)]
    · exact park.blocks
    exact park.width
  obtain ⟨Y,r₄,bl,wi,m₄,u₄,regs⟩:=restore (codec:=codec) (I:=I) (σ:=σ)
    f₃ tail (room.down (by omega)) recover
  rw [l] at r₂
  rw [l₂] at r₃
  rw [l₃] at r₄
  simp only [arm,f₃,f₂,f,List.append_assoc] at r₁ r₂ r₃ r₄ ⊢
  refine ⟨Y,_,r₁.append (r₂.append (r₃.append r₄)),by omega,?_,?_,?_,?_,?_,
    u₄.trans (u₃.trans (u₂.trans u₁)),?_,bl,wi,?_,?_,?_⟩
  · rw [m₄];exact pl
  · rw [m₄];exact ix
  · rw [m₄];exact pr
  · rw [m₄];exact live
  · rw [m₄];exact hist
  · unfold atReg;rw [regs _ (by decide) (by decide)];exact st
  · rw [m₄,←m₂];exact ward
  · rw [m₄,←m₂];exact ot
  rw [m₄,←m₂];exact fr
#print axioms loadedWard
end Wing
end Relay
end WordRAM.Native.Low32.Chrono
