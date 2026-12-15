import WordFieldReturnDetach
import WordFieldRosterIssue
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

structure Fired (ρ:Env b) (N:Nat) (g:Birth F P): Prop where
  first : atReg ρ .dig (dir g.link.1)
  last : atReg ρ .seen (dir g.link.2)
  tip : atReg ρ .tj (dir g.tip)
  fork : ∃ (U : Units g.desk.s.g Nat) (i j : Nat),Double.Valid N g U ∧ Fork U i j g.fork ∧
     atReg ρ .blocks i ∧ atReg ρ .width j

structure Panel (h:Mem b) (N:Nat) (u:Input F P) (w:Books P) (loss:Option Nat) (g:Birth F P):Prop where
  rows : tracks h 0 N (block g)
  live : Live h N g.desk.s
  idx : Index h N w
  his : History h w N
  present : Present h N (domain u w (WordOrbit.Stamp.rest w.cs loss))

theorem Panel.keep (z:Panel h N u w loss g) (v:Shield h out) (s:Small b 66) :
    Panel out N u w loss g:=by
  have eq (p:Nat) (sp:Small b p) (ne:p≠14) (neq:p≠5) (i k:Nat):
      get out .gram p i k=get h .gram p i k:=by
    have fit:Small b (WordRAM.idx b k).val:=(WordRAM.idx b k).isLt
    have r:=v.data _ sp i _ fit ne (.inl neq)
    have a:WordRAM.idx b (WordRAM.idx b k).val=WordRAM.idx b k:=Fin.ext (idx_eq fit)
    unfold get at r;rw [a] at r;exact r
  have ei:=eq 8 (s.down (by decide)) (by decide) (by decide)
  have et:=eq 2 (s.down (by decide)) (by decide) (by decide)
  have es:=eq 7 (s.down (by decide)) (by decide) (by decide)
  have live:Live out N g.desk.s:=by
    refine ⟨fun k m=>by rw [ei];exact z.live.toTable k m,?_,z.live.room⟩
    intro i mi;unfold parent key;rw [ei];exact z.live.valid i mi
  exact ⟨fun i mi=>(ei _ _).trans (z.rows _ mi),live,
    ⟨fun k m=>(et _ _).trans (z.idx.first _ m),fun k m=>(et _ _).trans (z.idx.last _ m),
      fun k mk i mi=>(es _ _).trans (z.idx.bits _ mk _ mi)⟩,
    ⟨fun i mi=>(et _ _).trans (z.his.left _ mi),fun i mi=>(et _ _).trans (z.his.right _ mi),z.his.bound⟩,
    fun i mi=>(ei _ _).trans (z.present _ mi)⟩

def litPlan:=moduleCode++[Code.execute false capture]

theorem activated (front tail:List Code) (room:Small b (front.length+4))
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
  obtain ⟨o,e,idx,pr,live,ne,fr,ot⟩:=snapAll step.after p pin panel.rows panel.live panel.idx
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
  refine ⟨_,_,run.append (.one r),by omega,last,idx,pr,live,hist,aux,slotAt,regs,
    fun _ n=>(ot _ n).trans (sh.other _ n),?_⟩
  intro i si a b' c d e j k
  refine (fr _ si a c d j k).trans ?_
  have fit:Small b (WordRAM.idx b k).val:=(WordRAM.idx b k).isLt
  have s':=sh.data _ si j _ fit e (.inl b')
  have hh:WordRAM.idx b (WordRAM.idx b k).val=WordRAM.idx b k:=Fin.ext (idx_eq fit)
  unfold get at s';rw [hh] at s';exact s'

#print axioms activated

end Relay
end WordRAM.Native.Low32.Chrono
