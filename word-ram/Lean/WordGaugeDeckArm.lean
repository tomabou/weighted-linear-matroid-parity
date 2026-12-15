import WordGaugeDeckChoices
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

def headerCmd (n:Nat):List Code:=[.compute false .hit .zero]++cmds loadHead (n+1)
def armCmd (n:Nat):List Code:=before n++headerCmd (n+39)
theorem armSize (n:Nat):(armCmd n).length=70:=rfl

structure Served (σ:Ordinary.State b f₀) (c:Cursor sc u) (p M j:Nat):Prop where
  pivot:read σ 24=tip (baseBook c) (fromCut c j)
  key:read σ 25=totalT c+j
  rev:read σ 28=(reverseAt c j).toNat
  start:read σ 30=beginAt c p j
  stop:read σ 36=endAt c p j
  bank:read σ 27=M
  zero:read σ 29=0
  bits:∀i<physical u.n,read σ (M+i)=marks c j i

def Changes (σ τ:Ordinary.State b f₀) (M N:Nat):Prop:=
  (∀i,Small b i→(i<24∨36<i)→(i<M∨M+N≤i)→ read τ i=read σ i) ∧
  τ.data=σ.data ∧ τ.out=σ.out

theorem result (s:Boot file.env c p M) (panel:Panel file.main c j)
    (legal:u.Legal) (re:Reach T sc u (contactAt c).x) (slot:atReg file.env .ti j)
    (base:read σ 27=M) (zero:read σ 29=0)
    (bits:∀i<physical u.n,read σ (M+i)=marks c j i):
    let out:=putIx σ (values c p j)
    Served out c p M j ∧ Changes σ out M (physical u.n):=by
  intro out
  have sp(k:Nat)(le:k≤36):Small b k:=s.space.down (by omega)
  have x:beginAt c p j≤M:=by
    have e:=s.bounds;have a:=s.split
    unfold beginAt;split <;>unfold finish at e a <;>omega
  have y:endAt c p j≤M:=by
    have e:=s.bounds;have a:=s.split
    unfold endAt;split <;>omega
  have sm:=(panel.raw s.toConst slot legal re s.terms.small).2
  have keep (i:Nat)(si:Small b i)(hi:i<24∨36<i∨i=27∨i=29) :read out i=read σ i:=by
    apply frame si
    simp only [values,List.mem_cons,List.not_mem_nil,or_false]
    rintro t (rfl|rfl|rfl|rfl|rfl) <;>exact ⟨s.space.down (by dsimp;decide),by dsimp;omega⟩
  refine ⟨⟨?_,?_,?_,?_,?_,(keep _ (sp 27 (by decide)) (by decide)).trans base,
    (keep _ (sp 29 (by decide)) (by decide)).trans zero,
    fun i mi=>(keep _ (s.fit.down (by omega)) (by have:=s.low;omega)).trans (bits _ mi)⟩,
    fun _ si hi _=>keep _ si (by omega),rfl,rfl⟩
  · exact (write_other _ _ (sp 36 (by decide)) (sp 24 (by decide)) (by decide)).trans
      ((write_other _ _ (sp 30 (by decide)) (sp 24 (by decide)) (by decide)).trans
      ((write_other _ _ (sp 28 (by decide)) (sp 24 (by decide)) (by decide)).trans
      ((write_other _ _ (sp 25 (by decide)) (sp 24 (by decide)) (by decide)).trans
      (write_read _ _ (s.terms.small.down (Nat.le_of_lt sm))))))
  · exact (write_other _ _ (sp 36 (by decide)) (sp 25 (by decide)) (by decide)).trans
      ((write_other _ _ (sp 30 (by decide)) (sp 25 (by decide)) (by decide)).trans
      ((write_other _ _ (sp 28 (by decide)) (sp 25 (by decide)) (by decide)).trans
      (write_read _ _ (s.reach.down (Nat.add_le_add_left (Nat.le_of_lt panel.on) _)))))
  · exact (write_other _ _ (sp 36 (by decide)) (sp 28 (by decide)) (by decide)).trans
      ((write_other _ _ (sp 30 (by decide)) (sp 28 (by decide)) (by decide)).trans
      (write_read _ _ (s.space.down (by have:=Bool.toNat_le (reverseAt c j);omega))))
  · exact (write_other _ _ (sp 36 (by decide)) (sp 30 (by decide)) (by decide)).trans
      (write_read _ _ (s.base.small.down x))
  · exact write_read _ _ (s.base.small.down y)

def charge (N M k:Nat):=beforeFee N M+250+13*(N+k+2*M)
theorem arm (s:Boot file.env c p M) (panel:Panel file.main c j)
    (legal:u.Legal) (re:Reach T sc u (contactAt c).x) (slot:atReg file.env .ti j)
    (loc:Site prog b n (armCmd n)):
    ∃τ Y l, Run codec I prog (atPC σ file n) (.step (atPC τ Y (n+70))) l ∧
      Served τ c p M j ∧ Changes σ τ M (physical u.n) ∧ Stable file Y ∧
      Boot Y.env c p M ∧ atReg Y.env .ti j ∧ l≤charge (physical u.n) M (totalT c+j):=by
  obtain ⟨g,U,q,run,base,zero,bits,keep,data,res,pres,fee⟩:=
    applyBits (codec:=codec) (I:=I) (σ:=σ) s.toSeed panel slot loc.left
  let V:=save U .hit 0
  have st:Stable file V:=⟨pres.1,pres.2.1,fun i a b=>by simp only [V,save,bind,ite_eq_right b];exact pres.2.2 i a b⟩
  have cn:Boot V.env c p M:=s.same (fun i a b=>(st.2.2 i a b).symm)
  have sl:atReg V.env .ti j:=by unfold atReg;rw [←st.2.2 _ (by decide) (by decide)];exact slot
  have pn:Panel V.main c j:=by rw [←st.1];exact panel
  have right:Site prog b (n+39) (headerCmd (n+39)):=loc.right
  have first:=compute (C:=codec) (I:=I) (σ:=g) (H:=U) (dst:=.hit)
    (right.cap.down (show n+39≤_ by omega)) (right.line 0 (by simp [headerCmd])) Eval.zero fits_zero
  obtain ⟨t,pr,co⟩:=choices cn pn sl legal re
  have go:=perform (C:=codec) (I:=I) (σ:=g) (H:=V) (by simp [loadHead])
    (show Site prog b (n+40) (cmds loadHead (n+40)) from right.right)
    pr cn.neg rfl
  obtain ⟨head,rest,dat,rr⟩:=result s panel legal re slot base zero bits
  exact ⟨_,_,_,run.append (.more first go),head,
    ⟨fun i si hi off=>(rest i si hi off).trans (keep i si hi off),dat.trans data,rr.trans res⟩,
    st,cn,sl,by unfold charge;omega⟩

#print axioms arm
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
