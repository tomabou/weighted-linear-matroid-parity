import WordSalaryClose
namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {P F : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} 
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}


namespace Salary
open PortController (span totalColumns)
open WordOrbit
open WordSize (now)
open WordOrbit.Address (axes)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
open ParityGuard (Role move)
variable {x y z : Sheet F P} {a : Ready sc u x} {D E G : PortLedger.Record} {bill : Bill}
    {T : TensorBlocks.Table}

variable {dir send : Nat→Nat} {w : Books P} {L : List Nat}
    {o : Nat} {h' : Mem b}
open WordOrbit.Raw (changed)





namespace Carry.Switch
open Ingest (Same bit)

open PortEpoch.Physical.Sparse (reals)
open WordBootAuxCPU (atPC)

variable {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f}
    {file : File b} {prog : List Code} {pc p R w a d K : Nat}
    {V : Store} {M : Nat→Int}


open Consult.Roster (Common Slots)
open WordFredman (Cell)
open Gather (Setup desc)
open WordBootGate (save ownEnv)
open WordBootWeightAbs (compAt)
variable {en : Enabled T sc u x} {Q : Slots} {owner : Cell→Nat}
  {ot : Nat→Int} {role : ParityGuard.Role}

namespace Residual

open Ingest (Config Incoming)
open RenewWrite (Header)
variable {H : Harvest F P}

/-- Saved salary rows, directory pages, masks, links and all non-reserved metadata survive. -/
structure Outside (old g : Mem b) (n d : Nat) : Prop where
  data : ∀i<d,∀k<n+1,get g .gram 0 i k=get old .gram 0 i k
  pages : ∀p,Small b p→p≠0→p≠6→p≠11→∀i k,get g .gram p i k=get old .gram p i k
  base : g .digit=old .digit

def grant (pc : Nat):=receive pc++[Code.execute false project]
theorem sizeGrant (pc : Nat) : (grant pc).length=13:=rfl

theorem publish (front tail : List Code) (room : Small b (front.length+12))
    (size : Small b (2*grand u+1)) (width : 0<w) (cap : grand u≤R*w)
    (s : Setup file.env Q.origin d R w) (count : atReg file.env .terms (grand u))
    (ready : Ready sc u x) (c : Contact x)
    (tab : TripleTable file V M m R w K)
    (common : Common en Q role (desc w (grand u)) R w m M V ot owner) :
    ∃out q,Run C I (front++grant front.length++tail)
      (atPC σ file front.length) (.step (atPC σ out (front.length+13))) q ∧
      q≤27+1330*grand u ∧ out.aux=file.aux ∧
      Setup out.env Q.origin d R w ∧ atReg out.env .ti (grand u) ∧
      TripleTable out V M m R w K ∧
      Dues out.main x.harvest u ∧
      (∀j<grand u,get out.main .gram 0 d j=WordRAM.FieldCPU.Pulse.delta sc u x j) ∧
      Outside file.main out.main (grand u) d := by
  obtain ⟨B,q,t,le,aux,st,ti,tb,turn,digits,g,frm,z,keep⟩:=
    dispatch (C:=C) (I:=I) (σ:=σ) front ([Code.execute false project]++tail)
      (room.down (by omega)) size width cap s count ready c tab common
  obtain ⟨Y,p,r,eq,paid,cost⟩:=sweep st.toConst (size.down (by omega)) st.target ti ready c digits
    (grand u) (Nat.le_refl _)
  have ent:=WordBootCell.embedded front (grant front.length) tail 12 (show 12<13 by decide)
  have op:=Gather.putMem (C:=C) (I:=I) (σ:=σ) (file:=B) (cmd:=project)
    room ent (Exec.loop (var_read ti) r)
  have rd:=eq.other .digit (by decide)
  simp only [grant,List.append_assoc] at t op ⊢
  refine ⟨_,_,t.append (.one op),by omega,aux,st,ti,
    ⟨tb.br,tb.bw,tb.aux,?_,tb.norm,tb.size⟩,⟨?_,paid⟩,?_,?_,?_,rd.trans ((keep.other .digit (by decide)).trans frm.other)⟩
  · intro i mi
    change get Y .digit _ _ _=_
    unfold get;rw [rd];exact tb.main _ mi
  · intro i mi
    change get Y .gram _ _ _=_
    rw [eq.gr 11 (st.space.down (by decide)) i 0 small_zero (.inl (by decide))]
    exact turn _ mi
  · intro j mj
    change get Y .gram _ _ _=_
    rw [eq.gr 0 small_zero d j (size.down (by omega)) (.inl (by decide))]
    exact digits _ mj
  · intro i mi k mk
    have sk : Small b k:=size.down (by omega)
    change get Y .gram _ _ _=_
    rw [eq.gr 0 small_zero i k sk (.inl (by decide)),keep.gr 0 small_zero i k sk (.inl (by decide))]
    exact frm.data i mi k mk
  intro l sl nz ns no i k
  have left:=eq.gr l sl i (idx b k).val (idx b k).isLt (.inl ns)
  have right:=keep.gr l sl i (idx b k).val (idx b k).isLt (.inl no)
  change get Y .gram _ _ _=_
  rw [←z.plane l sl nz]
  simpa only [get,show idx b (idx b k).val=idx b k from Fin.ext (idx_eq (idx b k).isLt)]
    using left.trans right

#print axioms publish
end Residual

end Carry.Switch
end Salary
end WordRAM.Native.Low32

