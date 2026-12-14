import PortEpochSelectFork

namespace PortEpoch.Later.Selection
open ParityCode
open PortChart (Cmd Check addr)
open RollKernel (Recipe)
open TensorBlocks (Table)
open PortTracked (body)
set_option maxRecDepth 7200

/-- Exactly the static chosen body at its numeric instruction anchor. -/
def SetDown (c : Nat→Program) (full : Program) (h : Nat) : Prop :=
  ∃ pre suff, h=addr pre ∧ full=pre++c h++suff

theorem downstream {K reject ret final : Nat} {a : Recipe .rect (2*K) (4*K+1)}
    {price activate cmd : Cmd} {mid gap tail site base : Program} {d : Check}
    (hotCode fuseCode : Nat → Program)
    (ok : body a price reject ret mid gap tail=
      layout a.tab activate base (addr (transaction a price reject ret mid gap site final))
        (quietFork a.tab activate cmd base d hotCode) fuseCode) :
    let q := quietAnchor a.tab activate base
    let h := q+cmd.size+2
    let f := q+(quietFork a.tab activate cmd base d hotCode q).length
    SetDown hotCode (body a price reject ret mid gap tail) h ∧
      SetDown fuseCode (body a price reject ret mid gap tail) f := by
  intro q h f
  let tx := addr (transaction a price reject ret mid gap site final)
  let start := headAt a.tab (cold a.tab activate base) tx f
  let pre := fragment a.tab (cold a.tab activate base) tx q f
  obtain ⟨_,_,_,hotPC,fusePC⟩ := forkFromLayout hotCode fuseCode ok
  let b := switch pre cmd d (addr start) h
  have qp : addr pre=q := quietAnchor_eq _ _ _ _ _ _
  have sp : addr start=whereStart a.tab (PortReplayAt.place activate base 0) :=
    coldPC _ _ _ _ _
  change body a price reject ret mid gap tail=pre++quietFork a.tab activate cmd base d hotCode q++fuseCode f at ok
  have eq : body a price reject ret mid gap tail=b++hotCode h++fuseCode f := by
    simpa only [quietFork,b,switch,qp,sp,h,List.append_assoc] using ok
  exact ⟨⟨b,fuseCode f,hotPC.symm,eq⟩,
    ⟨b++hotCode h,[],fusePC.symm,by simpa only [List.append_nil] using eq⟩⟩

#print axioms downstream
end PortEpoch.Later.Selection
