import PortEpochSelectAppend

namespace PortEpoch.Later.Selection
open ParityCode
open PortChart (Cmd Check addr)
open RollKernel (Recipe)
open TensorBlocks (Table)
open PortTracked (body)
open PortSplitPC (chunk)
set_option maxRecDepth 7200

def quietFork (t : Table) (activate cmd : Cmd) (base : Program)
    (d : Check) (hotCode : Nat → Program) (q : Nat) : Program :=
  let h := q+cmd.size+2
  chunk q cmd d (whereStart t (PortReplayAt.place activate base 0)) h ++ hotCode h

theorem forkFromLayout {K reject ret final : Nat} {a : Recipe .rect (2*K) (4*K+1)}
    {price activate cmd : Cmd} {mid gap tail site base : Program} {d : Check}
    (hotCode fuseCode : Nat → Program)
    (ok : body a price reject ret mid gap tail=
      layout a.tab activate base (addr (transaction a price reject ret mid gap site final))
        (quietFork a.tab activate cmd base d hotCode) fuseCode) :
    let tx := addr (transaction a price reject ret mid gap site final)
    let q := quietAnchor a.tab activate base
    let h := q+cmd.size+2
    let f := q+(quietFork a.tab activate cmd base d hotCode q).length
    let start := headAt a.tab (cold a.tab activate base) tx f
    let pre := fragment a.tab (cold a.tab activate base) tx q f
    PortReplayAt.Installed (body a price reject ret mid gap tail) activate base (addr start) ∧
      Placed a price reject ret mid gap tail site final start (addr pre) f ∧
      Forked (body a price reject ret mid gap tail) pre cmd d (addr start) h ∧
      (addr (switch pre cmd d (addr start) h)=h) ∧
      (addr (switch pre cmd d (addr start) h ++ hotCode h)=f) := by
  intro tx q h f start pre
  have qp : addr pre=q := quietAnchor_eq _ _ _ _ _ _
  have sp : addr start=whereStart a.tab (PortReplayAt.place activate base 0) :=
    coldPC _ _ _ _ _
  obtain ⟨i,p⟩ := Placed.fromLayout (quietFork a.tab activate cmd base d hotCode) fuseCode ok
  change body a price reject ret mid gap tail=pre++quietFork a.tab activate cmd base d hotCode q++fuseCode f at ok
  have eq : body a price reject ret mid gap tail=
      switch pre cmd d (addr start) h ++ hotCode h ++ fuseCode f := by
    simpa only [quietFork,switch,qp,sp,h,List.append_assoc] using ok
  refine ⟨i,by simpa only [qp] using p,⟨hotCode h++fuseCode f,by simpa only [List.append_assoc] using eq⟩,?_,?_⟩
  · calc
      addr (switch pre cmd d (addr start) h)=addr pre+(chunk (addr pre) cmd d (addr start) h).length := by
        simp only [switch,addr,List.length_append,Nat.add_assoc]
      _=h := by
        rw [qp]
        simp only [chunk,List.length_append,List.length_cons,List.length_nil,Cmd.length]
        exact Nat.add_assoc q cmd.size 2 |>.symm
  · simp only [switch,List.append_assoc,addr,List.length_append,←Nat.add_assoc]
    change addr pre+(chunk (addr pre) cmd d (addr start) h).length+(hotCode h).length=f
    rw [qp,sp]
    unfold f quietFork
    simp only [h,List.length_append,Nat.add_assoc]

#print axioms forkFromLayout
end PortEpoch.Later.Selection
