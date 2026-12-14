import PortEpochSelectCircuit

/-! Link an input-independent cold activation ahead of the signed selector.
The quiet and genuine-fuse arms can be laid out at their actual addresses
and may have arbitrary separately verified control-flow. -/
namespace PortEpoch.Later.Selection
open ParityCode
open PortChart (Cmd addr)
open PortReplayAt (place)
open RollKernel (Recipe)
open TensorBlocks (Table)
open PortTracked (body)
set_option maxRecDepth 7200

def cold (t : Table) (activate : Cmd) (base : Program) : Program :=
  place activate base (whereStart t (place activate base 0))

theorem coldPC (t : Table) (activate : Cmd) (base : Program)
    (tx fuse : Nat) :
    addr (headAt t (cold t activate base) tx fuse) =
      whereStart t (place activate base 0) := by
  rw [startPC]
  unfold whereStart
  simp only [cold,toStart,toMeet,PortUnary.Signed.programAt,PortUnary.Signed.prefixAt,
    toUnary,place,PortSplitPC.chunk,addr,List.length_append,List.length_cons,List.length_nil,Cmd.length]

theorem coldPrefix (t : Table) (activate : Cmd) (base : Program) (tx quiet fuse : Nat) :
    ∃ after : Program,
      fragment t (cold t activate base) tx quiet fuse=base++after := by
  obtain ⟨rest,r⟩ := afterCode t (cold t activate base) tx quiet fuse
  exact ⟨activate.emit (addr base) ++ [.jump (whereStart t (place activate base 0))] ++ rest,
    by simpa only [cold,place,List.append_assoc] using r⟩

theorem Placed.fromCold {K reject ret final quiet fuse : Nat} {a : Recipe .rect (2*K) (4*K+1)}
    {price activate : Cmd} {mid gap tail site base back : Program}
    (ok : body a price reject ret mid gap tail=
      fragment a.tab (cold a.tab activate base)
        (addr (transaction a price reject ret mid gap site final)) quiet fuse ++ back) :
    let start := headAt a.tab (cold a.tab activate base)
      (addr (transaction a price reject ret mid gap site final)) fuse
    PortReplayAt.Installed (body a price reject ret mid gap tail) activate base (addr start) ∧
      Placed a price reject ret mid gap tail site final start quiet fuse := by
  intro start
  refine ⟨?_,Placed.realize _ ok⟩
  obtain ⟨rest,r⟩ := afterCode a.tab (cold a.tab activate base)
    (addr (transaction a price reject ret mid gap site final)) quiet fuse
  simp only [start,coldPC]
  exact ⟨rest++back,by rw [ok,r,List.append_assoc];rfl⟩

/-- The quiet anchor is the end of the selector. To place the fuse arm
after the quiet arm, lay out quiet code with its true start first; changing
either jump target does not change the certified quiet anchor. -/
def quietAnchor (t : Table) (activate : Cmd) (base : Program) : Nat :=
  addr (fragment t (cold t activate base) 0 0 0)

def layout (t : Table) (activate : Cmd) (base : Program) (tx : Nat)
    (quietCode fuseCode : Nat → Program) : Program :=
  let q := quietAnchor t activate base
  let f := q + (quietCode q).length
  fragment t (cold t activate base) tx q f ++ quietCode q ++ fuseCode f

theorem quietAnchor_eq (t : Table) (activate : Cmd) (base : Program) (tx q f : Nat) :
    addr (fragment t (cold t activate base) tx q f) = quietAnchor t activate base :=
  congrArg ((PortController.program []).length+·) (byteSize t _ _ rfl tx q f)

theorem fuseAnchor_eq (t : Table) (activate : Cmd) (base : Program)
    (tx q f : Nat) (quietCode : Program) :
    addr (fragment t (cold t activate base) tx q f ++ quietCode)=
      quietAnchor t activate base+quietCode.length := by
  simp only [addr,List.length_append,←Nat.add_assoc]
  exact congrArg (fun n => n+quietCode.length) (quietAnchor_eq t activate base tx q f)

theorem splitLayout (t : Table) (activate : Cmd) (base : Program) (tx : Nat)
    (quietCode fuseCode : Nat → Program) :
    ∃ after : Program, layout t activate base tx quietCode fuseCode=base++after := by
  let q := quietAnchor t activate base
  let f := q+(quietCode q).length
  obtain ⟨after,h⟩ := coldPrefix t activate base tx q f
  refine ⟨after++quietCode q++fuseCode f,?_⟩
  change fragment t (cold t activate base) tx q f ++ quietCode q ++ fuseCode f=_
  rw [h]
  simp only [List.append_assoc]

theorem Placed.fromLayout {K reject ret final : Nat} {a : Recipe .rect (2*K) (4*K+1)}
    {price activate : Cmd} {mid gap tail site base : Program}
    (quietCode fuseCode : Nat → Program)
    (ok : body a price reject ret mid gap tail=
      layout a.tab activate base (addr (transaction a price reject ret mid gap site final))
        quietCode fuseCode) :
    let q := quietAnchor a.tab activate base
    let f := q+(quietCode q).length
    let start := headAt a.tab (cold a.tab activate base)
      (addr (transaction a price reject ret mid gap site final)) f
    PortReplayAt.Installed (body a price reject ret mid gap tail) activate base (addr start) ∧
      Placed a price reject ret mid gap tail site final start q f := by
  intro q f start
  apply Placed.fromCold (back:=quietCode q++fuseCode f)
  simpa only [layout,List.append_assoc] using ok

#print axioms Placed.fromLayout
#print axioms splitLayout
end PortEpoch.Later.Selection
