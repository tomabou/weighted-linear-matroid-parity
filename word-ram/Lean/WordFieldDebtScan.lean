import WordFieldDebtInit
namespace WordRAM.FieldCPU.Debt
open Ordinary Native ParityCode Lean.Grind ParityRectRun
open PortController (grand)
open ParityPriceDigits (count)
open ParityMachine (put)
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortEpoch.Physical.Sparse (reals)
open WordOrbit (Contact)
open Native.Pane (Directory)
open RollCode (Tape pack)
set_option maxHeartbeats 1700000
set_option maxRecDepth 7800
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f n j k pc t d R i : Nat} {sc : Scalars P} {u : Input F P}
  {C : Codec F f} {H G L : File b} {weights : Ix b→Word b}
  {x y z : Ctrl F P} {q : List Code} {s : Sheet F P}
  {X : Tape F} {name : Nat→Nat} {D N : Nat} {front back : List Code}
  {α : Nat→Int}

open PortBill (physical)
open StencilStartup (directory)
open StencilPort (header)
open StencilCode
open RollCode (setI)
open PortChart.Exit (graph)
open ForestLine.Executable
variable {T : TensorBlocks.Table} {Y Z : Tape F} {l : Nat}

def scan (T : TensorBlocks.Table) :=
  start T ;;ₜ .loop 7 8 (block load ;;ₜ probe)

def charge (u : Input F P) := before u + (grand u*21+1)

theorem charge_le (legal : u.Legal) : charge u+3≤5780*u.n := by
  have cnt : count u≤u.n := by have:=legal.2.1;unfold count Input.n at *;omega
  have pos:=Nat.lt_of_lt_of_le legal.1 legal.2.1
  have sz:=legal.2.1
  unfold charge before grand physical
  have : u.g≤u.n:=by unfold Input.n;omega
  omega

theorem account (a : PortChart.Exit.RoundState.Rotor.Ready sc u s) (c : Contact s)
    (tab : Directory b t (directory T u.n) (physical u.n) X s.line name)
    (dim : X.ix (header T)=physical u.n)
    (archive : Seal.kept (directory T u.n) (physical u.n) u X) :
    ∃Y,Runs (scan T) X Y (charge u) ∧ Frame X Y ∧ Y.ix 14=s.debt u ∧ Y.ix 15=2 := by
  let R:=directory T u.n+14*physical u.n
  have count : 2*u.g+grand u=3*count u:=by
    have:=a.state.even;unfold grand ParityPriceDigits.count;omega
  obtain ⟨Z,prep,p⟩:=beginAt s.line.desk.shelf.B dim archive
  obtain ⟨Y,run,y⟩:=iterate (n:=grand u) (k:=19) (i:=7) (j:=8)
    (body:=block load ;;ₜ probe) (fun i W=>Point X W i R s.line.desk.shelf.B u)
    p (by
      intro i li V v
      exact ⟨by rw [v.cur,v.limit];omega,step a c tab li v⟩)
      (by intro V v;rw [v.limit,v.cur];omega)
  exact ⟨Y,prep.seq run,y.toFrame,y.acc.trans (value a.state.even),y.two⟩

variable {user : Frontline F P}
theorem directoryOn (v : Directory b n D N X user name)
    (f : Frame X Y) : Directory b n D N Y user name := by
  have eq (j : Nat) (h : 16≤j) := f.fixed j (by unfold clean;omega)
  have lo:=v.lo
  refine ⟨v.lo,v.hi,v.cap,?_,?_,?_,?_⟩
  · intro i m
    have a:=v.hdr i m
    refine ⟨a.base,a.endAt,a.cap,?_,?_,?_,a.limit⟩
    all_goals
      rw [eq _ (by unfold Native.Pane.address;omega)]
      first | exact a.block | exact a.row | exact a.label
  · intro i hi m
    rw [eq _ (by unfold Native.Pane.address;omega)]
    exact v.absent _ hi m
  · intro i m
    rw [eq _ (by unfold Native.Pane.key;omega)]
    exact v.ptr _ m
  intro j i m
  rw [eq _ (by unfold Native.Pane.order;omega)]
  exact v.list _ _ m


theorem Frame.buffer {S : FiveStore.Store F} {w : Nat}
    (f : Frame X Y) (buf : StencilRelink.Buffer T S N w D X)
    (room : D+64*N≤X.ix (header T+1)) (lo : header T≤D) :
    StencilRelink.Buffer T S N w D Y := by
  have hi : 22≤header T := by unfold header;omega
  apply Arena.preserve buf _ f.mem
  intro j m
  unfold Arena.pinned at m
  exact f.fixed j (by unfold clean;omega)

theorem Frame.resident (f : Frame X Y)
    (dim : X.ix (header T)=physical u.n)
    (archive : Seal.kept (directory T u.n) (physical u.n) u X) :
    Y.ix (header T)=physical u.n ∧ Seal.kept (directory T u.n) (physical u.n) u Y := by
  refine ⟨(f.fixed _ (by unfold clean header;omega)).trans dim,
    (f.fixed _ (by unfold clean Seal.slot directory header;omega)).trans archive.1,
    (f.fixed _ (by unfold clean Seal.slot directory header;omega)).trans archive.2⟩

#print axioms account
#print axioms charge_le
end WordRAM.FieldCPU.Debt
