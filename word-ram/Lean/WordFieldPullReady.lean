import WordFieldPullGather
namespace WordRAM.FieldCPU.Pull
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

open Terminal (bit high taken)
open PortEpoch.Physical.Sparse (raw raw_iff)
open ForestLine.Executable

theorem length : (keys α k).length≤k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => rw [keys,List.length_append];unfold hit;split <;> simp <;> omega

theorem mem (lt : j<k) : 2*j∈keys α k ↔ Pulse.even (α j)=true := by
  induction k with
  | zero => contradiction
  | succ k ih =>
    rw [keys,List.mem_append]
    by_cases e : j=k
    · subst j
      have off {l : Nat} (le : l≤k) : 2*k∉keys α l := by
        induction l with
        | zero => simp [keys]
        | succ l il =>
          rw [keys,List.mem_append];unfold hit
          have:=il (by omega)
          split <;> simp [this] <;> omega
      simp [off (Nat.le_refl _),hit]
    rw [ih (by omega)]
    unfold hit;split <;> simp <;> omega

theorem lookup (a : PortChart.Exit.RoundState.Rotor.Ready sc u s) (c : Contact s)
    (table : Directory b t D N X s.line name)
    (bound : ∀i∈s.line.desk.shelf.axes,name i<N) (lt : j<count u) :
    let R := D+14*N
    12≤X.ix (R+2*j)+1 ∧ X.ix (R+2*j)+1<R ∧
      (X.ix (X.ix (R+2*j)+1)=0 ↔ (bit F s.harvest.board.B' j≠0 ↔
        2*j∉keys (Pulse.delta sc u s) (count u))) := by
  intro R
  have live:= (WordAudit.renewal a c).restart.contact
  have lg : j<grand u:=by unfold grand;omega
  have r : raw u (2*j)=true := (raw_iff a.state.even _).mpr (by omega)
  have real:=_root_.of_decide_eq_true r
  have m : 2*j∈s.line.desk.shelf.axes :=
    Desk.realAxis (live.phase.base.armed.ready.table.part.subset real)
  have p:= table.ptr _ m
  have side:=table.hdr _ m
  change X.ix (R+2*j)=_ at p
  rw [p,side.row,high,taken live real,mem lt,←(Pulse.both a c lg).1]
  have key:= (PortEpoch.Physical.Sparse.request live a.state.prior.main rfl).1
  rw [←key.mem_iff,List.mem_filter,r]
  refine ⟨by have:=side.base;omega,by have:=bound _ m;unfold Native.Pane.address R;omega,?_⟩
  change 2*j∈s.line.desk.shelf.rows ↔
    ((2*j∈s.line.desk.shelf.rows ∧ 2*j∉s.harvest.walk) ∨
      (2*j∉s.line.desk.shelf.rows ∧ 2*j∈s.harvest.walk) ↔ ¬(2*j∈s.harvest.walk ∧ true=true))
  grind

theorem ready (a : PortChart.Exit.RoundState.Rotor.Ready sc u s) (c : Contact s)
    (table : Directory b t D N X s.line name)
    (bound : ∀i∈s.line.desk.shelf.axes,name i<N)
    (input : Terminal.Loaded u D N X [])
    (got : Picked (pack x X pc) y (keys (Pulse.delta sc u s) (count u))) :
    Terminal.Ready u (bit F s.harvest.board.B') (keys (Pulse.delta sc u s) (count u)) (D+14*N) (count u) y := by
  have lo:=table.lo
  have p : (pack x X pc).index 5=D+14*N+2*count u:=input.pane
  have set (i : Nat) (e : i≠6) (f : i≠7) (g : i≠8) (h : i≠9) (l : i<D+14*N+2*count u) :
      y.index i=X.ix i:=got.fixed _ e f g h (by omega)
  refine ⟨(set _ (by decide) (by decide) (by decide) (by decide) (by omega)).trans input.zero,
    (set _ (by decide) (by decide) (by decide) (by decide) (by omega)).trans input.endLabel,
    (set _ (by decide) (by decide) (by decide) (by decide) (by omega)).trans input.limit,
    (set _ (by decide) (by decide) (by decide) (by decide) (by omega)).trans input.pane,
    by rw [got.first];omega,by rw [got.first,got.endAt],
    (set _ (by decide) (by decide) (by decide) (by decide) (by omega)).trans input.pairs,
    by rw [got.first];exact got.stored,by omega,?_⟩
  intro j lt
  obtain ⟨l,r,h⟩:=lookup a c table bound lt
  rw [set _ (by omega) (by omega) (by omega) (by omega) (by omega),
    set _ (by omega) (by omega) (by omega) (by omega) (by omega)]
  exact ⟨l,h⟩

theorem charge (legal : u.Legal) (α : Nat→Int) :
    Terminal.cost u (keys α (count u)).length ≤ Terminal.fee u.n := by
  have len:=length (k:=count u) (α:=α)
  have n:=Nat.lt_of_lt_of_le legal.1 legal.2.1
  have cnt : count u≤u.n := by have:=legal.2.1;unfold count Input.n at *;omega
  have step : 6*(keys α (count u)).length+15≤87*u.n:=by omega
  have prod:= Nat.mul_le_mul cnt step
  rw [Nat.mul_left_comm u.n 87] at prod
  have sq : 1≤u.n*u.n:=Nat.mul_pos n n
  change count u*(6*(keys α (count u)).length+15)+2≤89*(u.n*u.n)
  omega

#print axioms ready
end WordRAM.FieldCPU.Pull
