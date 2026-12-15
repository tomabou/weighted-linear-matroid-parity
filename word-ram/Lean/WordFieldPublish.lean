import WordFieldHarvest
/-! Publisher at a genuine search boundary. The transient input is just
the support of ordinary labels read out of the current chart. The word
file and all fields may be arbitrary. -/
namespace WordRAM.FieldCPU.Terminal
open Ordinary Native ParityCode Lean.Grind ParityRectRun
open Address (price static Bounded)
open PortController (answer checked kept selected mark)
open ParitySquare (Walk)
set_option maxHeartbeats 1500000
set_option maxRecDepth 7300
set_option linter.unusedSectionVars false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {b f n j k pc : Nat} {sc : Scalars P} {u : Input F P}
  {C : Codec F f} {H : File b} {weights : Ix b→ Word b}
  {x y z : Ctrl F P} {q : List Code} {o : Answer}

open Native.Pane (Directory address)
open PortChart.Exit (Harvest)
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open ParityPriceDigits (count)
open PortEpoch.Physical.Sparse (reals raw raw_iff)
open ForestLine.Executable
open ParityBud (ends)
open RollCode (Tape pack)
open WordOrbit (Contact)
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {X : Tape F} {name : Nat→Nat} {D N t : Nat} {s : Sheet F P} {h : Harvest F P}
  {xs : List Nat} {A : PortLedger.Record} {front back : List Code}


structure Loaded (u : Input F P) (D N : Nat) (X : Tape F) (xs : List Nat) : Prop where
  zero : X.ix 2=0
  endLabel : X.ix 3=2*count u
  limit : X.ix 4=count u
  pane : X.ix 5=D+14*N+2*count u
  beginAt : 12≤X.ix 6
  endAt : X.ix 7=X.ix 6+xs.length
  pairs : X.ix 11=u.g
  list : cells X.ix (X.ix 6) xs

abbrev fee (n : Nat) := 89*(n*n)

theorem charge (legal : u.Legal) (a : PortChart.Exit.RoundState.Rotor.Ready sc u s)
    (track : Tracked u s A) (c : Contact s) (perm : xs.Perm (reals sc u s.harvest)) :
    cost u xs.length ≤ fee u.n := by
  obtain ⟨_,_,ln,_,few⟩:=WordAudit.terminal a track c
  have length := Nat.le_trans ln few
  rw [←perm.length_eq] at length
  have n:=Nat.lt_of_lt_of_le legal.1 legal.2.1
  have cnt : u.g+u.m/2≤u.n := by have:=legal.2.1;unfold Input.n at *;omega
  have tot : grand u≤2*u.n := by have:=legal.2.1;unfold grand count;omega
  have step : 6*xs.length+15≤87*u.n:=by omega
  have prod:= Nat.mul_le_mul cnt step
  rw [Nat.mul_left_comm u.n 87] at prod
  have sq : 1≤u.n*u.n:=Nat.mul_pos n n
  unfold cost fee
  omega

def emit (p : Nat) := (body p).map Code.ordinary

theorem length (p : Nat) : (emit p).length=24 := rfl

theorem publish (C : Codec F f) (H : File b) (weights : Ix b→Word b)
    (legal : u.Legal) (a : PortChart.Exit.RoundState.Rotor.Ready sc u s)
    (track : Tracked u s A) (c : Contact s)
    (table : Directory b t D N X s.line name)
    (perm : xs.Perm (reals sc u s.harvest)) (input : Loaded u D N X xs)
    (empty : x.result=[])
    (pre : Start (front++emit front.length++back) u (pack x X front.length) n)
    (space : Small b (n+fee u.n)) :
    ∃ out j, Native.Run C ⟨image b C u,weights⟩ (front++emit front.length++back)
      (state C H (pack x X front.length)) (.finish out) j ∧
      reveal out=s.harvest.result sc u ∧ j≤fee u.n := by
  have yes : Ready u (bit F s.harvest.board.B') xs (D+14*N) (u.g+u.m/2)
      (pack x X front.length) :=
    ⟨input.zero,input.endLabel,input.limit,input.pane,input.beginAt,input.endAt,input.pairs,
     input.list,by have:=table.lo;omega,fun _ lt=>flag a c table perm lt⟩
  have cap:= charge legal a track c perm
  obtain ⟨out,j,run,res,low⟩ := native (coded front back) C H weights sc rfl yes empty rfl pre
    (space.down (Nat.add_le_add_left cap n))
  exact ⟨out,j,run,res.trans (decode _).symm,Nat.le_trans low cap⟩

#print axioms publish
end WordRAM.FieldCPU.Terminal
