import PortPackDebit
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PortGauge.Trim.Pack
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags Raw
open PortBill (physical)
open PortController (span grand)
open PortPivot (Bid)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live)
open StencilPort (header)
open PortChart.Replay (Untouched hop jumped hopRun)
open PortChart.Exit (Harvest Books reserve rack)
open PortChart.Exit.Reopen (tip bud)
open PortChart.Exit.Compact (Alias axis cut chart accounts capacity Indexed Ribbon address)
open PortChart.Exit.Reopen.Gauge.Heritage (post)
open Reroll (control Same)
open Form (Raw)
set_option maxHeartbeats 1900000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {q : Bid}
    {x y z : Ctrl F P} {s : Store F} {a : Alias} {h : Harvest F P}
    {i j k d l n m o : Nat} {N T U M V B X Y W Z D E J R K S : Nat}
    {g : ForestLine.Executable.Shelf F} {w : Books P} {p : Region}
    {L G H A rs cs ks : List Nat} {routes : Nat→List Nat} {side : Bool}


variable {f f' : Nat→Bool} {path : Nat→Nat} {b : Alias}

open PortChart.Exit.Compact (ledger bud_eq tip_eq)
open PortChart.Exit.Reopen.Gauge.Device (rotate)

open PortDeadlineMerge (key)
open PortRefresh (twin twinRun)
open PortLaunch.Records (ptr)
set_option maxHeartbeats 2400000

def acquire (t : Table) := Reroll.seek t ;;ₚ Reroll.takeWord 4 18 ;;ₚ Reroll.takeWord 6 19 ;;ₚ Reroll.takeWord 1 20 ;;ₚ Reroll.takeWord 1 21 ;;ₚ Reroll.takeWord 3 22

def preset (rev : Bool) := (if rev then
  block [.mov 14 18,.lit 15 0,.mov 16 20,.inc 16,.inc 16,.mov 13 21]
  else block [.mov 14 18,.lit 15 0,.mov 16 19,.mov 13 22]) ;;ₚ hop 14 1 1

def origin (p : Region) (rev : Bool) := if rev then p.S+2 else p.D
def deliver (p : Region) (rev : Bool) := if rev then p.U else p.old
def strideOf (rev : Bool) := if rev then 4 else 2
def settle (rev : Bool) := preset rev ;;ₚ debit rev (strideOf rev)

structure Billhead (x : Ctrl F P) (p : Region) : Prop where
  maps : x.index 18=p.T
  signed : x.index 19=p.D
  scores : x.index 20=p.S
  live : x.index 21=p.U
  backup : x.index 22=p.old

theorem Billhead.shift (b₀ : Billhead x p) (h : ∀i,17<i→y.index i=x.index i) : Billhead y p :=
  ⟨(h _ (by decide)).trans b₀.maps,
   (h _ (by decide)).trans b₀.signed,
   (h _ (by decide)).trans b₀.scores,
   (h _ (by decide)).trans b₀.live,
   (h _ (by decide)).trans b₀.backup⟩

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem acquireRun (sc : Scalars P) (h : Words x (control t u.n) p)
    (old : x.index (control t u.n+15)=p.old) (dim : x.index 1=physical u.n) :
    ∃y,Runs sc u (acquire t) x y (47*physical u.n+23) ∧ Same x y ∧ Billhead y p := by
  have lo:=Reroll.controlFloor t u.n
  obtain ⟨m0,r0,f0,c0,_⟩:=Reroll.seekRun sc t u dim
  obtain ⟨m1,r1,f1,c1,p1,k1⟩:=Reroll.takeWordRun sc u 18 4 (by decide) c0 (by omega)
  obtain ⟨m2,r2,f2,c2,p2,k2⟩:=Reroll.takeWordRun sc u 19 6 (by decide) c1 (by omega)
  obtain ⟨m3,r3,f3,c3,p3,k3⟩:=Reroll.takeWordRun sc u 20 1 (by decide) c2 (by omega)
  obtain ⟨m4,r4,f4,c4,p4,k4⟩:=Reroll.takeWordRun sc u 21 1 (by decide) c3 (by omega)
  obtain ⟨m5,r5,f5,_,p5,k5⟩:=Reroll.takeWordRun sc u 22 3 (by decide) c4 (by omega)
  refine ⟨m5,(r0.seq (r1.seq (r2.seq (r3.seq (r4.seq (r5)))))).mono (by unfold Reroll.seekFee;omega),Reroll.Same.link f0 (Reroll.Same.link f1 (Reroll.Same.link f2 (Reroll.Same.link f3 (Reroll.Same.link f4 (f5))))),⟨?_,?_,?_,?_,?_⟩⟩
  · rw [k5 18 (by decide) (by decide),k4 18 (by decide) (by decide),k3 18 (by decide) (by decide),k2 18 (by decide) (by decide),p1,f0.same _ (by omega)]
    exact h.rows
  · rw [k5 19 (by decide) (by decide),k4 19 (by decide) (by decide),k3 19 (by decide) (by decide),p2,f1.same _ (by omega),f0.same _ (by omega)]
    exact h.signed
  · rw [k5 20 (by decide) (by decide),k4 20 (by decide) (by decide),p3,f2.same _ (by omega),f1.same _ (by omega),f0.same _ (by omega)]
    exact h.cache
  · rw [k5 21 (by decide) (by decide),p4,f3.same _ (by omega),f2.same _ (by omega),f1.same _ (by omega),f0.same _ (by omega)]
    exact h.queue
  · rw [p5,f4.same _ (by omega),f3.same _ (by omega),f2.same _ (by omega),f1.same _ (by omega),f0.same _ (by omega)]
    exact old

theorem presetRun (sc : Scalars P) (u : Input F P) (h : Billhead x p) (rev : Bool)
    (dim : x.index 1=N) :
    ∃y,Runs sc u (preset rev) x y (4*N+8) ∧ Untouched x y 11 17 ∧
      y.index 16=origin p rev ∧ y.index 13=deliver p rev ∧ y.index 14=p.T+N ∧ y.index 15=0 := by
  let ops : List Atom := if rev then [.mov 14 18,.lit 15 0,.mov 16 20,.inc 16,.inc 16,.mov 13 21]
    else [.mov 14 18,.lit 15 0,.mov 16 19,.mov 13 22]
  let m:=after sc x ops
  have r : Runs sc u (if rev then
      block [.mov 14 18,.lit 15 0,.mov 16 20,.inc 16,.inc 16,.mov 13 21]
      else block [.mov 14 18,.lit 15 0,.mov 16 19,.mov 13 22]) x m 6 := by
    have first:=straight sc u x ops
    cases rev <;> exact first.mono (by decide)
  have f : Untouched x m 11 17 := by
    cases rev <;> refine ⟨?_,rfl,rfl,rfl⟩ <;> intro i l <;>
      simp only [m,ops,if_true,Bool.false_eq_true,if_false,after,act] <;>
      repeat rw [set_ne _ _ (by omega)]
  let y:=jumped m 14 1 (m.index 1)
  have q₁ : Runs sc u (hop 14 1 1) m y (m.index 1*4+2) :=
    hopRun sc u m _ _ _ (by decide) (by decide) (by decide)
  have size:=(f.same _ (by decide : 1<11 ∨ 17<1)).trans dim
  have keep (i : Nat) (e : i<11 ∨ 17<i) : y.index i=x.index i := by
    unfold y jumped
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega),f.same _ e]
  refine ⟨y,(r.seq q₁).mono (by omega),⟨keep,f.field,f.val,f.res⟩,?_,?_,?_,?_⟩
  · cases rev
    · exact h.signed
    exact congrArg (·+2) h.scores
  · cases rev
    · exact h.backup
    exact h.live
  · change m.index 14+m.index 1*1=_
    rw [size,Nat.mul_one]
    cases rev <;> exact congrArg (·+N) h.maps
  cases rev <;> rfl

#print axioms acquireRun
#print axioms presetRun
end PortGauge.Trim.Pack
