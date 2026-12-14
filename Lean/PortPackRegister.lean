import PortPackStencil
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

def registers (t : Table) := Reroll.seek t ;;ₚ Reroll.takeWord 1 26 ;;ₚ Reroll.takeWord 1 23 ;;ₚ Reroll.takeWord 1 30 ;;ₚ Reroll.takeWord 1 27 ;;ₚ Reroll.takeWord 3 24 ;;ₚ Reroll.takeWord 5 29

def wake := block [.mov 16 27,.mov 17 29,.lit 18 0,.lit 28 0,.lit 31 0,.mov 32 23]
def prepare (t : Table) := registers t ;;ₚ wake ;;ₚ hop 16 1 1 ;;ₚ hop 24 1 1

structure Params (x : Ctrl F P) (p : Region) : Prop where
  stop : x.index 26=p.E
  main : x.index 23=p.B
  mask : x.index 30=p.M
  maps : x.index 27=p.T
  base : x.index 24=p.X
  list : x.index 29=p.U

structure Setup (y : Ctrl F P) (p : Region) (N : Nat) : Prop where
  slot : Row y N p.U p.M p.T p.B (p.X+N) p.E 0
  old : y.index 16=p.T+N
  start : y.index 17=p.U
  zero : y.index 18=0
  base : y.index 32=p.B
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem registersRun (sc : Scalars P) (h : Words x (control t u.n) p)
    (dim : x.index 1=physical u.n) :
    ∃y,Runs sc u (registers t) x y (47*physical u.n+21) ∧ Same x y ∧ Params y p := by
  have lo:=Reroll.controlFloor t u.n
  obtain ⟨m0,r0,f0,c0,_⟩:=Reroll.seekRun sc t u dim
  obtain ⟨m1,r1,f1,c1,p1,k1⟩:=Reroll.takeWordRun sc u 26 1 (by decide) c0 (by omega)
  obtain ⟨m2,r2,f2,c2,p2,k2⟩:=Reroll.takeWordRun sc u 23 1 (by decide) c1 (by omega)
  obtain ⟨m3,r3,f3,c3,p3,k3⟩:=Reroll.takeWordRun sc u 30 1 (by decide) c2 (by omega)
  obtain ⟨m4,r4,f4,c4,p4,k4⟩:=Reroll.takeWordRun sc u 27 1 (by decide) c3 (by omega)
  obtain ⟨m5,r5,f5,c5,p5,k5⟩:=Reroll.takeWordRun sc u 24 3 (by decide) c4 (by omega)
  obtain ⟨m6,r6,f6,_,p6,k6⟩:=Reroll.takeWordRun sc u 29 5 (by decide) c5 (by omega)
  refine ⟨m6,(r0.seq (r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6))))))).mono (by unfold Reroll.seekFee;omega),Reroll.Same.link f0 (Reroll.Same.link f1 (Reroll.Same.link f2 (Reroll.Same.link f3 (Reroll.Same.link f4 (Reroll.Same.link f5 (f6)))))),⟨?_,?_,?_,?_,?_,?_⟩⟩
  · rw [k6 26 (by decide) (by decide),k5 26 (by decide) (by decide),k4 26 (by decide) (by decide),k3 26 (by decide) (by decide),k2 26 (by decide) (by decide),p1,f0.same _ (by omega)]
    exact h.stop
  · rw [k6 23 (by decide) (by decide),k5 23 (by decide) (by decide),k4 23 (by decide) (by decide),k3 23 (by decide) (by decide),p2,f1.same _ (by omega),f0.same _ (by omega)]
    exact h.old
  · rw [k6 30 (by decide) (by decide),k5 30 (by decide) (by decide),k4 30 (by decide) (by decide),p3,f2.same _ (by omega),f1.same _ (by omega),f0.same _ (by omega)]
    exact h.mask
  · rw [k6 27 (by decide) (by decide),k5 27 (by decide) (by decide),p4,f3.same _ (by omega),f2.same _ (by omega),f1.same _ (by omega),f0.same _ (by omega)]
    exact h.rows
  · rw [k6 24 (by decide) (by decide),p5,f4.same _ (by omega),f3.same _ (by omega),f2.same _ (by omega),f1.same _ (by omega),f0.same _ (by omega)]
    exact h.labels
  · rw [p6,f5.same _ (by omega),f4.same _ (by omega),f3.same _ (by omega),f2.same _ (by omega),f1.same _ (by omega),f0.same _ (by omega)]
    exact h.queue

theorem prepareRun (sc : Scalars P) (h : Words x (control t u.n) p)
    (dim : x.index 1=physical u.n) :
    ∃y,Runs sc u (prepare t) x y (55*physical u.n+31) ∧ Same x y ∧ Setup y p (physical u.n) := by
  obtain ⟨m,r,f,e⟩:=registersRun sc h dim
  let v:=after sc m [.mov 16 27,.mov 17 29,.lit 18 0,.lit 28 0,.lit 31 0,.mov 32 23]
  have q₁ : Runs sc u wake m v 6 := straight sc u m _
  let z:=jumped v 16 1 (v.index 1)
  let y:=jumped z 24 1 (z.index 1)
  have q₂ : Runs sc u (hop 16 1 1) v z (v.index 1*4+2) :=
    hopRun sc u v _ _ _ (by decide) (by decide) (by decide)
  have q₃ : Runs sc u (hop 24 1 1) z y (z.index 1*4+2) :=
    hopRun sc u z _ _ _ (by decide) (by decide) (by decide)
  have d₁ : v.index 1=physical u.n := (f.same _ (by decide)).trans dim
  have d₂ : z.index 1=physical u.n := d₁
  have g : Same m y := by
    refine ⟨?_,rfl,rfl,rfl⟩
    intro k hk
    unfold y z jumped v
    simp only [after,act]
    repeat rw [set_ne _ _ (by omega)]
  refine ⟨y,(r.seq (q₁.seq (q₂.seq q₃))).mono (by omega),f.link g,
    ⟨⟨d₂,e.main,?_,e.stop,e.maps,rfl,e.list,e.mask,rfl⟩,?_,e.list,rfl,e.main⟩⟩
  · change m.index 24+z.index 1*1=_
    rw [e.base,d₂,Nat.mul_one]
  change m.index 27+v.index 1*1=_
  rw [e.maps,d₁,Nat.mul_one]

#print axioms registersRun
#print axioms prepareRun
end PortGauge.Trim.Pack
