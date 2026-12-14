import PortPackAddress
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

structure Row (x : Ctrl F P) (N U M T J D E n : Nat) : Prop where
  dim : x.index 1=N
  now : x.index 23=J
  old : x.index 24=D
  last : x.index 26=E
  turn : x.index 27=T
  zero : x.index 28=0
  table : x.index 29=U
  tmp : x.index 30=M
  count : x.index 31=n

theorem Row.move (r : Row x N U M T J D E n)
    (hold : ∀i,i<11 ∨ 22≤i ∧ i≤31→y.index i=x.index i) :
    Row y N U M T J D E n :=
  ⟨(hold _ (by decide)).trans r.dim,
   (hold _ (by decide)).trans r.now,
   (hold _ (by decide)).trans r.old,
   (hold _ (by decide)).trans r.last,
   (hold _ (by decide)).trans r.turn,
   (hold _ (by decide)).trans r.zero,
   (hold _ (by decide)).trans r.table,
   (hold _ (by decide)).trans r.tmp,
   (hold _ (by decide)).trans r.count⟩

def inkStart := block [.get 12 23,.inc 24,.get 13 24,.inc 24,
  .inc 23,.inc 23,.inc 23,.get 25 23,.inc 23,.dec 31]

def inkRead := inkStart ;;ₚ Yard.runUp 14 27 12 1 ;;ₚ Yard.runUp 15 27 13 1

structure Note (x y : Ctrl F P) (N U M T J D E n R i j : Nat) : Prop extends Quiet x y where
  row : Row y N U M T (J+4) (D+2) E n
  ptr : y.index 25=R
  tip : y.index 14=T+i
  bud : y.index 15=T+j
  kept : ∀l,exempt l→y.index l=x.index l

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem inkReadRun (sc : Scalars P) (u : Input F P)
    (r : Row x N U M T J D E (n+1)) (lo : 49≤J) (l₀ : 49≤D)
    (first : x.index J=i) (snd : x.index (D+1)=j) (ptr : x.index (J+3)=R)
    (ii : i<N) (jj : j<N) :
    ∃y,Runs sc u inkRead x y (8*N+16) ∧ Note x y N U M T J D E n R i j := by
  let m:=after sc x [.get 12 23,.inc 24,.get 13 24,.inc 24,
    .inc 23,.inc 23,.inc 23,.get 25 23,.inc 23,.dec 31]
  have p : Runs sc u inkStart x m 10 := straight sc u x _
  have left : m.index 12=i := by
    change x.index (x.index 23)=_
    rw [r.now,first]
  have right : m.index 13=j := by
    change (setI (setI x 12 (x.index (x.index 23))) 24 (x.index 24+1)).index (x.index 24+1)=_
    rw [r.old,set_ne _ _ (by omega),set_ne _ _ (by omega),snd]
  have path : m.index 25=R := by
    unfold m;simp only [after,act,set_ne _ _ (show 23≠24 by decide),
      set_ne _ _ (show 23≠13 by decide),set_ne _ _ (show 23≠12 by decide),
      set_ne _ _ (show 25≠31 by decide),set_ne _ _ (show 25≠23 by decide),set_eq,r.now]
    repeat rw [set_ne _ _ (by omega)]
    exact ptr
  have old : Row m N U M T (J+4) (D+2) E n :=
    ⟨r.dim,congrArg (·+4) r.now,congrArg (·+2) r.old,r.last,r.turn,r.zero,r.table,r.tmp,
      show x.index 31-1=n by rw [r.count];omega⟩
  have kept (l : Nat) (e : exempt l) : m.index l=x.index l := by
    unfold exempt at e
    unfold m;simp only [after,act];repeat rw [set_ne _ _ (by omega)]
  obtain ⟨v,q₁,f⟩:=Yard.runUpRun sc u m 14 27 12 1 (by decide) (by unfold Yard.guard;decide) (by decide) (by decide)
  obtain ⟨y,q₂,g₁⟩:=Yard.runUpRun sc u v 15 27 13 1 (by decide) (by unfold Yard.guard;decide) (by decide) (by decide)
  have same (l : Nat) (e:l≠11) (d:l≠14) (a:l≠15) : y.index l=m.index l :=
    (g₁.kept _ e a).trans (f.kept _ e d)
  have e:=(f.kept 13 (by decide) (by decide)).trans right
  refine ⟨y,(p.seq (q₁.seq q₂)).mono (by omega),
    ⟨⟨g₁.field.trans f.field,g₁.val.trans f.val,g₁.res.trans f.res⟩,
      old.move (fun _ v=>same _ (by omega) (by omega) (by omega)),
      (same _ (by decide) (by decide) (by decide)).trans path,?_,?_,?_⟩⟩
  · rw [g₁.kept _ (by decide) (by decide),f.out,old.turn,left,Nat.mul_one]
  · rw [g₁.out,f.kept _ (by decide) (by decide),old.turn,e,Nat.mul_one]
  intro l z
  exact (same l (by unfold exempt at z;omega) (by unfold exempt at z;omega)
    (by unfold exempt at z;omega)).trans (kept l z)

#print axioms inkReadRun
end PortGauge.Trim.Pack
