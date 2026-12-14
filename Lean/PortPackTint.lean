import PortPackPrepare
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

def addOne (l : Nat) := block [.save 23 l,.inc 23]
def tint := block [.get 12 14,.get 13 15] ;;ₚ addOne 31 ;;ₚ addOne 12 ;;ₚ addOne 13

structure Dot (x y : Ctrl F P) (J k : Nat) : Prop extends Quiet x y where
  keep : ∀i,i≠23→i≠J→y.index i=x.index i
  point : y.index J=k
  pen : y.index 23=J+1

theorem Dot.step (h : Dot x y J k) (r : Row x N U M T J D E n)
    (lo : 49≤J) : Row y N U M T (J+1) D E n :=
  ⟨(h.keep _ (by omega) (by omega)).trans r.dim,h.pen,
   (h.keep _ (by omega) (by omega)).trans r.old,
   (h.keep _ (by omega) (by omega)).trans r.last,
   (h.keep _ (by omega) (by omega)).trans r.turn,
   (h.keep _ (by omega) (by omega)).trans r.zero,
   (h.keep _ (by omega) (by omega)).trans r.table,
   (h.keep _ (by omega) (by omega)).trans r.tmp,
   (h.keep _ (by omega) (by omega)).trans r.count⟩

structure Stain (x y : Ctrl F P) (N U M T J D E n R i j : Nat) : Prop extends Quiet x y where
  row : Row y N U M T (J+7) (D+2) E n
  ptr : y.index 25=R
  key : y.index (J+4)=n
  tip : y.index (J+5)=i
  bud : y.index (J+6)=j
  keep : ∀l,exempt l→(l<J+4 ∨ J+7≤l)→y.index l=x.index l

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem addOneRun (sc : Scalars P) (u : Input F P) (cur : x.index 23=J) (data : x.index l=k)
    (lo : 49≤J) : ∃y,Runs sc u (addOne l) x y 2 ∧ Dot x y J k := by
  let y:=setI (setI x J k) 23 (J+1)
  have run : Runs sc u (addOne l) x y 2 := by
    have a:=straight sc u x [.save 23 l,.inc 23]
    simp only [after,act,cur,data,set_ne _ _ (show 23≠J by omega)] at a
    exact a
  refine ⟨y,run,⟨⟨rfl,rfl,rfl⟩,?_,?_,rfl⟩⟩
  · intro i a b
    unfold y;rw [set_ne _ _ a,set_ne _ _ b]
  unfold y;rw [set_ne _ _ (by omega),set_eq]

theorem tintRun (sc : Scalars P) (u : Input F P) (pre : Note x y N U M T J D E n R i j)
    (lo : 49≤J) (b₀ : 49≤T) (left : x.index (T+i)=l) (right : x.index (T+j)=m) :
    ∃z,Runs sc u tint y z 8 ∧ Stain x z N U M T J D E n R l m := by
  let a₁:=setI (setI y 12 l) 13 m
  have g₁ : Runs sc u (block [.get 12 14,.get 13 15]) y a₁ 2 := by
    have e:=straight sc u y [.get 12 14,.get 13 15]
    simp only [after,act,pre.tip,set_ne _ _ (show 15≠12 by decide),pre.bud,
      set_ne _ _ (show T+j≠12 by omega),pre.kept _ (.inr (show 35<T+i by omega)),
      pre.kept _ (.inr (show 35<T+j by omega)),left,right] at e
    exact e
  have n₁ : Row a₁ N U M T (J+4) (D+2) E n :=
    pre.row.move (by intro k hk;unfold a₁;rw [set_ne _ _ (by omega),set_ne _ _ (by omega)])
  obtain ⟨a₂,g₂,p₂⟩:=addOneRun sc u n₁.now n₁.count (by omega)
  have n₂:=p₂.step n₁ (by omega)
  have l₂ : a₂.index 12=l := p₂.keep _ (by omega) (by omega)
  obtain ⟨a₃,g₃,p₃⟩:=addOneRun sc u n₂.now l₂ (by omega)
  have n₃:=p₃.step n₂ (by omega)
  have m₃ : a₃.index 13=m :=
    (p₃.keep _ (by omega) (by omega)).trans (p₂.keep _ (by omega) (by omega))
  obtain ⟨a₄,g₄,p₄⟩:=addOneRun sc u n₃.now m₃ (by omega)
  have n₄:=p₄.step n₃ (by omega)
  have v:=p₂.toQuiet.link (p₃.toQuiet.link p₄.toQuiet)
  refine ⟨a₄,g₁.seq (g₂.seq (g₃.seq g₄)),⟨⟨v.field.trans pre.field,v.value.trans pre.value,
    v.result.trans pre.result⟩,n₄,?_,?_,?_,p₄.point,?_⟩⟩
  · rw [p₄.keep _ (by omega) (by omega),p₃.keep _ (by omega) (by omega),p₂.keep _ (by omega) (by omega)]
    exact pre.ptr
  · exact (p₄.keep _ (by omega) (by omega)).trans ((p₃.keep _ (by omega) (by omega)).trans p₂.point)
  · exact (p₄.keep _ (by omega) (by omega)).trans p₃.point
  intro k hk sk
  have d:=pre.kept _ hk
  unfold exempt at hk
  rw [p₄.keep _ (by omega) (by omega),p₃.keep _ (by omega) (by omega),p₂.keep _ (by omega) (by omega)]
  unfold a₁
  rw [set_ne _ _ (by omega),set_ne _ _ (by omega),d]

#print axioms tintRun
end PortGauge.Trim.Pack
