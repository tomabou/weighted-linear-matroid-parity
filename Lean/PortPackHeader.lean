import PortPackJoin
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


structure Draft (x : Ctrl F P) (N U T X Y V : Nat) : Prop where
  size : x.index 1=N
  origin : x.index 32=U
  second : x.index 33=U+N
  direct : x.index 24=T
  inverse : x.index 25=T+N
  left : x.index 14=X
  split : x.index 15=Y
  stop : x.index 16=V

def anchors (t : Table) := Reroll.seek t ;;ₚ Reroll.takeWord 3 13 ;;ₚ
  Reroll.takeWord 9 12 ;;ₚ Reroll.locate t ;;ₚ block [.mov 32 12,.mov 33 13]

def measure (t : Table) := block [.lit 35 (header t+11),.lit 31 0] ;;ₚ
  hop 35 1 12 ;;ₚ Reroll.takeWord 0 17 ;;ₚ Reroll.takeWord 4 18 ;;ₚ
  hop 31 17 2 ;;ₚ hop 31 18 2

def headerCmd (t : Table) := anchors t ;;ₚ measure t
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem anchorsRun (sc : Scalars P) (h : Words x (control t u.n) p)
    (dim : x.index 1=physical u.n) (e : p.M=p.U+physical u.n) :
    ∃y,Runs sc u (anchors t) x y (98*physical u.n+38) ∧ Same x y ∧
      Draft y (physical u.n) p.U p.T p.X p.Y p.V := by
  have lo := Reroll.controlFloor t u.n
  obtain ⟨x₀,r₀,f₀,b₀,_⟩:=Reroll.seekRun sc t u dim
  obtain ⟨x₁,r₁,f₁,b₁,m₁,_⟩:=Reroll.takeWordRun sc u 13 3 (by decide) b₀ lo
  obtain ⟨x₂,r₂,f₂,_,m₂,k₂⟩:=Reroll.takeWordRun sc u 12 9 (by decide) b₁ (by omega)
  have l:=Reroll.Same.link f₀ (Reroll.Same.link f₁ f₂)
  have pre : Reroll.Pointers x (control t u.n) p.T p.X p.Y p.V :=
    ⟨h.rows,h.labels,h.colLabels,h.endLabels⟩
  obtain ⟨x₃,r₃,f₃,d,q₁,xx,yy,vv,g,a₁⟩:=Reroll.locateRun sc u
    (pre.move l lo) ((l.same _ (by decide)).trans dim)
  let y := after sc x₃ [.mov 32 12,.mov 33 13]
  have r₄ : Runs sc u (block [.mov 32 12,.mov 33 13]) x₃ y 2 := straight sc u x₃ _
  have f₄ : Same x₃ y := by
    refine ⟨?_,rfl,rfl,rfl⟩
    intro k hk
    unfold y;simp only [after,act];repeat rw [set_ne _ _ (by omega)]
  have f:=l.link (f₃.link f₄)
  refine ⟨y,(r₀.seq (r₁.seq (r₂.seq (r₃.seq r₄)))).mono (by unfold Reroll.seekFee;omega),f,
    ⟨(f.same _ (by decide)).trans dim,?_,?_,d,q₁,xx,yy,vv⟩⟩
  · change x₃.index 12=_
    rw [g,m₂,f₁.same _ (by omega),f₀.same _ (by omega)]
    exact h.queue
  change x₃.index 13=_
  rw [a₁,k₂ 13 (by decide) (by decide),m₁,f₀.same _ (by omega),h.mask,e]

theorem measureRun (sc : Scalars P) (prep : Draft x (physical u.n) U T X Y V)
    (pairs : x.index (archive t u.n+1)=ParityPriceDigits.count u)
    (rank : x.index (archive t u.n+5)=u.m)
    (ev : u.m%2=0) (hn : 0<u.n) (small : span u≤physical u.n) :
    ∃y,Runs sc u (measure t) x y (20*physical u.n+14) ∧ Same x y ∧
      Head y (physical u.n) (span u) U T X Y V := by
  have bot:=archiveMin t hn
  let a:=setI (setI x 35 (header t+11)) 31 0
  have r₀ : Runs sc u (block [.lit 35 (header t+11),.lit 31 0]) x a 2 := straight sc u x _
  have size : a.index 1=physical u.n := prep.size
  let b:=jumped a 35 12 (a.index 1)
  have r₁ : Runs sc u (hop 35 1 12) a b (a.index 1*15+2) :=
    hopRun sc u a _ _ _ (by decide) (by decide) (by decide)
  have k : b.index 35=archive t u.n+1 := by
    change header t+11+a.index 1*12=_
    rw [size,archive,physical]
    omega
  obtain ⟨v,r₂,f₂,kv,m₂,k₂⟩:=Reroll.takeWordRun sc u 17 0 (by decide) k (by omega)
  obtain ⟨w,r₃,f₃,_,m₃,k₃⟩:=Reroll.takeWordRun sc u 18 4 (by decide) kv (by omega)
  let z:=jumped w 31 2 (w.index 17)
  let y:=jumped z 31 2 (z.index 18)
  have r₄ : Runs sc u (hop 31 17 2) w z (w.index 17*5+2) :=
    hopRun sc u w _ _ _ (by decide) (by decide) (by decide)
  have r₅ : Runs sc u (hop 31 18 2) z y (z.index 18*5+2) :=
    hopRun sc u z _ _ _ (by decide) (by decide) (by decide)
  have kb (i : Nat) (aa:i≠11) (bb:i≠31) (cc:i≠35) : b.index i=x.index i := by
    unfold b jumped a;repeat rw [set_ne _ _ (by omega)]
  have kept (i : Nat) (aa:i≠11) (bb:i≠31) (cc:i≠35) (dd:i≠17) (ee:i≠18) :
      y.index i=x.index i := by
    unfold y z jumped
    rw [set_ne _ _ aa,set_ne _ _ bb,set_ne _ _ aa,set_ne _ _ bb,k₃ i cc ee,k₂ i cc dd,kb i aa bb cc]
  have v₁ : w.index 17=ParityPriceDigits.count u := by
    rw [k₃ _ (by decide) (by decide),m₂,kb _ (by omega) (by omega) (by omega)]
    exact pairs
  have v₂ : z.index 18=u.m := by
    change w.index 18=_
    rw [m₃,f₂.same _ (by omega),kb _ (by omega) (by omega) (by omega)]
    exact rank
  have total:=PortController.totalColumns u ev
  unfold grand at total
  have zero : w.index 31=0 := by rw [k₃ _ (by decide) (by decide),k₂ _ (by decide) (by decide)];rfl
  refine ⟨y,(r₀.seq (r₁.seq (r₂.seq (r₃.seq (r₄.seq r₅))))).mono (by omega),
    ⟨fun i h=>kept _ (by omega) (by omega) (by omega) (by omega) (by omega),
    f₃.field.trans f₂.field,f₃.val.trans f₂.val,f₃.res.trans f₂.res⟩,⟨(kept _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans prep.size,
    (kept _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans prep.origin,
    (kept _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans prep.second,
    (kept _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans prep.direct,
    (kept _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans prep.inverse,
    (kept _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans prep.left,
    (kept _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans prep.split,
    (kept _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans prep.stop,?_⟩⟩
  change w.index 31+w.index 17*2+z.index 18*2=_
  omega

#print axioms anchorsRun
#print axioms measureRun
end PortGauge.Trim.Pack
