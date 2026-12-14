import PortPackPrime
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


theorem Head.sweep {b : Alias} (a : Head x N n U T X Y V)
    (h : Mapped x y M T N W b L) (p : Place N M T W) :
    Head y N n U T X Y V :=
  ⟨(h.low p _ (by unfold keep;decide) (by decide)).trans a.size,
   (h.low p _ (by unfold keep;decide) (by decide)).trans a.origin,
   (h.low p _ (by unfold keep;decide) (by decide)).trans a.second,
   (h.low p _ (by unfold keep;decide) (by decide)).trans a.direct,
   (h.low p _ (by unfold keep;decide) (by decide)).trans a.inverse,
   (h.low p _ (by unfold keep;decide) (by decide)).trans a.left,
   (h.low p _ (by unfold keep;decide) (by decide)).trans a.split,
   (h.low p _ (by unfold keep;decide) (by decide)).trans a.endAt,
   (h.low p _ (by unfold keep;decide) (by decide)).trans a.real⟩

theorem Filled.move (f : Filled x N U T) (lo : 49≤U) (lt : 49≤T)
    (same : ∀i,49≤i→y.index i=x.index i) : Filled y N U T :=
  ⟨fun i hi=>(same _ (by omega)).trans (f.first _ hi),
   fun i hi=>(same _ (by omega)).trans (f.last _ hi),
   fun i hi=>(same _ (by omega)).trans (f.direct _ hi),
   fun i hi=>(same _ (by omega)).trans (f.back _ hi)⟩

theorem rawJoin : Raw x X (rs++cs) ↔ Raw x X rs ∧ Raw x (X+rs.length) cs := by
  induction rs generalizing X with
  | nil => simp [Raw]
  | cons i rs ih =>
    rw [List.cons_append,Raw,Raw,ih,List.length_cons,show X+(rs.length+1)=X+1+rs.length by omega]
    exact and_assoc.symm

structure Joint (x y : Ctrl F P) (N U T X : Nat) (a : Alias) (rs cs : List Nat) : Prop
    extends Quiet x y,DoubleMap y N U T a rs cs where
  raw : Raw y X ((rs++cs).map a.put)
  same : ∀i,exempt i→(i<U ∨ U+2*N≤i)→(i<T ∨ T+2*N≤i)→
    (i<X ∨ X+(rs++cs).length≤i)→y.index i=x.index i

def awaken := block [.mov 23 32,.mov 27 14,.mov 28 15,.mov 29 31]
def turn := block [.mov 23 33,.mov 27 15,.mov 28 16,.mov 29 31,.inc 29]
def join := awaken ;;ₚ sweep ;;ₚ turn ;;ₚ sweep
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem joinRun (sc : Scalars P) (u : Input F P)
    (h : Head x N n U T X (X+rs.length) (X+rs.length+cs.length))
    (lo : 49≤U) (band : U+2*N≤T) (gap : T+2*N≤X)
    (filled : Filled x N U T) (data : Raw x X (rs++cs))
    (r : Ribbon n N a n rs) (c : Ribbon n N a (n+1) cs)
    (nd : (rs++cs).Nodup) :
    ∃y,Runs sc u join x y (bill N rs.length+bill N cs.length+9) ∧ Joint x y N U T X a rs cs ∧
      y.index 32=U ∧ y.index 33=U+N := by
  let m:=after sc x [.mov 23 32,.mov 27 14,.mov 28 15,.mov 29 31]
  have am : Runs sc u awaken x m 4 := straight sc u x _
  have me (k : Nat) (e : exempt k) : m.index k=x.index k := by
    unfold exempt at e
    unfold m;simp only [after,act];repeat rw [set_ne _ _ (by omega)]
  have start : Pending m N n T U X (X+rs.length) n :=
    ⟨h.real,h.direct,h.inverse,h.origin,h.left,h.split,h.real⟩
  have prior : Head m N n U T X (X+rs.length) (X+rs.length+cs.length) :=
    ⟨h.size,h.origin,h.second,h.direct,h.inverse,h.left,h.split,h.endAt,h.real⟩
  have pp : Place N U T X := ⟨lo,by omega,gap⟩
  have qq : Place N (U+N) T (X+rs.length) := ⟨by omega,by omega,by omega⟩
  obtain ⟨p,q⟩:=rawJoin.mp data
  obtain ⟨ndr,ndc,_⟩:=List.nodup_append.mp nd
  obtain ⟨v,run,a₁⟩:=sweepRun sc u start pp r ndr
    (rawMove p (fun k hk _=>me _ (.inr (by omega))))
  have dv:=prior.sweep a₁ pp
  let z:=after sc v [.mov 23 33,.mov 27 15,.mov 28 16,.mov 29 31,.inc 29]
  have az : Runs sc u turn v z 5 := straight sc u v _
  have ze (k : Nat) (e : exempt k) : z.index k=v.index k := by
    unfold exempt at e
    unfold z;simp only [after,act];repeat rw [set_ne _ _ (by omega)]
  have second : Pending z N n T (U+N) (X+rs.length) (X+rs.length+cs.length) (n+1) :=
    ⟨dv.real,dv.direct,dv.inverse,dv.second,dv.split,dv.endAt,congrArg (·+1) dv.real⟩
  have rb : ∀i∈rs,i<N ∧ a.put i<N := fun _ h=>r.bounds h
  have cb : ∀i∈cs,i<N ∧ a.put i<N := fun _ h=>c.bounds h
  have tail : Raw z (X+rs.length) cs := by
    apply rawMove q
    intro k hk _
    rw [ze _ (.inr (by omega)),a₁.mem pp rb k hk,me _ (.inr (by omega))]
  obtain ⟨y,last,a₂⟩:=sweepRun sc u second qq c ndc tail
  have yz : y.index 32=U ∧ y.index 33=U+N :=
    ⟨(a₂.low qq _ (by unfold keep;decide) (by decide)).trans dv.origin,
     (a₂.low qq _ (by unfold keep;decide) (by decide)).trans dv.second⟩
  have maps := doubleMap (p:=⟨by omega,by omega,gap⟩) lo
    (filled.move lo (by omega) (fun _ h=>me _ (.inr (by omega))))
    a₁ (fun _ h=>ze _ (.inr (by omega))) a₂ rb cb
  refine ⟨y,(am.seq (run.seq (az.seq last))).mono (by omega),
    ⟨⟨a₂.field.trans a₁.field,a₂.value.trans a₁.value,a₂.result.trans a₁.result⟩,maps,?_,?_⟩,yz⟩
  · rw [List.map_append,rawJoin,List.length_map]
    refine ⟨rawMove a₁.raw ?_,a₂.raw⟩
    intro k hk hi
    rw [List.length_map] at hi
    rw [a₂.edge cb _ (high (by omega)) (by omega) (by omega) (by omega),ze _ (.inr (by omega))]
  intro i hi b d l
  rw [List.length_append] at l
  have safe : keep i := by unfold keep;unfold exempt at hi;omega
  rw [a₂.edge cb _ safe (by omega) d (by omega),ze _ hi,a₁.edge rb _ safe (by omega) d (by omega),me _ hi]

#print axioms joinRun
end PortGauge.Trim.Pack
