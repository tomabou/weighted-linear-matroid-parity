import PortAliasRibbon
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! First indexing pass. Classify a raw name while the two ordered
dummy streams are still resident, and locate its three destination
cells by explicitly charged unary steps. -/
namespace PortGauge.Trim.Pack
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags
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


def chosen (n d i : Nat) := if n≤i then d else i
def next (n d i : Nat) := if n≤i then d+2 else d

theorem shift (r : Ribbon n N a d (i::L)) :
    chosen n d i=a.put i ∧ Ribbon n N a (next n d i) L := by
  cases r with
  | base hi _ e p => simp only [chosen,next,if_neg (Nat.not_le.mpr hi),e,p,and_self]
  | link hi _ e _ p => simp only [chosen,next,if_pos hi,e,p,and_self]

def keep (k : Nat) :=
  k≠11 ∧ k≠12 ∧ k≠13 ∧ k≠17 ∧ k≠18 ∧ k≠19 ∧ k≠27 ∧ k≠29

structure Quiet (x y : Ctrl F P) : Prop where
  field : y.field=x.field
  value : y.value=x.value
  result : y.result=x.result

theorem Quiet.link (f : Quiet x y) (g : Quiet y z) : Quiet x z :=
  ⟨g.field.trans f.field,g.value.trans f.value,g.result.trans f.result⟩

def label := block [.get 12 27] ;;ₚ fork (.le 31 12)
  (block [.mov 13 29,.inc 29,.inc 29]) (block [.mov 13 12])

structure Pending (x : Ctrl F P) (N n T U X Y d : Nat) : Prop where
  threshold : x.index 31=n
  direct : x.index 24=T
  inverse : x.index 25=T+N
  target : x.index 23=U
  current : x.index 27=X
  last : x.index 28=Y
  fresh : x.index 29=d

structure RawPick (x y : Ctrl F P) (n d i : Nat) : Prop extends Quiet x y where
  same : ∀k,k≠12→k≠13→k≠29→y.index k=x.index k
  old : y.index 12=i
  now : y.index 13=chosen n d i
  fresh : y.index 29=next n d i

def seek := label ;;ₚ Yard.runUp 17 24 12 1 ;;ₚ Yard.runUp 18 25 13 1 ;;ₚ Yard.runUp 19 23 13 1

structure Located (x y : Ctrl F P) (U T N X i j b : Nat) : Prop extends Quiet x y where
  same : ∀k,keep k→y.index k=x.index k
  old : y.index 12=i
  now : y.index 13=j
  direct : y.index 17=T+i
  back : y.index 18=T+N+j
  mapped : y.index 19=U+j
  cur : y.index 27=X
  fresh : y.index 29=b

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem labelRun (sc : Scalars P) (u : Input F P) (h : Pending x N n T U X Y d)
    (raw : x.index X=i) :
    ∃y,Runs sc u label x y 6 ∧ RawPick x y n d i := by
  let m := setI x 12 i
  have p : Runs sc u (block [.get 12 27]) x m 1 := by
    have r := straight sc u x [.get 12 27]
    simp only [after,act,h.current,raw] at r
    exact r
  have test₀ : test m (.le 31 12) ↔ n≤i := by simp [test,m,setI,put,h.threshold]
  by_cases ok : n≤i
  · let y:=after sc m [.mov 13 29,.inc 29,.inc 29]
    refine ⟨y,(p.seq (Runs.yes (test₀.mpr ok) (straight sc u m [.mov 13 29,.inc 29,.inc 29])
      (block [.mov 13 12]))).mono (by decide),⟨⟨rfl,rfl,rfl⟩,?_,rfl,?_,?_⟩⟩
    · intro k a b c;simp [y,m,after,act,setI,put,a,b,c]
    · exact h.fresh.trans (if_pos ok).symm
    change x.index 29+2=_
    rw [h.fresh,next,if_pos ok]
  let y:=setI m 13 i
  refine ⟨y,(p.seq (Runs.no (fun t=>ok (test₀.mp t)) (straight sc u m [.mov 13 12])
    (block [.mov 13 29,.inc 29,.inc 29]))).mono (by decide),⟨⟨rfl,rfl,rfl⟩,?_,rfl,?_,?_⟩⟩
  · intro k a b _;simp [y,m,setI,put,a,b]
  · exact (if_neg ok).symm
  exact h.fresh.trans (if_neg ok).symm

#print axioms labelRun
end PortGauge.Trim.Pack
