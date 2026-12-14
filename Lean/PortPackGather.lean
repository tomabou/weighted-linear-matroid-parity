import PortPackStart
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


variable {f f' : Nat→Bool} {path : Nat→Nat}
def fetch := block [.get 43 37,.get 44 43] ;;ₚ Deck.output
def gather := loop (.le 1 39) fetch

structure Gather (x : Ctrl F P) (U R N : Nat) (f : Nat→Bool) : Prop where
  lo : 49≤U
  apart : U+N≤R
  dim : x.index 1=N
  src : x.index 37=U
  dst : x.index 38=R
  count : x.index 39=0
  gap : ∀i,i<N→x.index (U+i)=40 ∨ (49≤x.index (U+i) ∧ x.index (U+i)<R)
  data : ∀i,i<N→x.index (x.index (U+i))=(f i).toNat

structure Reading (x y : Ctrl F P) (U R N : Nat) (f : Nat→Bool) (n : Nat) : Prop
    extends Deck.Copy R N U f false x y n where
  literal : y.index 40=x.index 40

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem fetchRun (sc : Scalars P) (u : Input F P) (h : Gather x U R N f)
    (hi : i<N) (r : Reading x y U R N f i) :
    ∃z,Runs sc u fetch y z 6 ∧ Reading x z U R N f (i+1) := by
  have a:=h.lo;have b:=h.apart
  have read : y.index (y.index 37)=x.index (U+i) := by
    rw [r.src,r.patch.keep _ (by omega) (by omega)]
  have safe:=h.gap i hi
  have e : y.index (x.index (U+i))=(f i).toNat := by
    rw [←h.data i hi]
    rcases safe with s|s
    · rw [s,r.literal]
    exact r.patch.keep _ (by omega) (by omega)
  let m:=setI (setI y 43 (x.index (U+i))) 44 (f i).toNat
  have l : Runs sc u (block [.get 43 37,.get 44 43]) y m 2 := by
    have z:=straight sc u y [.get 43 37,.get 44 43]
    simp only [after,act,read,set_eq,set_ne _ _ (show x.index (U+i)≠43 by omega),e] at z
    exact z
  let z:=after sc m [.save 38 44,.inc 37,.inc 38,.inc 39]
  have p : Runs sc u Deck.output m z 4 := straight sc u m _
  have dst : m.index 38=R+i := r.dst
  have same (k:Nat) (low:k<37 ∨ k=40 ∨ 44<k) (ne:k≠R+i) : z.index k=y.index k := by
    simp only [z,after,act,dst];unfold m;repeat rw [set_ne _ _ (by omega)]
  refine ⟨z,l.seq p,⟨⟨⟨fun _ k v=>(same _ (by omega) (by omega)).trans (r.patch.keep _ k v),
    r.patch.mem,r.patch.value,r.patch.result⟩,?_,?_,?_,?_⟩,(same _ (by omega) (by omega)).trans r.literal⟩⟩
  · have src : m.index 37=U+i:=r.src
    simp [z,after,act,setI,put,dst,src,show 37≠R+i by omega];omega
  · simp [z,after,act,setI,put,dst,show 38≠R+i by omega];omega
  · have count : m.index 39=i:=r.count
    simp [z,after,act,setI,put,dst,count,show 39≠R+i by omega]
  intro j hj
  by_cases n : j=i
  · subst j
    have bit : m.index 44=(f i).toNat:=rfl
    simp [z,after,act,setI,put,dst,bit,show R+i≠39 by omega,show R+i≠38 by omega,
      show R+i≠37 by omega,StencilGaugeLane.flags]
  exact (same _ (by omega) (by omega)).trans (r.data j (by omega))

theorem gatherRun (sc : Scalars P) (u : Input F P) (h : Gather x U R N f) :
    ∃y,Runs sc u gather x y (N*8+1) ∧ Reading x y U R N f N := by
  have lo:=h.lo;have gap:=h.apart
  have dim {y : Ctrl F P} {i : Nat} (p : Reading x y U R N f i) : y.index 1=N :=
    (p.patch.keep _ (by decide) (by omega)).trans h.dim
  apply iterate (n:=N) (k:=6) (d:=.le 1 39) (body:=fetch) (fun i y=>Reading x y U R N f i)
  · exact ⟨⟨Deck.Patch.refl _,h.src,h.dst,h.count,fun _ m=>False.elim (by omega)⟩,rfl⟩
  · intro i hi y b
    exact ⟨by rw [test,dim b,b.count];omega,fetchRun sc u h hi b⟩
  intro y e
  rw [test,dim e,e.count];omega

#print axioms gatherRun
end PortGauge.Trim.Pack
