import PortPackRegister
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

def stride := block [.inc 31,.inc 32,.inc 32,.inc 32,.inc 32,.inc 32,.inc 32,.inc 32]
def tally := loop (.le 26 32) stride
structure Tally (x y : Ctrl F P) (J n : Nat) : Prop extends Quiet x y where
  keep : ∀j,j≠31→j≠32→y.index j=x.index j
  size : y.index 31=n
  scan : y.index 32=J+7*n

theorem Tally.row (t₀ : Tally x y J n) (row : Row x N U M T J D E 0) : Row y N U M T J D E n :=
  ⟨(t₀.keep _ (by decide) (by decide)).trans row.dim,
   (t₀.keep _ (by decide) (by decide)).trans row.now,
   (t₀.keep _ (by decide) (by decide)).trans row.old,
   (t₀.keep _ (by decide) (by decide)).trans row.last,
   (t₀.keep _ (by decide) (by decide)).trans row.turn,
   (t₀.keep _ (by decide) (by decide)).trans row.zero,
   (t₀.keep _ (by decide) (by decide)).trans row.table,
   (t₀.keep _ (by decide) (by decide)).trans row.tmp,t₀.size⟩

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem tallyRun (sc : Scalars P) (u : Input F P)
    (start : x.index 32=J) (zero : x.index 31=0) (last : x.index 26=J+7*n) :
    ∃y,Runs sc u tally x y (n*10+1) ∧ Tally x y J n := by
  have dim {y : Ctrl F P} {i : Nat} (c : Tally x y J i) : y.index 26=J+7*n :=
    (c.keep _ (by decide) (by decide)).trans last
  apply iterate (n:=n) (k:=8) (d:=.le 26 32) (body:=stride)
    (fun i y=>Tally x y J i)
  · exact ⟨⟨rfl,rfl,rfl⟩,fun _ _ _=>rfl,zero,start⟩
  · intro i hi y c
    let z:=after sc y [.inc 31,.inc 32,.inc 32,.inc 32,.inc 32,.inc 32,.inc 32,.inc 32]
    have r : Runs sc u stride y z 8:=straight sc u y _
    refine ⟨by rw [test,dim c,c.scan];omega,z,r,⟨⟨c.field,c.value,c.result⟩,?_,?_,?_⟩⟩
    · intro k m l
      unfold z;simp only [after,act,set_ne _ _ m,set_ne _ _ l]
      exact c.keep _ m l
    · exact congrArg (·+1) c.size
    change y.index 32+7=_
    rw [c.scan];omega
  intro y c
  rw [test,dim c,c.scan];omega

def guide (t : Table) := prepare t ;;ₚ tally ;;ₚ addresses
def guideFee (N n : Nat) := N*(4*N+12)+55*N+n*10+33

structure Guided (x y : Ctrl F P) (N n : Nat) (p : Region) (a : Alias) (L : List Nat) : Prop
    extends Quiet x y where
  keep : ∀k,exempt k→(k<p.U ∨ p.U+N≤k)→y.index k=x.index k
  pointers : Row y N p.U p.M p.T p.B (p.X+N) p.E n
  recorded : Keeper y N p.U p.M p.T a L

theorem guideRun (sc : Scalars P)
    (hdr : Words x (control t u.n) p) (dim : x.index 1=physical u.n)
    (lo : 49≤p.U) (sep : p.U+physical u.n≤p.T)
    (endAt : p.E=p.B+7*n)
    (s : Mappings x (physical u.n) p.T a L) (bound : ∀i∈L,i<physical u.n) :
    ∃y,Runs sc u (guide t) x y (guideFee (physical u.n) n) ∧
       Guided x y (physical u.n) n p a L := by
  obtain ⟨z,pre,f₀,d⟩:=prepareRun sc hdr dim
  obtain ⟨v,m,f₁⟩:=tallyRun sc u d.base d.slot.count (d.slot.last.trans endAt)
  have keys:=f₁.row d.slot
  have kept (i : Nat) (hi : exempt i) : v.index i=x.index i :=
    (f₁.keep _ (by unfold exempt at hi;omega) (by unfold exempt at hi;omega)).trans (f₀.same _ hi)
  obtain ⟨y,g,k⟩:=addressesRun sc u keys.dim keys.tmp lo sep
    ((f₁.keep _ (by decide) (by decide)).trans d.old)
    ((f₁.keep _ (by decide) (by decide)).trans d.start)
    ((f₁.keep _ (by decide) (by decide)).trans d.zero)
    (fun i hi=>(kept _ (.inr (by omega))).trans (s.back _ hi)) bound
  have same (i : Nat) (hi : exempt i) (free : i<p.U ∨ p.U+physical u.n≤i) :
      y.index i=x.index i :=
    (k.keep _ (by unfold fixed;unfold exempt at hi;omega) free).trans (kept i hi)
  refine ⟨y,(pre.seq (m.seq g)).mono (by unfold guideFee;omega),
    ⟨⟨k.field.trans (f₁.field.trans f₀.field),k.value.trans (f₁.value.trans f₀.val),
       k.result.trans (f₁.result.trans f₀.res)⟩,same,
      keys.move ?_,⟨k.seen,fun i hi=>(same _ (.inr (by omega)) (by omega)).trans
        (s.direct i hi),bound⟩⟩⟩
  intro i hi
  exact k.keep _ (by unfold fixed;omega) (by omega)

#print axioms tallyRun
#print axioms guideRun
end PortGauge.Trim.Pack
