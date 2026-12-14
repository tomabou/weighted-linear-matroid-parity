import PortPackAcquire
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

def unitFee (N : Nat) := 4*N+8+(N*(7*N+19)+1)
def quote (t : Table) := acquire t ;;ₚ settle false ;;ₚ settle true
def quoteFee (N : Nat) := 150*N*N

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

structure Quotes (x y : Ctrl F P) (p : Region) (N : Nat) (a : Alias) (L : List Nat) : Prop where
  keep : ∀i,exempt i→y.index i=x.index i
  field : y.field=x.field
  value : ∀i,(i<p.U ∨ p.U+2*N≤i)→(i<p.old ∨ p.old+2*N≤i)→y.value i=x.value i
  result : y.result=x.result
  signed : ∀i,i<N→a.get i∈L→PortDeadlineMerge.key y (ptr p.old i)=Cache.raw x p.D (a.get i)
  shown : ∀i,i<N→a.get i∈L→PortDeadlineMerge.key y (ptr p.U i)= -Deck.value x (Cache.lower p.S (a.get i))

theorem settleRun (sc : Scalars P) (u : Input F P) (rev : Bool) (h : Billhead x p)
    (dim : x.index 1=N) (sep : deliver p rev+2*N≤origin p rev) (gap : 49≤p.T)
    (back : ∀j,j<N→x.index (p.T+N+j)=address N a L j) (bound : ∀i∈L,i<N) :
    ∃y,Runs sc u (settle rev) x y (unitFee N) ∧
      Debiting x y N (deliver p rev) (origin p rev) p.T (strideOf rev) a L rev N := by
  obtain ⟨v,l,f,src,dst,digit,cnt⟩:=presetRun sc u h rev dim
  obtain ⟨y,g,c⟩:=debitRun sc u rev (k:=strideOf rev) (by cases rev <;> decide)
    ((f.same _ (by decide)).trans dim) sep gap src dst digit cnt
    (fun j hi=>(f.same _ (by omega)).trans (back j hi)) bound
  refine ⟨y,l.seq g,⟨⟨fun i e=>(c.keep _ e).trans (f.same _ e),c.field.trans f.field,
    fun i e=>(c.vals _ e).trans (congrFun f.val i),c.result.trans f.res⟩,c.source,c.dest,c.digit,
    c.cursor,?_⟩⟩
  intro j hi
  rw [c.copy j hi]
  simp only [PortDeadlineMerge.key,f.val]

theorem quoteCap (pos : 0<N) :
    47*N+23+(unitFee N+unitFee N)≤quoteFee N := by
  have s:=Nat.le_mul_of_pos_right N pos
  have z : N*(7*N)=7*(N*N):=by rw [←Nat.mul_assoc,Nat.mul_comm N 7,Nat.mul_assoc]
  rw [unitFee,quoteFee,Nat.mul_add N (7*N),z,Nat.mul_assoc 150]
  omega

theorem quoteRun (sc : Scalars P) (h : Words x (control t u.n) p)
    (old : x.index (control t u.n+15)=p.old) (dim : x.index 1=physical u.n)
    (pos : 0<physical u.n) (gap : 49≤p.T)
    (prior : p.U+2*physical u.n≤p.old) (safe : p.old+2*physical u.n≤p.D) (up : p.D≤p.S)
    (back : ∀j,j<physical u.n→x.index (p.T+physical u.n+j)=address (physical u.n) a L j)
    (bound : ∀i∈L,i<physical u.n) :
    ∃y,Runs sc u (quote t) x y (quoteFee (physical u.n)) ∧ Quotes x y p (physical u.n) a L := by
  obtain ⟨v,g,b₀,b₁⟩:=acquireRun sc h old dim
  have d₀:=(b₀.same _ (by decide : 1<11 ∨ 35<1)).trans dim
  obtain ⟨z,q₁,t₁⟩:=settleRun sc u false b₁ d₀ safe gap
    (fun j hi=>(b₀.same _ (by omega)).trans (back _ hi)) bound
  have d₁:=(t₁.keep _ (by decide : 1<11 ∨ 17<1)).trans d₀
  have b₂:=b₁.shift (fun i l=>t₁.keep _ (.inr l))
  obtain ⟨y,q₂,t₂⟩:=settleRun sc u true b₂ d₁ (by change p.U+2*physical u.n≤p.S+2;omega) gap
    (fun j hi=>(t₁.keep _ (by omega)).trans ((b₀.same _ (by omega)).trans (back _ hi))) bound
  refine ⟨y,(g.seq (q₁.seq q₂)).mono (quoteCap pos),
    ⟨?_,t₂.field.trans (t₁.field.trans b₀.field),?_,t₂.result.trans (t₁.result.trans b₀.res),?_,?_⟩⟩
  · intro i l
    unfold exempt at l
    rw [t₂.keep i (by omega),t₁.keep i (by omega),b₀.same i l]
  · intro i x₀ y₀
    rw [t₂.vals i x₀,t₁.vals i y₀,b₀.val]
  · intro i hi mi
    have k:=t₁.copy i hi
    change PortDeadlineMerge.key z (ptr p.old i)=PortDeadlineMerge.key v (p.D+select a L i*2) at k
    have e : PortDeadlineMerge.key y (ptr p.old i)=PortDeadlineMerge.key z (ptr p.old i) := by
      unfold PortDeadlineMerge.key
      rw [t₂.vals _ (by simp only [deliver,if_true,ptr];omega),
        t₂.vals _ (by simp only [deliver,if_true,ptr];omega)]
    rw [e,k,select,if_pos mi,Nat.mul_comm _ 2]
    unfold PortDeadlineMerge.key
    rw [b₀.val];rfl
  intro i hi mi
  have k:=t₂.copy i hi
  change PortDeadlineMerge.key y (ptr p.U i)= -PortDeadlineMerge.key z (p.S+2+select a L i*4) at k
  rw [k,select,if_pos mi,show p.S+2+a.get i*4=Cache.lower p.S (a.get i) by unfold Cache.lower;omega]
  unfold PortDeadlineMerge.key
  rw [t₁.vals _ (by simp only [deliver,Bool.false_eq_true,if_false,Cache.lower];omega),
    t₁.vals _ (by simp only [deliver,Bool.false_eq_true,if_false,Cache.lower];omega),b₀.val]
  rfl

#print axioms settleRun
#print axioms quoteRun
end PortGauge.Trim.Pack
