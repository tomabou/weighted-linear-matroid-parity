import WordGaugeScalarLoad
namespace WordRAM.Native.Low32.Flat.Main
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open Reopen Reopen.Gauge
open PortController (span grand)
open WordRelative.Source
open Ingest (dir)
open WordWide (lit)
open WordSize (mainAxis)
open Ordinary
set_option linter.unusedSectionVars false
set_option maxRecDepth 6400
set_option maxHeartbeats 2000000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {w : Books P} {r t i j b n m k B K A D : Nat}
  {c : Cursor sc u} {T : TensorBlocks.Table}
  {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {file : File b} {code : List Code}
  {x : Sheet F P} {old h y z : Mem b} {ρ : Env b} {X Y : ParityPrice.Lex P} {s : Int}

open Ingest (Same inc)
open Balanced (Extend goal)
def total (x:Sheet F P) := (axes x).length+x.book.cs.length

structure Config (ρ:Env b) (x:Sheet F P) (B r n K:Nat) : Prop extends Safe ρ r (slots x) B where
  top : atReg ρ .terms (axes x).length
  countAt : atReg ρ .ti (count x)
  cuts : atReg ρ .tj x.book.cs.length
  rows : atReg ρ .seen (total x)
  width : atReg ρ .width n
  endAt : atReg ρ .blk (r+steps x.book (axes x):Nat)
  shift : atReg ρ .old K
  high : slots x*B≤K
  room : Small b (2*K)
  reach : Small b (r+count x)

theorem Config.base (s:Config ρ x B r n K) : Small b B :=
  s.cap.down (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right B (show 1≤slots x by unfold slots;omega))

def handleAt (h:Mem b) (x:Sheet F P) (r i:Nat) :=
  if i<(axes x).length then (get h .gram 1 (dir i) 0).toNat else aimSlot x r (i-(axes x).length)

theorem fromKey (_lt : j<x.book.cs.length) (h:Mem b) (r:Nat) :
    handleAt h x r ((axes x).length+j)=aimSlot x r j := by
  simp [handleAt];omega

theorem address (src : Source sc x old B r) (tape : Extend old x.book (axes x) r)
    (i : Nat) (hi : i<(axes x).length) :
    ∃j<(axes x).length,get old .gram 1 (dir i) 0=addr x.book r j ∧ atAxis (axes x) j=i := by
  obtain ⟨j,m,e⟩:=List.mem_iff_getElem.mp ((src.dense _).mpr hi)
  have eq : atAxis (axes x) j=i := by simp [atAxis,List.getElem?_eq_getElem m,e]
  exact ⟨j,m,eq ▸ tape.rev j m,eq⟩

theorem fit (src : Source sc x old B r) (tape : Extend old x.book (axes x) r)
    (cfg:Config ρ x B r n K) (lt:i<total x) : Small b (handleAt old x r i) := by
  unfold handleAt
  apply cfg.reach.down
  unfold total at lt
  split
  next hi =>
    obtain ⟨j,m,e,_⟩:=address src tape i hi
    rw [e,Int.toNat_natCast]
    unfold addr count steps;omega
  unfold aimSlot count;omega

def writeAxis : Cmd := .store .gram (lit 25) (.reg .outer) .zero
  (.load .gram (.reg .labels) (inc .outer) .zero)
def writeGoal : Cmd := .store .gram (lit 25) (.add (.reg .terms) (.reg .outer)) .zero
  (.add (.add (.reg .blk) (.add (.reg .outer) (.reg .outer))) (.reg .labels))

def catalog : Cmd := .both (.loop .outer (.reg .terms) writeAxis)
  (.loop .outer (.reg .tj) writeGoal)
def listing (x:Sheet F P) := 4+(axes x).length*63+(4+x.book.cs.length*66)

structure Book (old y:Mem b) (x:Sheet F P) (r t:Nat) : Prop where
  fr : Same old y 25 0 1
  ptr : ∀i<t,get y .gram 25 i 0=handleAt old x r i

theorem Book.next (p:Book old y x r t)
    (src : Source sc x old B r) (tape : Extend old x.book (axes x) r)
    (cfg:Config ρ x B r n K) (lt:t<total x) :
    Book old (put y .gram 25 t 0 (handleAt old x r t)) x r (t+1) := by
  have st:=cfg.rows.small.down (Nat.le_of_lt lt)
  have sz:=nat_fits (fit src tape cfg lt)
  refine ⟨p.fr.add (i:=0) (by decide) _,?_⟩
  intro i le
  rw [read_put _ _ _ (cfg.space.down (by decide)) (st.down (by omega : i≤t)) small_zero _ _ _ sz]
  by_cases eq:i=t
  · simp [eq]
  simp [eq,p.ptr i (by omega)]

theorem catalogAt (src : Source sc x old B r) (tape : Extend old x.book (axes x) r)
    (cfg:Config ρ x B r n K) :
    ∃y,Exec old ρ catalog y (listing x) ∧ Book old y x r (total x) := by
  have step₁ (i : Nat) (lt : i<(axes x).length) (h : Mem b) (a : Book old h x r i) :
      ∃y,Exec h (bind ρ .outer i) writeAxis y 60 ∧ Book old y x r (i+1) := by
    let η:=bind ρ .outer i
    have cn : Const η:=⟨one_saved cfg.one (by decide),one_saved cfg.neg (by decide),cfg.space⟩
    have e : atReg η .outer i:=one_bound (cfg.top.small.down (by omega))
    have row : Eval h η (inc .outer) (dir i) 3:=Ingest.Const.incAt cn .outer e (cfg.top.small.down lt)
    have av : Eval h η (.load .gram (.reg .labels) (inc .outer) .zero) (handleAt old x r i) 6:=by
      obtain ⟨j,m,l,_⟩:=address src tape i lt
      have back : get h .gram 1 (dir i) 0=handleAt old x r i := by
        rw [a.fr.gr _ (cn.space.down (by decide)) _ _ small_zero (by omega),handleAt,ite_eq_left lt,l,Int.toNat_natCast]
      rw [←back];exact .load (var_read cn.one) row zero_read
    exact ⟨_,.store (cn.literal 25 (by decide)) (var_read e) zero_read av,
      a.next src tape cfg (by unfold total;omega)⟩
  obtain ⟨h,p,e⟩:=GaugeClass.loop (i:=.outer) (body:=writeAxis) (c:=60) cfg.top
    (fun t y=>Book old y x r t) ⟨.id,by simp⟩ step₁
  have step₂ (i : Nat) (lt : i<x.book.cs.length) (h : Mem b)
      (a : Book old h x r ((axes x).length+i)) :
      ∃y,Exec h (bind ρ .outer i) writeGoal y 63 ∧ Book old y x r ((axes x).length+(i+1)) := by
    let η:=bind ρ .outer i
    have cn : Const η:=⟨one_saved cfg.one (by decide),one_saved cfg.neg (by decide),cfg.space⟩
    have e : atReg η .outer i:=one_bound (cfg.cuts.small.down (by omega))
    have tr : atReg η .terms (axes x).length:=one_saved cfg.top (by decide)
    have br : atReg η .blk (r+steps x.book (axes x):Nat):=one_saved cfg.endAt (by decide)
    have lim:(axes x).length+i<total x:=by unfold total;omega
    have col : Eval h η (.add (.reg .terms) (.reg .outer)) ((axes x).length+i:Nat) 3:=by
      rw [Int.natCast_add]
      exact .add (var_read tr) (var_read e) (by simpa using nat_fits (cfg.rows.small.down (Nat.le_of_lt lim)))
    have av : Eval h η (.add (.add (.reg .blk) (.add (.reg .outer) (.reg .outer))) (.reg .labels))
        (handleAt old x r ((axes x).length+i)) 7 := by
      have sz:=nat_fits (fit src tape cfg lim)
      rw [fromKey lt,aimSlot,show 2*i=i+i by omega] at sz ⊢
      simp only [Int.natCast_add,Int.natCast_one] at sz ⊢
      refine .add (.add (var_read br) (.add (var_read e) (var_read e) ?_) ?_) (var_read cn.one) sz
      · exact cfg.reach.down (by unfold count;omega)
      exact cfg.reach.down (by unfold count;omega)
    exact ⟨_,.store (cn.literal 25 (by decide)) col zero_read av,a.next src tape cfg lim⟩
  obtain ⟨y,q,z⟩:=GaugeClass.loop (i:=.outer) (body:=writeGoal) (c:=63) cfg.cuts
    (fun t y=>Book old y x r ((axes x).length+t)) e step₂
  exact ⟨_,.both p q,z⟩

#print axioms catalogAt
end WordRAM.Native.Low32.Flat.Main
