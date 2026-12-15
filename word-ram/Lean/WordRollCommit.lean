import WordRollOperands
namespace WordRoll.Buckets
open Lean.Grind ParityCode ParityPrice ParityBud ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Packed (previous old back onReal maskBack renew)
open WordRelative.Source Reopen Reopen.Gauge WordOrbit.Address
open WordRAM.Native.Low32.Salary.Carry (turns)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {H : Harvest F P} {routes : Nat→List Nat}
  {i j k d n : Nat} {w : Books P} {e : Step}
  {T : TensorBlocks.Table} {c : Cursor sc u}

open WordRelative (Tagged joined)
open WordRAM.Native (Enabled)
open WordRAM.Native.Low32.Salary.Carry (index face inside renewal shiftedP)
open WordOrbit.Packed (priorAxis)
open WordSize (mainAxis maxPrice)
variable {ls : List Nat} {f g : Nat→Int} {X Y : ParityPrice.Lex P} {L : Nat→Nat→Int} {W : Nat}

open WordGram WordRAM
open WordRAM.Native.Stitch (putAt)
open WordRAM.Native.Linear (Rule)
open WordRAM.Native.Consult.Roster (Slot)
open WordRAM.Native.Repack.Active (sources)
variable {V : Store} {M : Nat→Int} {m a b K : Nat} {dec : Coord→Option Nat}
  {A B : List Nat} {D : Nat→Nat} {v : Coord→Int} {z : Int}


open WordRAM.Native.Low32.Salary.Carry (ptr remaining Controls marker turnSign polarity mem mask)
open WordRAM.Native.Dynamic (Feed Same)
open WordRAM.Native.Low32 (Const)
open WordWide (lit)
variable {J E : Native.File b} {h : Mem b}


open WordRAM.Native.Low32.Ingest (inc)
open WordRAM.Native.Low32.Salary.Carry (remaining Controls marker polarity mem)
variable {t l : Nat} {U : List Nat}
variable {S : WordTree.Masks} {ρ : Env b} {axis cnt : Expr} {p q : Nat}


open WordRAM.Native (Code TripleTable Run Tick)
open WordRAM.Native.Dynamic (Exact)
open WordRAM.Native.Linear (RoomFor)

open WordBootAuxCPU (atPC jumpAt)
open WordBootGate (save ownEnv)
open WordBootWeightInit (litAt)
open WordBootWeightAbs (compAt)
variable {r width f₀ s N : Nat} {σ : Ordinary.State b f₀} {C : Ordinary.Codec F f₀} {I : Native.InputROM b f₀} {rev : Bool}
  {ys : Terms Nat} {es : List (Expr×Expr)} {G Y₀ : Native.File b}

def Present (h : Mem b) (D : Nat→Nat) (N : Nat) :=
  ∀i≤N,WordRAM.get h .gram 14 i 0=D i
def Preserves (h g : Mem b) :=
  ∀p, Small b p → ∀i j,p≠14 ∨ j≠0 → Small b j → WordRAM.get g .gram p i j=WordRAM.get h .gram p i j

structure Core (J : Native.File b) (m i n N : Nat) : Prop where
  src : atReg J.env .old i
  dst : atReg J.env .hit m
  blk : atReg J.env .blk 0
  dig : atReg J.env .dig 0
  count : atReg J.env .inner n
  top : atReg J.env .outer N

structure ReadyAt (J : Native.File b) (m i n N : Nat) : Prop extends Core J m i n N where
  const : Const J.env

def stamp : Cmd := .store .gram (lit 14) (.reg .seen) .zero (.reg .hit)
def nextReg (rev : Bool) := Expr.add (.reg .old) (.reg (if rev then .scale else .labels))
def loopBack (rev : Bool) (dest : Nat) : List Code :=
  [.lit .labels 1,.lit .scale (-1),.execute false stamp,
    .compute false .hit (.add (.reg .hit) (.reg .labels)),
    .compute false .old (nextReg rev),.ordinary (.jump dest)]

def Walks (rev : Bool) (i j : Nat) : Prop := if rev then i=j+1 else j=i+1
theorem walk (cfg : Const ρ) (pos : atReg ρ .old i) (w : Walks rev i j) (size : Small b j) :
    Eval h ρ (nextReg rev) j 3 := by
  cases rev
  · change j=i+1 at w
    subst j;rw [Int.natCast_add]
    exact .add (var_read pos) (var_read cfg.one) (size.down (by omega))
  change i=j+1 at w;subst i
  exact prior cfg pos

theorem post (front tail : List Code) (pc : Small b (front.length+5)) (dest : Nat)
    (tab : TripleTable J V M (m+1) r width K)
    (base : Core J m i n N) (atq : atReg J.env .seen q) (list : Present J.main D N)
    (size : Small b 66) (step : Walks rev i j) (sm : Small b (m+1)) (sj : Small b j) :
    ∃E,Run C I (front++loopBack rev dest++tail) (atPC σ J front.length)
        (.step (atPC σ E dest)) 47 ∧
      TripleTable E V M (m+1) r width K ∧ ReadyAt E (m+1) j n N ∧
      Present E.main (putAt D q m) N ∧ Preserves J.main E.main := by
  let A := save J .labels 1
  let B := save A .scale (-1)
  let U := B.save false (put J.main .gram 14 q 0 m)
  let R := save U .hit (m+1:Nat)
  let E := save R .old j
  have ent (k : Nat) (hk : k<6) := WordBootCell.embedded front (loopBack rev dest) tail k hk
  have ok (k : Nat) (hk : k<6) := pc.down (show front.length+k≤front.length+5 by omega)
  have f1 : Fits b 1 := size.down (by decide)
  have f2 : Fits b (-1) := size.down (by decide)
  have t0 := litAt (C:=C) (I:=I) (σ:=σ) (H:=J) (dst:=.labels)
    (ok 0 (by decide)) (ent 0 (by decide)) f1
  have t1 := litAt (C:=C) (I:=I) (σ:=σ) (H:=A) (dst:=.scale)
    (ok 1 (by decide)) (ent 1 (by decide)) f2
  have cin : Const B.env := ⟨WordRAM.decode f1,WordRAM.decode f2,size⟩
  have emit : Exec B.main B.env stamp U.main 33 :=
    .store (cin.literal _ (by decide)) (var_read (show atReg B.env .seen q from atq))
      zero_read (var_read (show atReg B.env .hit m from base.dst))
  have t2 := Native.Launch.executeAt (C:=C) (I:=I) (σ:=σ) (H:=B) (l:=false) (c:=stamp)
    (ok 2 (by decide)) (ent 2 (by decide)) emit
  have inc : Eval U.main U.env (.add (.reg .hit) (.reg .labels)) (m+1:Nat) 3 := by
    rw [Int.natCast_add]
    exact .add (var_read (show atReg B.env .hit m from base.dst)) (var_read cin.one) (sm.down (by omega))
  have t3 := compAt (C:=C) (I:=I) (σ:=σ) (H:=U) (r:=.hit)
    (ok 3 (by decide)) (ent 3 (by decide)) inc (nat_fits sm)
  have next : Eval R.main R.env (nextReg rev) j 3 :=
    walk ⟨cin.one,cin.neg,size⟩ base.src step sj
  have t4 := compAt (C:=C) (I:=I) (σ:=σ) (H:=R) (r:=.old)
    (ok 4 (by decide)) (ent 4 (by decide)) next (nat_fits sj)
  have t5 := jumpAt (C:=C) (I:=I) (σ:=σ) (H:=E) (dest:=dest)
    pc (ent 5 (by decide))
  have inv : Native.Low32.Ingest.Same J.main E.main 14 0 1 :=
    Native.Low32.Ingest.Same.add (j:=q) (i:=0) .id (by decide) m
  refine ⟨E,.more t0 (.more t1 (.more t2 (.more t3 (.more t4 (.one t5))))),
    ⟨tab.br,tab.bw,tab.aux,?_,tab.norm,tab.size⟩,
    ⟨⟨ownEnv R .old (nat_fits sj),ownEnv U .hit (nat_fits sm),base.blk,base.dig,base.count,base.top⟩,
      ⟨cin.one,cin.neg,size⟩⟩,?_,?_⟩
  · intro l hl;unfold WordRAM.get;rw [inv.other _ (by decide)];exact tab.main _ hl
  · intro l hl
    change WordRAM.get (put J.main .gram 14 q 0 m) .gram 14 l 0=_
    rw [read_put _ _ _ (size.down (by decide)) (base.top.small.down hl) small_zero
      _ _ _ (nat_fits base.dst.small)]
    by_cases e:l=q
    · simp [e,putAt]
    simp [e,putAt,list l hl]
  intro a sa l k ne sk
  change WordRAM.get (put J.main .gram 14 q 0 m) .gram a l k=_
  rcases ne with h|h
  · unfold WordRAM.get put
    simp only [idx_eq sa]
    simp [h]
  unfold WordRAM.get put
  simp only [idx_eq sk]
  simp [h]

#print axioms post
end WordRoll.Buckets
