import WordRollCommit

namespace WordRoll.Buckets
open Lean.Grind ParityCode ParityPrice ParityBud ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Packed (previous old back onReal maskBack renew)
open WordRelative.Source Reopen Reopen.Gauge WordOrbit.Address
open WordRAM.Native.Low32.Salary.Carry (turns)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 450000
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


open Native.Low32.Ingest (plane cost)
def pull (i : Nat) := Expr.load .gram (lit 14) .zero (lit i)
def setup : List Code :=
  [.compute false .hit (.reg .labels),.lit .labels 1,.lit .scale (-1),
   .lit .old 0,.lit .blk 0,.lit .dig 0,.compute false .outer (pull 2),
   .compute false .inner (.add (pull 1) (.reg .scale)),
   .execute false (plane 14 0 .hit .labels .zero)]

theorem boot (front tail : List Code) (pc : Small b (front.length+8))
    (tab : TripleTable J V M m r width K) (pos : atReg J.env .labels m)
    (wid : WordRAM.get J.main .gram 14 0 1=(grand u+1:Nat))
    (ct : WordRAM.get J.main .gram 14 0 2=cuts H) (s66 : Small b 66) (len : cuts H <m) :
    ∃E a,Run C I (front++setup++tail) (atPC σ J front.length)
       (.step (atPC σ E (front.length+9))) a ∧ a≤110+50*m ∧
      TripleTable E V M m r width K ∧ ReadyAt E m 0 (grand u) (cuts H) ∧
      Present E.main (fun _=>0) (cuts H) ∧ Preserves J.main E.main := by
  let A:=save J .hit m
  let B:=save A .labels 1
  let U:=save B .scale (-1)
  let D:=save U .old 0
  let R:=save D .blk 0
  let Q:=save R .dig 0
  let Z:=save Q .outer (cuts H)
  let Y:=save Z .inner (grand u)
  have ent (k : Nat) (hk : k<9) := WordBootCell.embedded front setup tail k hk
  have ok (k : Nat) (hk : k<9) := pc.down (show front.length+k≤front.length+8 by omega)
  have t0 := compAt (C:=C) (I:=I) (σ:=σ) (H:=J) (r:=.hit)
    (ok 0 (by decide)) (ent 0 (by decide)) (var_read pos) pos.fit
  have f1 : WordRAM.Fits b 1 := s66.down (by decide)
  have f2 : WordRAM.Fits b (-1) := s66.down (by decide)
  have t1 := litAt (C:=C) (I:=I) (σ:=σ) (H:=A) (dst:=.labels)
    (ok 1 (by decide)) (ent 1 (by decide)) f1
  have t2 := litAt (C:=C) (I:=I) (σ:=σ) (H:=B) (dst:=.scale)
    (ok 2 (by decide)) (ent 2 (by decide)) f2
  have t3 := litAt (C:=C) (I:=I) (σ:=σ) (H:=U) (dst:=.old)
    (ok 3 (by decide)) (ent 3 (by decide)) fits_zero
  have t4 := litAt (C:=C) (I:=I) (σ:=σ) (H:=D) (dst:=.blk)
    (ok 4 (by decide)) (ent 4 (by decide)) fits_zero
  have t5 := litAt (C:=C) (I:=I) (σ:=σ) (H:=R) (dst:=.dig)
    (ok 5 (by decide)) (ent 5 (by decide)) fits_zero
  have fixed: Const Q.env:=⟨WordRAM.decode f1,WordRAM.decode f2,s66⟩
  have arg0 : Eval Q.main Q.env (pull 2) (cuts H) 36:=by
    rw [←ct];exact .load (fixed.literal _ (by decide)) zero_read (fixed.literal _ (by decide))
  have t6 := compAt (C:=C) (I:=I) (σ:=σ) (H:=Q) (r:=.outer)
    (ok 6 (by decide)) (ent 6 (by decide)) arg0 arg0.fits
  have cf:Const Z.env:=⟨fixed.one,fixed.neg,s66⟩
  have arg1 : Eval Z.main Z.env (pull 1) (grand u+1:Nat) 34 := by
    rw [←wid];exact .load (cf.literal _ (by decide)) zero_read (cf.literal _ (by decide))
  have ans:=Eval.add arg1 (var_read cf.neg) (by
    have h:=arg1.fits;unfold WordRAM.Fits at h ⊢;omega)
  rw [show ((grand u+1:Nat):Int)+ -1=grand u by omega] at ans
  have t7 := compAt (C:=C) (I:=I) (σ:=σ) (H:=Z) (r:=.inner)
    (ok 7 (by decide)) (ent 7 (by decide)) ans ans.fits
  have xy:Const Y.env:=⟨fixed.one,fixed.neg,s66⟩
  have hit:atReg Y.env .hit m:=ownEnv J .hit pos.fit
  have one:atReg Y.env .labels (1:Nat):=xy.one
  obtain ⟨h,e,keep,gr⟩:=Native.Low32.Ingest.load (old:=Y.main) (f:=fun _ _=>0)
    (p:=14) (d:=0) (t:=1) (e:=.zero) xy (by decide) (by decide) hit one
    (by decide) (s66.down (by decide)) (fun _ _ _ _ _ _=>⟨.zero,fits_zero⟩)
  let E:=Y.save false h
  have t8 := Native.Launch.executeAt (C:=C) (I:=I) (σ:=σ) (H:=Y) (l:=false)
    (c:=plane 14 0 .hit .labels .zero) pc (ent 8 (by decide)) e
  refine ⟨E,_,.more t0 (.more t1 (.more t2 (.more t3 (.more t4 (.more t5 (.more t6
    (.more t7 (.one t8)))))))),?_,⟨tab.br,tab.bw,tab.aux,?_,tab.norm,tab.size⟩,
    ⟨⟨WordRAM.decode fits_zero,hit,WordRAM.decode fits_zero,WordRAM.decode fits_zero,
      ownEnv Z .inner ans.fits,ownEnv Q .outer arg0.fits⟩,xy⟩,?_,?_⟩
  · unfold Native.Low32.Ingest.cost;omega
  · intro l hl;change WordRAM.get h .digit 0 l 0=M l
    unfold WordRAM.get;rw [keep.other _ (by decide)];exact tab.main _ hl
  · intro i mi;exact gr i (by omega) 0 (by decide)
  intro p sp i j ne sj;exact keep.gr p sp i j sj (by omega)

#print axioms boot
end WordRoll.Buckets
