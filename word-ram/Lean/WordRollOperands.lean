import WordRollRefund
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
def fromSlot (e : Expr) := Expr.load .gram (lit 14) e .zero
def ifLive (e : Expr) := Expr.test (.reg .seen) .zero e
def operands (rev : Bool) : List (Expr×Expr) :=
  [(fromSlot (.reg .seen),.reg .labels),
   (ifLive (if rev then fromSlot (.reg .old) else tag),.reg .labels),
   ((if rev then .zero else ifLive (.add tag (.reg .labels))),.reg .labels)]

def Quick (J : Native.File b) (e : Expr) (v : Int) :=
  ∀D,Same J D → ∃q,Eval D.main D.env e v q ∧ q≤90

theorem readBucket {slot : Reg} (cfg : Const J.env) (pos : atReg J.env slot i)
    (read : WordRAM.get J.main .gram 14 i 0=j) (ii : slot≠.ti) (jj : slot≠.tj) : Quick J (fromSlot (.reg slot)) j := by
  intro E p
  have x : WordRAM.get E.main .gram 14 i 0=j := by unfold WordRAM.get;rw [p.tape];exact read
  rw [←x]
  have reg : atReg E.env slot i := (p.env slot ii jj).trans pos
  exact ⟨_,.load ((p.const cfg).literal _ (by decide)) (var_read reg) zero_read,by decide⟩

theorem either {e : Expr} (head : atReg J.env .seen q) (v : Quick J e i) :
    Exact J (ifLive e) (select q i) := by
  intro E p
  have a : atReg E.env .seen q := (p.env .seen (by decide) (by decide)).trans head
  unfold select
  split
  next eq=>subst q;exact ⟨_,.yes (var_read a) .zero,by decide⟩
  next ne=>
    obtain ⟨t,e,f⟩:=v E p
    exact ⟨_,.no (var_read a) (by omega) e,by omega⟩

theorem one (cfg : Const J.env) : Exact J (.reg .labels) 1 :=
  fun _ p=>⟨_,var_read (p.const cfg).one,by decide⟩

theorem offeredAt (cfg : Const J.env) (ix : atReg J.env .old i) (sm : Small b (2*i+2))
    (head : atReg J.env .seen (voter H u i)) (read : WordRAM.get J.main .gram 14 (voter H u i) 0=D (voter H u i)) :
    Feed J (operands false) (offered D H u i) := by
  refine .cons (fun E p=>by obtain ⟨n,a,b⟩:=readBucket cfg head read (by decide) (by decide) E p;exact ⟨_,a,by omega⟩) (one cfg)
    (.cons (either head ?_) (one cfg) (.cons (either head ?_) (one cfg) .nil))
  · intro E p
    have src : atReg E.env .old i := (p.env .old (by decide) (by decide)).trans ix
    exact ⟨_,tagAt (p.const cfg) src (sm.down (by omega)),by decide⟩
  intro E p
  have src : atReg E.env .old i := (p.env .old (by decide) (by decide)).trans ix
  have t:=Eval.add (h:=E.main) (tagAt (p.const cfg) src (sm.down (by omega)))
    (var_read (p.const cfg).one) (sm.down (by omega))
  rw [show ((2*i+1:Nat):Int)+1=(2*i+2:Nat) by omega] at t
  exact ⟨_,t,by decide⟩

theorem refundAt (cfg : Const J.env) (ix : atReg J.env .old (k+1:Nat))
    (head : atReg J.env .seen (par H u k)) (read : WordRAM.get J.main .gram 14 (par H u k) 0=D (par H u k))
    (here : WordRAM.get J.main .gram 14 (k+1) 0=D (k+1)) :
    Feed J (operands true) (refund D H u k) :=
  .cons (fun E p=>by obtain ⟨n,a,b⟩:=readBucket cfg head read (by decide) (by decide) E p;exact ⟨_,a,by omega⟩) (one cfg)
    (.cons (either head (readBucket cfg ix here (by decide) (by decide))) (one cfg)
      (.cons (fun _ _=>⟨_,.zero,by decide⟩) (one cfg) .nil))

#print axioms refundAt
#print axioms offeredAt
end WordRoll.Buckets
