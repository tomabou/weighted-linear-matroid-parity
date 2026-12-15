import WordRollInduct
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

open Native.Repack.Active (Published)
def reset : List Code := [.compute false .old (.reg .outer)]
def prepare (p : Nat) := block false p++reset++block true (p+28)
theorem lenPrepare (p : Nat) : (prepare p).length=55 := by
  unfold prepare;rw [List.length_append,List.length_append,len,len];rfl

def toll (n N m r width : Nat) :=
  n*rate r width N (m+n)+N*rate r width N (m+n+N)+27

theorem pass (front tail : List Code) (pc : Small b (front.length+54))
    (job : Job T c L dec b W K width)
    (p : StateAt sc u (contactAt c).x.harvest L dec J m (cuts (contactAt c).x.harvest) 0 0 r width K)
    (sm : Small b (m+grand u+cuts (contactAt c).x.harvest)) :
    let H:=(contactAt c).x.harvest
    ∃E a,Run C I (front++prepare front.length++tail) (atPC σ J front.length)
        (.step (atPC σ E (front.length+55))) a ∧
      a≤toll (grand u) (cuts H) m r width ∧ Preserves J.main E.main ∧
      StateAt sc u H L dec E (m+grand u+cuts H) 0 (grand u) 0 r width K := by
  dsimp only
  let H:=(contactAt c).x.harvest
  let before := block false front.length
  let back := block true (front.length+28)
  have l : (front++before).length=front.length+27:=by rw [List.length_append,len]
  have l' : (front++before++reset).length=front.length+28:=by rw [List.length_append,l];rfl
  obtain ⟨A,q,t0,b0,f,g⟩:=forward (C:=C) (I:=I) (σ:=σ) front (reset++back++tail)
    (pc.down (by omega)) job p (Nat.zero_add _) (sm.down (by omega))
  let B:=save A .old (cuts H)
  have t1:=compAt (C:=C) (I:=I) (σ:=σ) (H:=A) (r:=.old)
    (pc.down (show (front++before).length+0≤front.length+54 by omega))
    (WordBootCell.embedded (front++before) reset (back++tail) 0 (show 0<1 by decide))
    (var_read g.base.top) g.base.top.fit
  have g' : StateAt sc u H L dec B (m+grand u) (cuts H) (grand u) (cuts H) r width K := by
    obtain ⟨V,M,D,tab,dir,wa⟩:=g.rows
    exact ⟨⟨⟨ownEnv A .old g.base.top.fit,g.base.dst,g.base.blk,g.base.dig,
        g.base.count,g.base.top⟩,⟨g.base.const.one,g.base.const.neg,g.base.const.space⟩⟩,
      ⟨V,M,D,⟨tab.br,tab.bw,tab.aux,tab.main,tab.norm,tab.size⟩,dir,wa⟩,g.saved⟩
  obtain ⟨E,y,t2,b2,k,v⟩:=backward (C:=C) (I:=I) (σ:=σ) (front++before++reset) tail
    (pc.down (by omega)) job g' (Nat.le_refl _) sm
  dsimp only [H] at b2
  rw [l] at t1
  rw [l'] at t2
  simp only [prepare,before,back,List.append_assoc] at t0 t1 t2 ⊢
  exact ⟨E,_,t0.append (.more t1 t2),by unfold toll;omega,Preserves.trans f k,v⟩

def publish : List Code :=
  [.execute false (.store .gram (lit 14) .zero .zero (.load .gram (lit 14) .zero (lit 3))),
   .lit .old 1]

theorem stage (front tail : List Code) (pc : Small b (front.length+1))
    (job : Job T c L dec b W K width)
    (p : StateAt sc u (contactAt c).x.harvest L dec J m 0 (grand u) 0 r width K) :
    let H:=(contactAt c).x.harvest
    ∃E V M D,Run C I (front++publish++tail) (atPC σ J front.length)
        (.step (atPC σ E (front.length+2))) 72 ∧ Preserves J.main E.main ∧
      TripleTable E V M m r width K ∧ Published E 0 m ∧ Peripherals E.main H u D ∧
      WordRAM.get E.main .gram 14 0 0=remaining H u ∧ Prior sc H u L M V dec m ∧
      Installed sc H M V dec m D ∧ Slot sc M V dec m 0 0 (fun _=>0) := by
  let H:=(contactAt c).x.harvest
  let g:=put J.main .gram 14 0 0 (remaining H u)
  let A:=J.save false g
  let E:=save A .old 1
  let ins:=Cmd.store .gram (lit 14) .zero .zero (.load .gram (lit 14) .zero (lit 3))
  have fixed:=p.base.const
  have read : Eval J.main J.env (.load .gram (lit 14) .zero (lit 3)) (remaining H u) 38 := by
    change Eval _ _ _ (remaining (contactAt c).x.harvest u) _
    rw [←p.saved.size];exact .load (fixed.literal _ (by decide)) zero_read (fixed.literal _ (by decide))
  have emit : Exec J.main J.env ins g 70 :=
    .store (fixed.literal _ (by decide)) zero_read zero_read read
  have t0:=Native.Launch.executeAt (C:=C) (I:=I) (σ:=σ) (H:=J) (l:=false) (c:=ins)
    (pc.down (show front.length+0≤front.length+1 by omega))
    (WordBootCell.embedded front publish tail 0 (show 0<2 by decide)) emit
  have t1:=litAt (C:=C) (I:=I) (σ:=σ) (H:=A) (dst:=.old)
    pc (WordBootCell.embedded front publish tail 1 (show 1<2 by decide)) fixed.one.fit
  have keep : Native.Low32.Ingest.Same J.main g 14 0 1:=
    .add (j:=0) (i:=0) .id (by decide) _
  have f : Preserves J.main g:=fun a sa i j ne sj=>keep.gr _ sa _ _ sj (by omega)
  have src:=p.saved.stay f fixed.space
  obtain ⟨V,M,D,tab,dir,wa⟩:=p.rows
  have s14:=fixed.space.down (show 14≤66 by decide)
  refine ⟨E,V,M,putAt D 0 0,.more t0 (.one t1),f,⟨tab.br,tab.bw,tab.aux,?_,tab.norm,tab.size⟩,
    ⟨⟨ownEnv A .old fixed.one.fit,p.base.dst,p.base.blk,p.base.dig⟩,⟨fixed.one,fixed.neg,fixed.space⟩⟩,
    ⟨src.controls,src.mask,?_,rfl⟩,written s14 small_zero small_zero read.fits,wa.prior,
    closeWallet (cycle c).1.restart job.en job.raw job.cover wa,wa.zero⟩
  · intro l hl
    change WordRAM.get g .digit 0 l 0=M l
    unfold WordRAM.get; rw [keep.other _ (by decide)];exact tab.main _ hl
  intro l hl
  change WordRAM.get g .gram 14 (l+1) 0=_
  rw [read_put _ _ _ s14 (p.base.top.small.down hl) small_zero _ _ _ read.fits]
  simp [putAt,dir (l+1) hl]

#print axioms stage
#print axioms pass
end WordRoll.Buckets
