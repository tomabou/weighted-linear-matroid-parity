import WordClockKey
import WordCPUFork
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open ParityPriceRead (Enc)
open WordRAM
open WordGram (Terms combination)
variable {m k j i r w b v:Nat} {mem:Mem b} {ρ:Env b}

namespace Clock.Merge
open WordRAM.Native WordRAM.Ordinary
open WordRAM.Native.Alarm
variable {M : Nat→Int} {K : Nat} {lane sideBit : Bool}
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

def store (src pc:Nat) : List Code :=
  [.ordinary (.mov (.ptr 8) (.ptr src)), .ordinary (.inc (.reg src) (.reg src)),
   .ordinary (.inc (.reg 8) (.reg 8)), .ordinary (.jump pc)]

def code (pc done:Nat) : List Code :=
  [.ordinary (.le (.reg 9) (.reg 6) (pc+6)),
   .ordinary (.le (.reg 10) (.reg 7) (pc+11))] ++ short (pc+11) ++
  [.ordinary (.le (.reg 10) (.reg 7) done)] ++
   store 7 pc ++ store 6 pc

def pushed (σ:State b f) (src pc:Nat) :=
  let t:=si σ (.ptr 8) (labelAt σ (.ptr src))
  go (set (set t src (index σ src+1)) 8 (index σ 8+1)) pc

theorem ptr (σ:State b f) (i:Nat) :
    socket σ (.ptr i) = idx b (index σ i) := by
  apply Fin.ext
  exact (idx_eq (σ.ix (idx b i)).isLt).symm

theorem value (σ:State b f) (i:Nat) :
    labelAt σ (.ptr i) = index σ (index σ i) := by
  unfold labelAt
  rw [ptr];rfl

theorem inside (σ:State b f) (i:Nat) : Small b (index σ i):=(σ.ix (idx b i)).isLt

theorem cell {i k:Nat} (hi:Small b i) (hk:Small b k) :
    index (si σ (.ptr 8) k) i = if i=index σ 8 then k else index σ i := by
  simp only [index,si,ParityMachine.put,ptr]
  have test:idx b i=idx b (index σ 8) ↔ i=index σ 8:=by
    rw [Fin.ext_iff,idx_eq hi,idx_eq (inside σ 8)]
  change (if idx b i = idx b (index σ 8) then idx b k else σ.ix (idx b i)).val =
    if i=index σ 8 then k else index σ i
  by_cases e:i=index σ 8
  · rw [ite_eq_left (test.mpr e),ite_eq_left e,idx_eq hk]
  rw [ite_eq_right (mt test.mp e),ite_eq_right e]
  rfl

theorem cells {i:Nat} (cap:10<index σ 8) (chosen:src=6 ∨ src=7)
    (s:Small b (index σ src+1)) (d:Small b (index σ 8+1)) (hi:Small b i) :
    index (pushed σ src pc) i =
      if i=8 then index σ 8+1 else if i=src then index σ src+1 else
      if i=index σ 8 then labelAt σ (.ptr src) else index σ i := by
  let t:=si σ (.ptr 8) (labelAt σ (.ptr src))
  have hs:Small b src:=d.down (by omega)
  have h8:Small b 8:=d.down (by omega)
  change index (set (set t src _) 8 _) i=_
  split
  next h => subst i; exact set_ok d
  next h =>
    rw [Probe.set_index hi h8 h]
    split
    next eq => subst i;exact set_ok s
    next eq =>
      rw [Probe.set_index hi hs eq]
      exact cell hi (show Small b (labelAt σ (.ptr src)) from (σ.ix _).isLt)

theorem write_run (L:Lines b pos (store src pc) prog) (atPc:σ.pc.val=pos)
    (cap:10<index σ 8) (chosen:src=6 ∨ src=7) :
    Run C I prog ⟨σ,H⟩ (.step ⟨pushed σ src pc,H⟩) 4 := by
  let t:=si σ (.ptr 8) (labelAt σ (.ptr src))
  let y:=set t src (index σ src+1)
  let z:=set y 8 (index σ 8+1)
  have limit:Small b (pos+4):=L.cap
  have one:t.pc.val=pos+1:=nextpc atPc (limit.down (by omega))
  have two:y.pc.val=pos+2:=setpc one (limit.down (by omega))
  have three:z.pc.val=pos+3:=setpc two (limit.down (by omega))
  have hs:Small b src:=(inside σ 8).down (by omega)
  have h8:Small b 8:=(inside σ 8).down (by omega)
  have key (i:Nat) (small:Small b i) (ne:i≠index σ 8) :
      index t i=index σ i:=by
    apply Eq.trans (cell small (show Small b (labelAt σ (.ptr src)) from (σ.ix _).isLt))
    exact ite_eq_right ne
  have hit:index y 8=index σ 8:=(Probe.set_index h8 hs (by omega)).trans (key 8 h8 (by omega))
  have step:index t src=index σ src:=key _ hs (by omega)
  refine .more (L.issue (i:=0) (op:=.mov (.ptr 8) (.ptr src)) (τ:=t)
    (by simp [store]) atPc rfl rfl) (.more (L.issue (i:=1) (op:=.inc (.reg src) (.reg src))
    (τ:=y) (by simp [store]) one rfl ?_) (.more (L.issue (i:=2) (op:=.inc (.reg 8) (.reg 8))
    (τ:=z) (by simp [store]) two rfl ?_) (.one (L.issue (i:=3) (op:=.jump pc)
    (by simp [store]) three rfl rfl))))
  · change Next.step (set t src (index t src+1))=_
    rw [step]
  · change Next.step (set y 8 (index y 8+1))=_
    rw [hit]


def cellPC (src pc:Nat) := if src=6 then pc+11 else pc+7

theorem sub (L:Lines b pc (code pc done) prog) (chosen:src=6 ∨ src=7) :
    Lines b (cellPC src pc) (store src pc) prog := by
  have len:Small b (pc+15):=L.cap
  constructor
  · change Small b (cellPC src pc+4)
    apply len.down
    unfold cellPC
    split <;> omega
  intro i hi
  change i<4 at hi
  rcases chosen with rfl|rfl
  · change prog.getD (pc+11+i) _=_
    rw [Nat.add_assoc,L.line _ (show 11+i<15 by omega)]
    have h:i=0 ∨ i=1 ∨ i=2 ∨ i=3:=by omega
    rcases h with rfl|rfl|rfl|rfl <;> rfl
  change prog.getD (pc+7+i) _=_
  rw [Nat.add_assoc,L.line _ (show 7+i<15 by omega)]
  have h:i=0 ∨ i=1 ∨ i=2 ∨ i=3:=by omega
  rcases h with rfl|rfl|rfl|rfl <;> rfl

theorem tick₀ (L:Lines b pc (code pc done) prog) (atPc:σ.pc.val=pc) :
    WordRAM.Native.Tick C I prog ⟨σ,H⟩ (.step ⟨if index σ 9≤index σ 6 then go σ (pc+6)
      else next σ,H⟩) 1 := by
  apply L.issue (i:=0) (op:=.le (.reg 9) (.reg 6) (pc+6)) (show 0<15 by decide) atPc rfl
  change Next.step (if index σ 9≤index σ 6 then _ else _) = _
  rfl

theorem tick₁ (L:Lines b pc (code pc done) prog) (atPc:σ.pc.val=pc+1) :
    WordRAM.Native.Tick C I prog ⟨σ,H⟩ (.step ⟨if index σ 10≤index σ 7 then go σ (pc+11)
      else next σ,H⟩) 1 := by
  apply L.issue (i:=1) (op:=.le (.reg 10) (.reg 7) (pc+11)) (show 1<15 by decide) atPc rfl
  rfl

theorem tick₆ (L:Lines b pc (code pc done) prog) (atPc:σ.pc.val=pc+6) :
    WordRAM.Native.Tick C I prog ⟨σ,H⟩ (.step ⟨if index σ 10≤index σ 7 then go σ done
      else next σ,H⟩) 1 := by
  apply L.issue (i:=6) (op:=.le (.reg 10) (.reg 7) done) (show 6<15 by decide) atPc rfl
  rfl

theorem push_ready {H':File b} {start:Nat} (L:Lines b pc (code pc done) prog)
    (step:Run C I prog ⟨σ,H⟩ (.step ⟨go σ (cellPC src pc),H'⟩) start)
    (cap:10<index σ 8) (chosen:src=6 ∨ src=7) :
    Run C I prog ⟨σ,H⟩ (.step ⟨pushed σ src pc,H'⟩) (start+4) := by
  have W:=sub L chosen
  have h:Small b (cellPC src pc):=W.cap.down (Nat.le_add_right _ _)
  have e : (go σ (cellPC src pc)).pc.val=cellPC src pc:=idx_eq h
  have act:=write_run (H:=H') (C:=C) (I:=I) W e cap chosen
  have id:pushed (go σ (cellPC src pc)) src pc=pushed σ src pc:=rfl
  rw [id] at act
  exact step.append act


theorem stepEq {pos:Nat} (p:τ.pc.val=pos) (e:τ.ix=σ.ix) (d:τ.data=σ.data) (o:τ.out=σ.out) :
    τ=go σ pos := by
  have pc:τ.pc=idx b pos:=by
    rw [←p]
    exact Fin.ext (idx_eq τ.pc.isLt).symm
  cases τ;cases σ;congr

theorem both_over (L:Lines b pc (code pc done) prog) (atPc:σ.pc.val=pc)
    (l:index σ 9≤index σ 6) (r:index σ 10≤index σ 7) :
    Run C I prog ⟨σ,H⟩ (.step ⟨go σ done,H⟩) 2 := by
  have lim:Small b (pc+15):=L.cap
  have e:=tick₀ (H:=H) (C:=C) (I:=I) L atPc
  rw [ite_eq_left l] at e
  have pc6:(go σ (pc+6)).pc.val=pc+6:=idx_eq (lim.down (by omega))
  have f:=tick₆ (H:=H) (C:=C) (I:=I) L pc6
  have test:index (go σ (pc+6)) 10≤index (go σ (pc+6)) 7:=r
  rw [ite_eq_left test] at f
  exact .more e (.one f)

theorem right_only (L:Lines b pc (code pc done) prog) (atPc:σ.pc.val=pc)
    (l:index σ 9≤index σ 6) (r:index σ 7<index σ 10) (cap:10<index σ 8) :
    Run C I prog ⟨σ,H⟩ (.step ⟨pushed σ 7 pc,H⟩) 6 := by
  have lim:Small b (pc+15):=L.cap
  have e:=tick₀ (H:=H) (C:=C) (I:=I) L atPc
  rw [ite_eq_left l] at e
  have pc6:(go σ (pc+6)).pc.val=pc+6:=idx_eq (lim.down (by omega))
  have f:=tick₆ (H:=H) (C:=C) (I:=I) L pc6
  have test:¬index (go σ (pc+6)) 10≤index (go σ (pc+6)) 7:=Nat.not_le_of_gt r
  rw [ite_eq_right test] at f
  have id:next (go σ (pc+6))=go σ (cellPC 7 pc):=
    stepEq (nextpc pc6 (lim.down (by omega))) rfl rfl rfl
  rw [id] at f
  exact push_ready (start:=2) L (.more e (.one f)) cap (.inr rfl)

theorem left_only (L:Lines b pc (code pc done) prog) (atPc:σ.pc.val=pc)
    (l:index σ 6<index σ 9) (r:index σ 10≤index σ 7) (cap:10<index σ 8) :
    Run C I prog ⟨σ,H⟩ (.step ⟨pushed σ 6 pc,H⟩) 6 := by
  have lim:Small b (pc+15):=L.cap
  have e:=tick₀ (H:=H) (C:=C) (I:=I) L atPc
  rw [ite_eq_right (Nat.not_le_of_gt l)] at e
  have f:=tick₁ (H:=H) (C:=C) (I:=I) L (nextpc atPc (lim.down (by omega)))
  have test:index (next σ) 10≤index (next σ) 7:=r
  rw [ite_eq_left test] at f
  exact push_ready (start:=2) L (.more e (.one f)) cap (.inl rfl)
#print axioms right_only
#print axioms write_run
end Clock.Merge
end WordAudit

