import WordFieldDeckLoad
namespace WordRAM.Native.Low32.Deck
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open Ingest (bit)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6900
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b m n d t q i k r j N a z l e y x : Nat} {ρ : Env b} {h old out : Mem b}
open Ordinary
open WordBootAuxCPU (atPC inst jumpAt)
open WordBootGate (captureAt save ownEnv)
open Probe (index Lines)
open Pane (Directory key address)
variable {f D pc : Nat} {C : Codec F f} {I : InputROM b f}
  {σ τ υ : State b f} {H U Y : File b} {prog : List Code}
  {X : RollCode.Tape F} {name : Nat→Nat} {s : Frontline F P}
  {op:Code} {src dst:Adr}

theorem overwrite (σ:State b f) (j v z:Nat):wr (wr σ j v) j z=wr σ j z:=by
  have eq:ParityMachine.put (ParityMachine.put σ.ix (idx b j) (idx b v)) (idx b j) (idx b z)=
      ParityMachine.put σ.ix (idx b j) (idx b z):=by
    funext i;unfold ParityMachine.put;split <;>rfl
  simp only [wr,eq]

theorem choose (L:Lines b pc (code pc) prog) (g:Slot pc a (.branch (lookup k) .zero (pc+t)))
    (cfg:Const H.env) (cur:atReg H.env .old z) (ok:k=15 ∨ k=16)
    (inv:get H.main .gram 8 12 z=i) {cond:Prop} [Decidable cond]
    (active:get H.main .gram 8 k i=bit (decide cond)):
    Go C I prog pc a (if cond then a+1 else t) σ σ H H (68+2*k):=by
  have base:=Eval.load (a:=.gram) (cfg.literal (h:=H.main) (8:Nat) (by decide))
    (cfg.literal (12:Nat) (by decide)) (var_read cur)
  rw [inv] at base
  have y:=Eval.load (a:=.gram) (cfg.literal (8:Nat) (by decide))
    (cfg.literal (k:Nat) (by omega)) base
  rw [active] at y
  have op:=Do.branch (C:=C) (I:=I) (σ:=go σ (pc+a)) (H:=H) (target:=pc+t) y zero_read
  have eq:chosen (go σ (pc+a)) H (bit (decide cond)) 0 (pc+t)=
      .step (atPC σ H (pc+(if cond then a+1 else t))):=by
    by_cases h:cond <;>simp [chosen,bit,h,atPC,next,go,idx_eq (sz L g),Nat.add_assoc]
  rw [Int.natCast_zero,eq] at op
  refine .one ?_
  unfold Tick Native.fetch atPC
  change Do C I (go σ (pc+a)) H (prog.getD (idx b (pc+a)).val _) _ _
  rw [idx_eq (sz L g),entry L g]
  rcases ok with rfl|rfl <;>exact op

theorem adjust (L:Lines b pc (code pc) prog) (lo:27≤j) (sj:Small b j) (sv:Small b 66)
    (dest:index σ 23=j) (row:index σ 25=0↔i∈s.desk.shelf.rows) (zero:index σ 26=0)
    (value:z≤3):
    ∃q,Go C I prog pc 16 19 (wr σ j z) (wr σ j (if i∈s.desk.shelf.rows then z+1 else z))
      H H q ∧ q≤2:=by
  have keep (d:Nat) (l:d≤26):index (wr σ j z) d=index σ d:=by
    rw [read sj (sv.down (by omega)) (sv.down (by omega)),ite_eq_right (by omega)]
  have u:=test (C:=C) (I:=I) (σ:=wr σ j z) (H:=H) (a:=16) (t:=18)
    (dst:=.reg 25) (src:=.reg 26) L ⟨by decide,rfl⟩ (keep 25 (by decide)) ((keep 26 (by decide)).trans zero)
  by_cases r:i∈s.desk.shelf.rows
  · rw [ite_eq_left r]
    rw [ite_eq_left (Nat.le_of_eq (row.mpr r))] at u
    have p:=(keep 23 (by decide)).trans dest
    have val:labelAt (wr σ j z) (.ptr 23)=z:=by
      rw [deref p,read sj (sv.down (by omega)) sj,ite_eq_left rfl]
    have t:=inc (C:=C) (I:=I) (H:=H) (a:=18) (dst:=.ptr 23) (src:=.ptr 23) L ⟨by decide,rfl⟩ (ptr p) val
    rw [overwrite] at t
    exact ⟨2,u.cat t,by decide⟩
  rw [ite_eq_right r]
  rw [ite_eq_right (show ¬index σ 25≤0 by have:=mt row.mp r;omega)] at u
  exact ⟨2,u.cat (jump (a:=17) (t:=19) L ⟨by decide,rfl⟩),by decide⟩

structure Colors (h:Mem b) (s:Frontline F P) (i z:Nat):Prop where
  inv:get h .gram 8 12 z=i
  plus:get h .gram 8 15 i=bit (decide (s.desk.s.g.role i=.plus))
  idle:get h .gram 8 16 i=bit (decide (s.desk.s.g.role i=.idle))

theorem dye (L:Lines b pc (code pc) prog) (lo:27≤j) (sj:Small b j)
    (dest:index σ 23=j) (row:index σ 25=0↔i∈s.desk.shelf.rows) (zero:index σ 26=0)
    (cfg:Const H.env) (cur:atReg H.env .old z) (colors:Colors H.main s i z) :
    ∃q,Go C I prog pc 10 19 σ (wr σ j (flag s i)) H H q ∧ q≤204:=by
  have p:=choose (C:=C) (I:=I) (σ:=σ) (a:=10) (t:=13) (k:=15)
    L ⟨by decide,rfl⟩ cfg cur (by decide) colors.inv colors.plus
  unfold flag
  split
  next good=>
    rw [ite_eq_left good] at p
    obtain ⟨q,f,b⟩:=adjust (C:=C) (I:=I) (H:=H) (z:=3) L lo sj cfg.space dest row zero (by decide)
    exact ⟨_,((p.cat (konst (a:=11) (z:=3) (dst:=.ptr 23) L ⟨by decide,rfl⟩ (ptr dest))).cat
      (jump (a:=12) (t:=16) L ⟨by decide,rfl⟩)).cat f,by omega⟩
  next no=>
    rw [ite_eq_right no] at p
    have q:=p.cat (konst (a:=13) (z:=0) (dst:=.ptr 23) L ⟨by decide,rfl⟩ (ptr dest))
    have v:=choose (C:=C) (I:=I) (σ:=wr σ j 0) (a:=14) (t:=19) (k:=16)
      L ⟨by decide,rfl⟩ cfg cur (by decide) colors.inv colors.idle
    split
    next idle=>
      rw [ite_eq_left idle] at v
      have h:index (wr σ j 0) 23=j:=by
        rw [read sj small_zero (cfg.space.down (by decide)),ite_eq_right (by omega),dest]
      have k:=konst (a:=15) (z:=1) (C:=C) (I:=I) (H:=H) (dst:=.ptr 23) L ⟨by decide,rfl⟩ (ptr h)
      rw [overwrite] at k
      obtain ⟨_,f,b⟩:=adjust (C:=C) (I:=I) (H:=H) (z:=1) L lo sj cfg.space dest row zero (by decide)
      exact ⟨_,((q.cat v).cat k).cat f,by omega⟩
    next neg=>
      rw [ite_eq_right neg] at v
      exact ⟨_,q.cat v,by decide⟩

#print axioms dye
end WordRAM.Native.Low32.Deck
