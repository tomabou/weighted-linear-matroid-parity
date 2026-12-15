import WordAuditSweepForest
namespace WordAudit.Sweep.Forest
open Lean.Grind ParityCode ParityPrice ParityMachine ParityRectRun
open ForestLine.Executable PortChart.Exit
open WordRAM WordRAM.Native WordRAM.Native.Low32 WordRAM.Ordinary
open Chrono.Tint (Reads load)
open RollCode (Tape pack)
open WordRAM.FieldCPU (state)
open WordRAM.FieldCPU.DonorScan.Deck (Site)
open WordBootGate (save)
open WordAudit.Pairs.Build (at8)
open WordAudit.Schur (field)
open WordWide (lit)
open Ingest (bit inc)
open Sweeper (Visit Pass lane)
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f N D B n pc r i j k m d:Nat} {X:Tape F} {ctrl:Ctrl F P} {H J:File b} {e:Expr}
  {h u₀:Mem b} {ρ:Env b}
  {C:Codec F f} {I:InputROM b f} {prog:List Native.Code}
  {u:Input F P} {sc:Scalars P} {s:Frontline F P} {w:Books P}
  {name:Nat→Nat} {xs ys zs path seen:List Nat}

local notation "o" => (Expr.reg Reg.old)
variable {A:File b}

structure Stored (A H:File b) (N r:Nat) (xs path:List Nat):Prop where
  regs:At H N r xs.length path.length
  aux:H.aux=A.aux
  record:Done A.main H.main N xs
  stack:Stack H.main path

def lifted (H:File b) (k i:Nat):=
  save (modify H (insert H.main 33 k i)) .dig (k+1:Nat)

theorem up (C:Codec F f) (I:InputROM b f)
    (loc:Site prog b pc (code pc)) (p:Stored A H N r xs path)
    (read:atReg H.env .old i) (fit:Small b (path.length+1)):
    passage C I prog ctrl X (pc+9) H (pc+11) (lifted H path.length i) 93 ∧
      Stored A (lifted H path.length i) N r xs (i::path) ∧
      atReg (lifted H path.length i).env .old i:=by
  have sz:=siteRoom loc
  let U:=modify H (insert H.main 33 path.length i)
  have a:=p.regs
  have h:passage C I prog ctrl X (pc+9) H (pc+10) U 88:=
    putCell (d:=33) (x:=o) (e:=.reg .dig) (sz.down (by omega))
      (loc.line 9 (show 9<24 by decide)) a.toConst (by decide) (.reg a.top) (.reg read)
  have step:Reads U.main U.env (inc .dig) (path.length+1:Nat):=
    (Reads.reg a.top).added (.reg a.one) (nat_fits fit)
  have b₀:passage C I prog ctrl X (pc+10) U (pc+11) (lifted H path.length i) 5:=
    setSigned (dst:=.dig) (sz.down (by omega)) (loc.line 10 (show 10<24 by decide)) step
  obtain ⟨d,e⟩:=push p.record p.stack a.space read.small (fit.down (by omega))
  exact ⟨h.trans b₀,⟨⟨⟨⟨⟨a.one,a.neg,a.space⟩,a.dim,a.pos⟩,a.len⟩,one_bound fit⟩,p.aux,d,e⟩,read⟩

structure Climb (A H:File b) (N r:Nat) (s:Frontline F P) (xs path:List Nat) (i:Nat):Prop where
  atStack:Stored A H N r xs (i::path)
  data:atReg H.env .old i
  pending:Pending s r xs (i::path)

def upRate:=load (select o)+load (prev o)+load (at8 32 o)+130

inductive Choice (A:File b) (N r:Nat) (s:Frontline F P) (xs path:List Nat) (i:Nat):File b→Nat→Prop
  | endAt {H:File b} (p:Stored A H N r xs (i::path)) (done:rooted s xs i):Choice A N r s xs path i H 14
  | rising {H:File b} {j:Nat} (p:Stored A H N r xs (i::path))
      (read:atReg H.env .old j) (edge:Sweeper.stage s i=some j) (no:j∉xs):
      Choice A N r s xs path i H 9

theorem choose (C:Codec F f) (I:InputROM b f) (loc:Site prog b pc (code pc))
    (info:Installed A.main N s name) (a:Station sc u s w) (p:Climb A H N r s xs path i):
    ∃J k,passage C I prog ctrl X (pc+11) H (pc+k) J (upRate-93) ∧
      Choice A N r s xs path i J k:=by
  have bnd:=siteRoom loc
  have regs:=p.atStack.regs
  have fresh:=p.atStack.record.patch.retain regs.space info
  have mem:=(p.pending.chain.valid a).1 List.mem_cons_self
  have t:=fresh.test regs.toConst regs.dim (.reg p.data) mem a
  have cmp:Node prog (pc+11) (.branch (select o) .zero (pc+14)):=
    loc.line 11 (show 11<24 by decide)
  cases e:Sweeper.stage s i with
  | none=>
    rw [e] at t
    have done:rooted s xs i:=by intro k d;rw [e] at d;contradiction
    have cmp₁:passage C I prog ctrl X (pc+11) H (pc+14) H (load (select o)+5):=
      splitAt (bnd.down (by omega)) cmp t (ite_eq_left (by decide))
    exact ⟨_,_,cmp₁.le (by unfold upRate;omega),.endAt p.atStack done⟩
  | some j=>
    rw [e] at t
    have cmp₁:passage C I prog ctrl X (pc+11) H (pc+12) H (load (select o)+5):=
      splitAt (bnd.down (by omega)) cmp t (ite_eq_right (show ¬(1:Int)≤0 by decide))
    have key:=(Sweeper.stageEq.mp e).1
    have active:=a.armed.ready.live
    have member:=active.live (active.book.parent _ _ key.1 key.2.1).1
    have near:=info.size _ member
    have buf:=fresh.previous regs.toConst (.reg p.data) mem key.1
    rw [key.2.1] at buf
    let J:=save H .old j
    have step:passage C I prog ctrl X (pc+12) H (pc+13) J (load (prev o)+2):=
      setSigned (dst:=.old) (bnd.down (by omega)) (loc.line 12 (show 12<24 by decide)) buf
    have next:Stored A J N r xs (i::path):=
      ⟨⟨⟨⟨⟨regs.one,regs.neg,regs.space⟩,regs.dim,regs.pos⟩,regs.len⟩,regs.top⟩,
        p.atStack.aux,p.atStack.record,p.atStack.stack⟩
    have old:atReg J.env .old j:=one_bound (regs.dim.small.down (Nat.le_of_lt near))
    have seen:Reads J.main J.env (at8 32 o) (bit (decide (j∈xs))):=by
      rw [←next.record.seen _ near]
      refine .raw (.load (next.regs.literal _ (by decide)) (next.regs.literal _ (by decide))
        (var_read old)) (Nat.le_refl _)
    have test:Node prog (pc+13) (.branch (at8 32 o) .zero (pc+9)):=
      loc.line 13 (show 13<24 by decide)
    by_cases y:j∈xs
    · have yes:passage C I prog ctrl X (pc+13) J (pc+14) J (load (at8 32 o)+5):=
        splitAt (bnd.down (by omega)) test seen (ite_eq_right (by simp [bit,y]))
      have done:rooted s xs i:=by intro t et;rw [Option.some.inj (et.symm.trans e)];exact y
      exact ⟨_,_,((cmp₁.trans step).trans yes).le (by unfold upRate;omega),.endAt next done⟩
    have no:passage C I prog ctrl X (pc+13) J (pc+9) J (load (at8 32 o)+5):=
      splitAt (bnd.down (by omega)) test seen (ite_eq_left (by simp [bit,y]))
    exact ⟨_,_,((cmp₁.trans step).trans no).le (by unfold upRate;omega),.rising next old e y⟩

#print axioms choose
end WordAudit.Sweep.Forest
