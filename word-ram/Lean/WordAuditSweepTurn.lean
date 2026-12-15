import WordAuditSweepDiscover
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

theorem inspect (C:Codec F f) (I:InputROM b f) (loc:Site prog b pc (code pc))
    (info:Installed A.main N s name) (a:Station sc u s w)
    (active:Chrono.Present A.main N s.desk.shelf.axes)
    (p:Base A H N r s xs) (small:r<N):
    ∃J,∃ys:List Nat,passage C I prog ctrl X (pc+4) H (pc+21) J
      (132+(ys.length-xs.length)*rate) ∧ Base A J N r s ys ∧ xs⊆ys ∧
      (r∈s.desk.shelf.axes → r∈ys):=by
  have bnd:=siteRoom loc
  have t:Node prog (pc+4) (.branch (at8 3 (.reg .ti)) .zero (pc+21)):=
    loc.line 4 (show 4<24 by decide)
  have c:=p.regs
  have test:Reads H.main H.env (at8 3 (.reg .ti)) (if r∈s.desk.shelf.axes then 1 else 0):=by
    rw [←active _ small,←p.record.patch.eq c.space 3 (by decide)]
    exact .raw (.load (c.literal _ (by decide)) (c.literal _ (by decide)) (var_read c.pos))
      (Nat.le_refl _)
  by_cases m:r∈s.desk.shelf.axes
  · rw [ite_eq_left m] at test
    have visit:passage C I prog ctrl X (pc+4) H (pc+5) H 31:=
      splitAt (bnd.down (by omega)) t test (ite_eq_right (by decide))
    have e:Node prog (pc+5) (.branch (at8 32 (.reg .ti)) .zero (pc+7)):=
      loc.line 5 (show 5<24 by decide)
    have chk:Reads H.main H.env (at8 32 (.reg .ti)) (bit (decide (r∈xs))):=by
      rw [←p.record.seen _ small]
      exact .raw (.load (c.literal _ (by decide)) (c.literal _ (by decide)) (var_read c.pos))
        (Nat.le_refl _)
    by_cases l:r∈xs
    · have skip:passage C I prog ctrl X (pc+5) H (pc+6) H 89:=
        splitAt (bnd.down (by omega)) e chk (ite_eq_right (by simp [bit,l]))
      have next:passage C I prog ctrl X (pc+6) H (pc+21) H 6:=
        hop (bnd.down (by omega)) (loc.line 6 (show 6<24 by decide))
      exact ⟨H,xs,(visit.trans (skip.trans next)).le (by omega),p,List.Subset.refl _,fun _=>l⟩
    have add:passage C I prog ctrl X (pc+5) H (pc+7) H 89:=
      splitAt (bnd.down (by omega)) e chk (ite_eq_left (by simp [bit,l]))
    obtain ⟨J,ys,run,post,sub,m'⟩:=discover (ctrl:=ctrl) (X:=X) C I loc info a p m l
    exact ⟨J,ys,(visit.trans (add.trans run)).le (by omega),post,sub,fun _=>m'⟩
  rw [ite_eq_right m] at test
  have skip:passage C I prog ctrl X (pc+4) H (pc+21) H 31:=
    splitAt (bnd.down (by omega)) t test (ite_eq_left (by decide))
  exact ⟨H,xs,skip.le (by omega),p,List.Subset.refl _,fun y=>False.elim (m y)⟩

theorem turn (C:Codec F f) (I:InputROM b f) (loc:Site prog b pc (code pc))
    (info:Installed A.main N s name) (a:Station sc u s w)
    (active:Chrono.Present A.main N s.desk.shelf.axes)
    (p:Base A H N r s xs) (small:r<N):
    ∃J,∃ys:List Nat,passage C I prog ctrl X (pc+3) H (pc+3) J
      (153+(ys.length-xs.length)*rate) ∧ Base A J N (r+1) s ys ∧ xs⊆ys ∧
      (r∈s.desk.shelf.axes → r∈ys):=by
  have bnd:=siteRoom loc
  have c:=p.regs
  have read:Reads H.main H.env left ((N:Int)-r):=
    Reads.diff c.toConst (.reg c.dim) (.reg c.pos) c.dim.small c.pos.small
  have look:passage C I prog ctrl X (pc+3) H (pc+4) H 10:=
    splitAt (bnd.down (by omega)) (loc.line 3 (show 3<24 by decide)) read (ite_eq_right (by omega))
  obtain ⟨V,ys,run,post,sub,m⟩:=inspect (ctrl:=ctrl) (X:=X) C I loc info a active p small
  let J:=save V .ti (r+1:Nat)
  have d:=post.regs
  have sv:=c.dim.small.down (show r+1≤N from small)
  have up:Reads V.main V.env (inc .ti) (r+1:Nat):=(Reads.reg d.pos).added (.reg d.one) (nat_fits sv)
  have incAt:passage C I prog ctrl X (pc+21) V (pc+22) J 5:=
    setSigned (dst:=.ti) (bnd.down (by omega)) (loc.line 21 (show 21<24 by decide)) up
  have next:passage C I prog ctrl X (pc+22) J (pc+3) J 6:=
    hop (bnd.down (by omega)) (loc.line 22 (show 22<24 by decide))
  exact ⟨J,ys,(look.trans (run.trans (incAt.trans next))).le (by omega),
    ⟨⟨⟨⟨d.one,d.neg,d.space⟩,d.dim,one_bound sv⟩,d.len⟩,post.aux,post.record,post.pre⟩,sub,m⟩

#print axioms turn
end WordAudit.Sweep.Forest
