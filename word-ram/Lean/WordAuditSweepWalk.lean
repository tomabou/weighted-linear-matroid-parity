import WordAuditSweepTurn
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

def clean (h:Mem b) (i:Nat) (u₀:Mem b):Prop:=
  Patch h u₀ ∧ ∀j<i,get u₀ .gram 8 32 j=0

theorem clear (c:Const H.env) (dim:atReg H.env .terms N):
    ∃h,Exec H.main H.env wipe h (4+N*88) ∧ Done H.main h N []:=by
  have seed:clean H.main 0 H.main:=⟨.refl _,fun _ m=>False.elim (by omega)⟩
  have build : ∃h, Exec H.main H.env wipe h (4+N*88) ∧ clean H.main N h:=by
    apply GaugeClass.loop (c:=85) dim (fun j y=>clean H.main j y) seed
    intro j lt h p
    have cc:Const (WordRAM.bind H.env .inner j):=⟨c.one,c.neg,c.space⟩
    have ok:=dim.small.down (Nat.le_of_lt lt)
    refine ⟨_,.store (cc.literal _ (by decide)) (cc.literal _ (by decide)) (var_read (one_bound ok))
      .zero,p.1.keep (d:=32) (by decide) (by decide) j 0,?_⟩
    intro i mi
    rw [read_put _ _ _ (c.space.down (by decide)) (c.space.down (by decide)) (ok.down (show i≤j by omega))
      _ _ _ fits_zero]
    by_cases e:i=j
    · simp [e]
    rw [ite_eq_right (by omega)]
    exact p.2 i (by omega)
  obtain ⟨h,run,p,y⟩:=build
  exact ⟨h,run,p,by simpa only [List.not_mem_nil,decide_false,bit,Bool.false_eq_true,ite_false] using y,
    by simp⟩

def bill (N r m:Nat):=11+N*88+r*153+m*rate

theorem walk (C:Codec F f) (I:InputROM b f) (loc:Site prog b pc (code pc))
    (info:Installed A.main N s name) (a:Station sc u s w)
    (active:Chrono.Present A.main N s.desk.shelf.axes)
    (c:Const A.env) (dim:atReg A.env .terms N) (le:r≤N):
    ∃J,∃xs:List Nat,passage C I prog ctrl X pc A (pc+3) J (bill N r xs.length) ∧
      Base A J N r s xs ∧ ∀i<r,i∈s.desk.shelf.axes → i∈xs:=by
  induction r with
  | zero=>
    have bnd:=siteRoom loc
    obtain ⟨h,run,init⟩:=clear c dim
    let U:=modify A h
    let V:=save U .ti 0
    let W:=save V .tj 0
    have p₀:passage C I prog ctrl X pc A (pc+1) U (4+N*88+1):=
      command (bnd.down (by omega)) (loc.line 0 (show 0<24 by decide)) run
    have p₁:passage C I prog ctrl X (pc+1) U (pc+2) V 3:=
      setSigned (dst:=.ti) (bnd.down (by omega)) (loc.line 1 (show 1<24 by decide)) .zero
    have p₂:passage C I prog ctrl X (pc+2) V (pc+3) W 3:=
      setSigned (dst:=.tj) (bnd.down (by omega)) (loc.line 2 (show 2<24 by decide)) .zero
    have root:Prefix s []:=⟨by simp,by simp,by simp,by simp⟩
    refine ⟨W,[],(p₀.trans (p₁.trans p₂)).le ?_,⟨⟨⟨⟨c.one,c.neg,c.space⟩,dim,?_⟩,one_bound small_zero⟩,
      rfl,init,root⟩,fun _ lt=>False.elim (by omega)⟩
    · simp only [bill,List.length_nil,Nat.zero_mul];omega
    exact (show atReg V.env .ti 0 from one_bound small_zero)
  | succ i ih=>
    obtain ⟨H,xs,run,p,covered⟩:=ih (by omega)
    obtain ⟨J,ys,step,out,subset,cur⟩:=turn (ctrl:=ctrl) (X:=X) C I loc info a active p le
    refine ⟨J,ys,(run.trans step).le ?_,out,?_⟩
    · have l:=p.pre.unique.length_le_of_subset subset
      unfold bill
      rw [Nat.sub_mul,Nat.succ_mul]
      have m:=Nat.mul_le_mul_right rate l
      omega
    intro j m live
    by_cases e:j=i
    · subst j;exact cur live
    exact subset (covered j (by omega) live)

#print axioms walk
end WordAudit.Sweep.Forest
