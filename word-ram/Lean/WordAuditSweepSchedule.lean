import WordAuditSweepWalk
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

def charge (N:Nat):=bill N N N+98

structure Scheduled (A J:File b) (N:Nat) (s:Frontline F P) (xs:List Nat):Prop where
  plan:Plan J.main 0 xs
  topo:xs.Pairwise (Canonical.before s)
  perm:xs.Perm s.desk.shelf.axes
  fee:xs.length≤N
  frame:Patch A.main J.main
  aux:J.aux=A.aux
  ready:Const J.env
  dim:atReg J.env .terms N

theorem schedule (C:Codec F f) (I:InputROM b f) (loc:Site prog b pc (code pc))
    (info:Installed A.main N s name) (a:Station sc u s w)
    (active:Chrono.Present A.main N s.desk.shelf.axes)
    (c:Const A.env) (dim:atReg A.env .terms N):
    ∃J xs,passage C I prog ctrl X pc A (pc+24) J (charge N) ∧ Scheduled A J N s xs:=by
  obtain ⟨H,xs,run,p,all⟩:=walk (ctrl:=ctrl) (X:=X) C I loc info a active c dim (Nat.le_refl N)
  have ok:=p.regs
  have sz:=siteRoom loc
  have read:Reads H.main H.env left ((N:Int)-N):=
    Reads.diff ok.toConst (.reg ok.dim) (.reg ok.pos) ok.dim.small ok.pos.small
  have end₀:passage C I prog ctrl X (pc+3) H (pc+23) H 10:=
    splitAt (sz.down (by omega)) (loc.line 3 (show 3<24 by decide)) read (ite_eq_left (by omega))
  let J:=modify H (insert H.main 31 0 xs.length)
  have end₁:passage C I prog ctrl X (pc+23) H (pc+24) J 88:=
    putCell (d:=31) (x:=.reg .tj) (i:=0) (e:=.zero) (sz.down (by omega))
      (loc.line 23 (show 23<24 by decide)) ok.toConst (by decide) .zero (.reg ok.len)
  obtain ⟨fr,pl⟩:=close p.record c.space ok.len.small
  have perm:xs.Perm s.desk.shelf.axes:=(List.perm_ext_iff_of_nodup p.pre.unique
    a.armed.ready.live.sparse.1).mpr (fun i=>⟨fun m=>p.pre.nodes m,fun m=>all i (info.size i m) m⟩)
  have length:xs.length≤N:=by
    have sub:xs⊆List.range N:=fun i h=>List.mem_range.mpr (info.size i (p.pre.nodes h))
    simpa using p.pre.unique.length_le_of_subset sub
  refine ⟨J,xs,(run.trans (end₀.trans end₁)).le ?_,pl,p.pre.sorted,perm,length,fr,p.aux,
    ok.toConst,ok.dim⟩
  have l:=Nat.mul_le_mul_right rate length
  unfold charge bill
  omega

#print axioms schedule
end WordAudit.Sweep.Forest
