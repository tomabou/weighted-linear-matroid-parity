import WordAuditSweepPatch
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

def store (d:Nat) (i v:Expr):Cmd:=.store .gram (lit 8) (lit d) i v
def wipe:=Cmd.loop .inner (.reg .terms) (store 32 (.reg .inner) .zero)
def left:Expr:=.add (.reg .terms) (.mul (.reg .scale) (.reg .ti))
def dec:Expr:=.add (.reg .dig) (.reg .scale)

def code (pc:Nat):List Native.Code:=[
  .execute false wipe,
  .compute false .ti .zero,
  .compute false .tj .zero,
  .branch left .zero (pc+23),
  .branch (at8 3 (.reg .ti)) .zero (pc+21),
  .branch (at8 32 (.reg .ti)) .zero (pc+7),
  .branch .zero .zero (pc+21),
  .compute false .old (.reg .ti),
  .compute false .dig .zero,
  .execute false (store 33 (.reg .dig) (.reg .old)),
  .compute false .dig (inc .dig),
  .branch (select (.reg .old)) .zero (pc+14),
  .compute false .old (prev (.reg .old)),
  .branch (at8 32 (.reg .old)) .zero (pc+9),
  .compute false .dig dec,
  .compute false .old (at8 33 (.reg .dig)),
  .execute false (store 30 (.reg .tj) (.reg .old)),
  .execute false (store 32 (.reg .old) (.reg .labels)),
  .compute false .tj (inc .tj),
  .branch (.reg .dig) .zero (pc+21),
  .branch .zero .zero (pc+14),
  .compute false .ti (inc .ti),
  .branch .zero .zero (pc+3),
  .execute false (store 31 .zero (.reg .tj))]

def passage (C:Codec F f) (I:InputROM b f) (prog:List Native.Code) (ctrl:Ctrl F P)
    (X:Tape F) (pc:Nat) (H:File b) (m:Nat) (J:File b) (n:Nat):Prop:=
  ∃k,Run C I prog (state C H (pack ctrl X pc))
      (.step (state C J (pack ctrl X m))) k ∧ k≤n

theorem passage.trans {K:File b} (a:passage C I prog ctrl X pc H i J n)
    (y:passage C I prog ctrl X i J j K m):passage C I prog ctrl X pc H j K (n+m):=by
  obtain ⟨_,u,x⟩:=a;obtain ⟨_,v,y⟩:=y
  exact ⟨_,u.append v,Nat.add_le_add x y⟩

theorem passage.le (a:passage C I prog ctrl X pc H i J n) (l:n≤m):
    passage C I prog ctrl X pc H i J m:=by
  obtain ⟨_,v,t⟩:=a;exact ⟨_,v,Nat.le_trans t l⟩

def modify (H:File b) (h:Mem b):File b:={H with main:=h}

theorem command {g:Cmd} (sp:Small b pc) (op:Node prog pc (.execute false g))
    (run:Exec H.main H.env g h k):
    passage C I prog ctrl X pc H (pc+1) (modify H h) (k+1):=by
  have act:=Do.execute (C:=C) (I:=I) (H:=H) (σ:=lower b C (pack ctrl X pc))
    (lane:=false) run
  refine ⟨_,.one ?_,Nat.le_refl _⟩
  unfold Native.Tick fetch
  change Do C I (lower b C (pack ctrl X pc)) H (prog.getD (idx b pc).val (.ordinary .abort)) _ _
  unfold Node at op
  rw [idx_eq sp,op]
  unfold onward next go at act
  simp only [lower,pack,idx_eq sp] at act
  exact act

theorem putCell {x:Expr} (sp:Small b pc) (op:Node prog pc (.execute false (store d e x)))
    (c:Const H.env) (l:d≤33) (a:Reads H.main H.env e i) (v:Reads H.main H.env x k):
    passage C I prog ctrl X pc H (pc+1) (modify H (insert H.main d i k))
      (load e+load x+86):=by
  obtain ⟨_,g,m⟩:=a;obtain ⟨_,y,t⟩:=v
  exact (command sp op (.store (c.literal _ (by decide)) (c.literal _ (by omega)) g y)).le
    (by omega)

structure EnvAt (H:File b) (N r n:Nat):Prop extends Cursor H N r where
  len:atReg H.env .tj n

structure At (H:File b) (N r n m:Nat):Prop extends EnvAt H N r n where
  top:atReg H.env .dig m

theorem siteRoom (l:Site prog b pc (code pc)):Small b (pc+24):=l.cap

#print axioms putCell
end WordAudit.Sweep.Forest
