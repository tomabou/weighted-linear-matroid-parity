import WordAuditSweepVisit
namespace WordAudit.Sweep
open Lean.Grind ParityCode ParityMachine ParityRectRun
open WordRAM WordRAM.Native WordRAM.Native.Low32 WordRAM.Ordinary
open Chrono.Tint (Reads load)
open RollCode (Tape pack setI)
open Probe (index Lines)
open WordRAM.FieldCPU (state)
open WordRAM.FieldCPU.DonorScan.Deck (Site)
open Flat.Trie (Tree Fixed convert route costAt)
open WordAudit.Schur (patch)
open WordBootCursor (write write_read)
open WordBootGate (save)
set_option maxHeartbeats 1200000
set_option maxRecDepth 7100
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {b f N D B n pc r i j k:Nat} {X Y:Tape F} {ctrl:Ctrl F P} {H J:File b} {e:Expr}
  {C:Codec F f} {I:InputROM b f} {prog:List Native.Code}
  {σ τ:State b f}
open PortChart.Exit.Sweeper (Cue)
open StencilRelink (Buffer Frame)
open FieldCPU (Start env)
open StencilShearOne (fee cmd)
variable {S T:FiveStore.Store F} {tab:TensorBlocks.Table} {q:Cue}
  {w ret:Nat} {u:Input F P} {sc:Scalars P} {weights:Ix b→Word b}
open WordAudit.Pairs.Build (at8)
variable {stop:Nat}
open ForestLine.Executable PortChart.Exit
open PortChart.Exit.Sweeper (Visit Pass)
open WordAudit.Schur (field)
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {s y z:Frontline F P} {book:Books P}
  {name:Nat→Nat} {xs:List Nat} {a top:Nat}

def finish (H:File b) (j:Nat):=save H .ti (j+1:Nat)

theorem advance (C:Codec F f) (I:InputROM b f) (loc:Layout b tab pc stop prog)
    (p:Cursor H N j) (v:Small b (j+1)):
    ∃k,Run C I prog (state C H (pack ctrl X (pc+62)))
      (.step (state C (finish H j) (pack ctrl X (pc+1)))) k ∧
      k≤11 ∧ Cursor (finish H j) N (j+1):=by
  have site:Site prog b (pc+60) (tail tab pc):=loc.unit.right
  have op:Node prog (pc+62) (.compute false .ti (Ingest.inc .ti)):=
    site.line 2 (show 2<4 by decide)
  have go:Node prog (pc+63) (.branch .zero .zero (pc+1)):=
    site.line 3 (show 3<4 by decide)
  have read:Reads H.main H.env (Ingest.inc .ti) (j+1:Nat):=
    (Reads.reg p.pos).added (.reg p.one) (nat_fits v)
  obtain ⟨k,a,h⟩:=setSigned (C:=C) (I:=I) (ctrl:=ctrl) (X:=X)
    (loc.fit.down (by omega)) op read
  obtain ⟨l,r,t⟩:=hop (C:=C) (I:=I) (ctrl:=ctrl) (X:=X) (H:=finish H j)
    (loc.fit.down (by omega)) go
  change k≤3+2 at h
  exact ⟨_,a.append r,by omega,⟨p.one,p.neg,p.space⟩,p.dim,one_bound v⟩

def Plan (h:Mem b) (j:Nat) (xs:List Nat):Prop:=
  get h .gram 8 31 0=(j+xs.length:Nat) ∧
    ∀k i:Nat,xs[k]?=some i→get h .gram 8 30 (j+k)=i

theorem Plan.rest (p:Plan H.main j (i::xs)) (e:Kept H J):
    Plan (finish J j).main (j+1) xs:=by
  change Plan J.main _ _
  rw [e.main];unfold Plan;constructor
  · rw [p.1,List.length_cons];congr 1;omega
  intro k t h
  rw [show j+1+k=j+(k+1) by omega]
  exact p.2 (k+1) t h

theorem Plan.test (p:Plan H.main j xs) (a:Cursor H N j):
    Reads H.main H.env remaining xs.length ∧ Small b (j+xs.length):=by
  have r:Reads H.main H.env count (j+xs.length:Nat):=
    field a.toConst 31 (by decide) (i:=0) Reads.zero p.1
  have h:=Reads.diff a.toConst r (Reads.reg a.pos) (small r) a.pos.small
  rw [show ((j+xs.length:Nat):Int)-j=xs.length by omega] at h
  exact ⟨h,small r⟩

theorem guard (C:Codec F f) (I:InputROM b f) (loc:Layout b tab pc stop prog)
    (p:Plan H.main j xs) (a:Cursor H N j):
    ∃k,Run C I prog (state C H (pack ctrl X (pc+1)))
       (.step (state C H (pack ctrl X (if xs=[] then stop else pc+2)))) k ∧
       k≤load remaining+5:=by
  have test:Node prog (pc+1) (.branch remaining .zero stop):=
    loc.unit.line 1 (show 1<64 by decide)
  apply splitAt (loc.fit.down (by omega)) test (p.test a).1
  cases xs <;>simp

#print axioms advance
#print axioms guard
end WordAudit.Sweep
