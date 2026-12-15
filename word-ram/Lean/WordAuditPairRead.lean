import WordAuditPairLaw
import WordAuditPairChain
namespace WordAudit.Schur
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordRAM WordRAM.Native WordRAM.Native.Low32
open Chrono.Tint (Reads load)
open WordWide (lit)
open WordAudit.Pairs.Build (at8 Gets pickLive linkAt back countLit)
open Nest (Tabs)
open Chrono.Tint.Entry (Wired)
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u:Input F P} {sc:Scalars P} {X:Frontline F P} {w:Books P}
  {k N b d i j:Nat} {name:Nat→Nat} {ρ:Env b} {h:Mem b} {e:Expr}

def keyExpr:=at8 27 .zero
def budExpr:=pickLive keyExpr true
def tipExpr:=pickLive keyExpr false
def area:=at8 0 budExpr
def via:=at8 4 area
def crown:=at8 19 area
def mate:=at8 10 tipExpr
def link (q:Nat):=back (linkAt keyExpr q)
def named (e:Expr):=at8 13 e

theorem field (c:Const ρ) (j:Nat) (hj:j≤33) (s:Reads h ρ e i) (v:get h .gram 8 j i=d):
    Reads h ρ (at8 j e) d:=by
  obtain ⟨n,r,p⟩:=s
  rw [←v]
  refine ⟨_,.load (c.literal _ (by decide)) (c.literal _ (by omega)) r,?_⟩
  rw [at8,load,show load (lit 8)=17 from rfl,countLit j hj];omega

theorem key (c:Const ρ) (v:get h .gram 8 27 0=k):Gets h ρ keyExpr k:=
  Pairs.Build.Gets.lane (i:=0) c (fun _ _=>Reads.zero) (by decide) (by decide) v

theorem rawLink (c:Const ρ) (a:Tabs h N w) (m:k∈w.cs) (v:get h .gram 8 27 0=k):
    Reads h ρ (link 0) (w.link k).1 ∧ Reads h ρ (link 1) (w.link k).2:=by
  have g:=key c v
  have first:Gets h ρ (linkAt keyExpr 0) (Ingest.dir (w.link k).1):=by
    intro h' fr
    obtain ⟨_,z,le⟩:=g _ fr
    rw [←a.all.first _ m,←fr.block 2 (c.space.down (by decide)) k (a.sm m) (.inl (by decide))]
    exact ⟨_,.load (c.literal 2 (by decide)) z zero_read,by
      change 5+_+1+1≤5+load keyExpr+1+1;omega⟩
  have last:Gets h ρ (linkAt keyExpr 1) (Ingest.dir (w.link k).2):=by
    intro h' fr
    obtain ⟨_,z,le⟩:=g _ fr
    rw [←a.all.last _ m,←fr.block 2 (c.space.down (by decide)) k (a.sm m) (.inl (by decide))]
    exact ⟨_,.load (c.literal 2 (by decide)) z (c.literal 1 (by decide)),by
      change 5+_+3+1≤5+load keyExpr+3+1;omega⟩
  exact ⟨Pairs.Build.Gets.down c first _ (.refl _),Pairs.Build.Gets.down c last _ (.refl _)⟩

structure Present (h:Mem b) (N:Nat) (X:Frontline F P) (w:Books P) (k:Nat) (name:Nat→Nat):Prop where
  key:get h .gram 8 27 0=k
  tabs:Tabs h N w
  alive:Chrono.Relay.Live h N X.desk.s
  wired:Wired h X.desk.s
  block:get h .gram 8 0 (w.stalk k)=(X.desk.s.g.block (w.stalk k)+1:Nat)
  fwd:∀i∈X.desk.shelf.axes,get h .gram 8 13 i=name i

theorem Present.unpack (z:Present h N X w k name) (c:Const ρ)
    (a:Station sc u X w) (mk:k∈w.cs) (pay:w.falling X.desk X.mark k=true):
    Reads h ρ budExpr (w.stalk k) ∧ Reads h ρ tipExpr (w.tip k) ∧
    Reads h ρ via (parent X w k) ∧ Reads h ρ crown (gate X w k):=by
  have b:Reads h ρ budExpr (w.stalk k):=Pairs.Build.Gets.link c z.tabs (Schur.key c z.key) mk true _ (.refl _)
  have t:Reads h ρ tipExpr (w.tip k):=Pairs.Build.Gets.link c z.tabs (Schur.key c z.key) mk false _ (.refl _)
  have vis:=field c 0 (by decide) b z.block
  have plus:=(a.flag mk pay).2
  have prev:=z.alive.valid (w.stalk k) plus
  have hit:X.desk.s.prev (X.desk.s.g.block (w.stalk k))=some (parent X w k):=(a.returning mk pay).1
  rw [hit] at prev
  have eq:get h .gram 8 4 (X.desk.s.g.block (w.stalk k)+1)=parent X w k:=by
    rw [z.alive.toTable.read (z.alive.room (w.stalk k) plus)]
    exact congrArg (fun i:Nat=>(i:Int)) prev
  exact ⟨b,t,field c 4 (by decide) vis eq,field c 19 (by decide) vis (z.wired _ plus)⟩

structure Loaded (h:Mem b) (ρ:Env b) (d r p g:Nat):Prop where
  row:Reads h ρ (named (link 0)) d
  col:Reads h ρ (named (link 1)) r
  par:Reads h ρ (named via) p
  gate:Reads h ρ (named crown) g

theorem Present.loaded (z:Present h N X w k name) (c:Const ρ)
    (a:Station sc u X w) (mk:k∈w.cs) (pay:w.falling X.desk X.mark k=true) (cab:Cabinet X w):
    Loaded h ρ (name (w.link k).1) (name (w.link k).2)
      (name (parent X w k)) (name (gate X w k)):=by
  obtain ⟨hd,hr⟩:=links a mk
  obtain ⟨hp,hg⟩:=Shelf.places a.armed.ready.live.sparse (survived a mk pay cab).1
  obtain ⟨d,r⟩:=rawLink c z.tabs mk z.key
  obtain ⟨_,_,p,g⟩:=z.unpack c a mk pay
  exact ⟨field c 13 (by decide) d (z.fwd _ (List.mem_append_left _ hd)),
    field c 13 (by decide) r (z.fwd _ (List.mem_append_right _ hr)),
    field c 13 (by decide) p (z.fwd _ hp),field c 13 (by decide) g (z.fwd _ hg)⟩

#print axioms Present.loaded
end WordAudit.Schur
