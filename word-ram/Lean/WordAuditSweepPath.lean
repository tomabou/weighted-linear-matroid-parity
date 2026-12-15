import WordAuditSweepActual
import WordAuditSweepCanonical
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

def rooted (s:Frontline F P) (xs:List Nat) (i:Nat):Prop:=
  ∀r,Sweeper.stage s i=some r → r ∈ xs

structure Prefix (s:Frontline F P) (xs:List Nat):Prop where
  nodes:xs⊆s.desk.shelf.axes
  unique:xs.Nodup
  sorted:xs.Pairwise (Canonical.before s)
  closed:∀i∈xs,rooted s xs i

theorem Prefix.extend (p:Prefix s xs) (m:i∈s.desk.shelf.axes) (u:i∉xs) (h:rooted s xs i):
    Prefix s (xs++[i]):=by
  constructor
  · intro j hj
    rcases List.mem_append.mp hj with y|y
    · exact p.nodes y
    rw [List.mem_singleton.mp y];exact m
  · refine List.nodup_append.mpr ⟨p.unique,by simp,?_⟩
    intro j hj k hk
    rw [List.mem_singleton.mp hk]
    exact fun eq=>u (eq ▸ hj)
  · refine List.pairwise_append.mpr ⟨p.sorted,by simp,?_⟩
    intro j hj k hk e
    rw [List.mem_singleton.mp hk] at e
    exact u (p.closed j hj i e)
  intro j hj k e
  apply List.mem_append_left
  rcases List.mem_append.mp hj with y|y
  · exact p.closed j y k e
  rw [List.mem_singleton.mp y] at e
  exact h k e

inductive Path (s:Frontline F P) (r:Nat):List Nat→Prop
  | root (m:r∈s.desk.shelf.axes):Path s r [r]
  | up {x y:Nat} {l:List Nat} (p:Path s r (x::l)) (e:Sweeper.stage s x=some y):
      Path s r (y::x::l)

theorem Path.valid (p:Path s r path) (a:Station sc u s w):
    path⊆s.desk.shelf.axes ∧ path.Pairwise (fun i j=>Sweeper.lane s i<Sweeper.lane s j):=by
  induction p with
  | root m=>exact ⟨by simpa using m,by simp⟩
  | @up x y l _ e ih=>
    have st:=(Sweeper.stageEq.mp e).1
    have edge:=a.armed.ready.live.book.parent _ _ st.1 st.2.1
    have mem:=a.armed.ready.live.live edge.1
    have lt:Sweeper.lane s y<Sweeper.lane s x:=edge.2.1
    refine ⟨List.cons_subset.mpr ⟨mem,ih.1⟩,List.pairwise_cons.mpr ⟨?_,ih.2⟩⟩
    intro j hj
    rcases List.mem_cons.mp hj with eq|m
    · rw [eq];exact lt
    exact Nat.lt_trans lt ((List.pairwise_cons.mp ih.2).1 j m)

theorem Path.unique (p:Path s r path) (a:Station sc u s w):path.Nodup:=
  (p.valid a).2.imp (fun l h=>Nat.ne_of_lt l (congrArg (Sweeper.lane s) h))

structure Pending (s:Frontline F P) (r:Nat) (xs path:List Nat):Prop where
  chain:Path s r path
  fresh:path.Disjoint xs

theorem Pending.extent (p:Pending s r xs path) (a:Station sc u s w) (seen:Prefix s xs)
    (bound:∀i∈s.desk.shelf.axes,i<N):path.length+xs.length≤N:=by
  have uq:(path++xs).Nodup:=List.nodup_append.mpr ⟨p.chain.unique a,seen.unique,
    fun i mi j mj eq=>p.fresh mi (eq.symm ▸ mj)⟩
  have sub:path++xs⊆List.range N:=by
    intro i hi
    apply List.mem_range.mpr
    exact bound _ ((List.mem_append.mp hi).elim
      (fun g=>(p.chain.valid a).1 g) (fun g=>seen.nodes g))
  simpa only [List.length_append,List.length_range] using uq.length_le_of_subset sub

theorem Pending.tail (p:Pending s r xs (i::j::path)) (a:Station sc u s w):
    Pending s r (xs++[i]) (j::path) ∧ rooted s (xs++[i]) j:=by
  have nodup:=(List.nodup_cons.mp (p.chain.unique a)).1
  cases p.chain with
  | up old e=>
    refine ⟨⟨old,?_⟩,?_⟩
    · intro t m k
      rcases List.mem_append.mp k with y|y
      · exact p.fresh (List.mem_cons_of_mem _ m) y
      exact nodup (List.mem_singleton.mp y ▸ m)
    intro k e'
    have ne:=Option.some.inj (e'.symm.trans e)
    exact List.mem_append_right _ (List.mem_singleton.mpr ne)

#print axioms Pending.tail
end WordAudit.Sweep.Forest
