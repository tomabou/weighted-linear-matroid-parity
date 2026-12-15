import WordFieldReturnCell
import WordFieldReturnFork
namespace WordAudit.Pairs.Scatter
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open PortEpoch.Physical.Sparse (bitReal doorBits)
open WordAudit.Foreign.Weave (response)
open WordAudit.Foreign.Notify (entry)
open WordOrbit.Address (axes)
open WordRAM WordRAM.Native WordRAM.Native.Low32
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {bill : Bill} {D E : Record}
  {b k d i j l N:Nat} {name:Nat→Nat} {M h:Mem b} {t:WordAudit.Tick F P} {δ:ParityPrice.Lex P}
local notation "Q" => (qtile u x k)

open Reopen (cabin cabin_iff)
open WordRAM.Native.Low32.Chrono.Tint (number)

open WordWide (lit)
open WordRAM.Native.Low32.Ingest (bit dir)
open WordRAM.Native.Low32.Chrono.Tint (Reads load iteE)
open WordAudit.Nest (Tabs Output)
open Build (at8 onChild pickLive Gets)
variable {ρ:Env b} {a' y' z':Mem b} {xs:List Nat} {g p d₀ n q:Nat} {e e₁:Expr} {v:Int}
variable {w:Books P} {js:List Nat} {rot:Bool}

open Chrono.Tint
variable {A:List Nat} {B:Bool} {S:Frontline F P} {L:List Nat}

open WordOrbit.Stamp (domain active)
open BoardCalendar BoardWalk
variable {s:Log F P} {pool cells:Nat→Roster} {xs₀:Legs} {y₀ r₀ g₀ p₀:Nat}

theorem actual (r:Realized sc u x k t)
    (tabs:Tabs M N x.book) (stack:Output M t.children.reverse)
    (sn:Small b N) (sz:Small b (g+grand u))
    (width:∀j∈t.children,Small b (g+(grand u+j)+1))
    (pr:Chrono.Present M N (remain u x k))
    (cur:Chrono.tracks M 0 N (Reply.mixed Q g x.pre.line)):
    Formula M N u x k g t (remain u x k):=by
  refine ⟨⟨tabs,stack,?_,?_,sn⟩,pr,fun m=>(away r m).2.1 rfl,cur,?_⟩
  · intro j mj;exact ((member r).mp (List.mem_reverse.mp mj)).key
  · intro j mj;exact (width j (List.mem_reverse.mp mj)).down (by omega)
  intro i mi
  rw [goal]
  split
  next live=>
    split
    next on=>
      obtain ⟨_,nt,_⟩:=away r live
      have a:=r.pre.state.mounted.st
      have slot:=a.splitCode r.sites.mem r.pre.state.even r.pre.state.mounted.stock.cab.top
        r.sites.car (a.rowOrder.mem_iff.mp (a.escrow.loc.scope _ r.sites.mem _ on)) on nt
      change SlotCode u x.book k ((Q).key i) at slot
      rcases slot with ⟨low,_⟩|⟨j,ch,eq⟩
      · exact sz.down (by omega)
      rw [eq];exact width j ((member r).mpr ch)
    next off=>
      have notin:i∉(Q).ports:=fun m=>off (r.sites.door.reach _ (Tiles.listed.mp m).1).2
      have v:=cur i mi
      have bad:¬(i∈(Q).ports ∧ i≠(Q).t):=fun q=>notin q.1
      rw [Reply.mixed,ite_eq_right bad] at v
      have sm:Fits b (number x.pre.line.desk i):=by rw [←v];exact Subtype.property _
      exact sm
  exact small_zero

open WordRAM.Ordinary
variable {f:Nat} {codec:Codec F f} {I:InputROM b f} {σ:State b f}
    {file:File b} {prog:List Code}

theorem exposed (r:Realized sc u x k t) (same:s.desk=x.pre.line.desk)
    (pay:Break (s.before (r.pre.state.mounted.st.shiftBoard δ) δ)
      (r.pre.state.mounted.st.shiftBoard δ) k r₀ g₀ r.sites.mem sc δ)
    (tabs:Tabs file.main (2*n) x.book) (stack:Output file.main t.children.reverse)
    (sz:Small b (s.offset+grand u))
    (width:∀j∈t.children,Small b (s.offset+(grand u+j)+1))
    (pr:Chrono.Present file.main (2*n) (remain u x k))
    (cur:Chrono.tracks file.main 0 (2*n) (Reply.mixed Q s.offset x.pre.line))
    (c:Params file.env u (2*n) s.offset k)
    (op:WordRAM.Native.fetch prog σ=.execute false repair):
    let B:=r.pre.state.mounted.st.shiftBoard δ
    let log:=(s.before B δ).openArm B k r.sites.mem δ Q pool r₀ p₀ xs₀
    let Z:=log.shade cells
    ∃out q,Run codec I prog ⟨σ,file⟩ (.step ⟨Ordinary.next σ,{file with main:=out}⟩) q ∧
      q≤11+n*(624+4800*t.children.length) ∧ Chrono.Frame file.main out 8 0 ∧
      Chrono.tracks out 0 (2*n) (number Z.desk) ∧ Z.desk.shelf.axes.Perm (remain u x k):=by
  intro B log Z
  have v:=actual r tabs stack c.lim.small sz width pr cur
  obtain ⟨y,q₀,go,l,fr,h₀⟩:=native v c r
  obtain ⟨perm,eq⟩:=agreement (pool:=pool) (xs₀:=xs₀) (p₀:=p₀) (cells:=cells) r same pay
  have label:goal u x k s.offset (remain u x k)=number Z.desk:=eq
  rw [label] at h₀
  rw [show 624+4800*t.children.length=2*rate t.children.length+4 by unfold rate;omega]
  refine ⟨y,q₀+1,.one ?_,by omega,fr,h₀,perm⟩
  unfold WordRAM.Native.Tick;rw [op];exact .execute go

#print axioms exposed
end WordAudit.Pairs.Scatter
