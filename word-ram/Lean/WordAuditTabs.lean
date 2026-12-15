import WordAuditShade
namespace WordAudit.Nest
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open Reopen (tip)
open Reopen.Gauge (Docket)
open WordRAM WordRAM.Native WordRAM.Native.Low32
open Ingest (dir bit)
open WordWide (lit)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option maxRecDepth 4000
variable {P:Type} [IntModule P] [LE P] [DecidableLE P] [DecidableEq P]
    [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
    {w:Books P} {i j k l n b m d p q r N:Nat} {xs ys:List Nat}
    {ρ:Env b} {h a y s t:Mem b} {z:Int}


structure State (ρ:Env b) (N k:Nat) :Prop extends Const ρ where
  width:atReg ρ .width N
  parent:atReg ρ .dig k

structure Tabs (h:Mem b) (N:Nat) (w:Books P):Prop where
  all:Chrono.Index h N w
  sides:∀j∈w.cs,(w.link j).1<N ∧ (w.link j).2<N
  count:get h .gram 5 0 9=w.cs.length
  key:∀i j:Nat,w.cs[i]?=some j→get h .gram 14 2 i=j

theorem Tabs.sm (v:Tabs h N w) (m:j∈w.cs) : Small b j:=by
  obtain ⟨i,mi⟩:=List.mem_iff_getElem?.mp m
  have ok:Fits b j:=by rw [←v.key i j mi];exact Subtype.property _
  exact ok

theorem Tabs.transport (v:Tabs h N w) (sm:Small b 66) (u:Kept h a) : Tabs a N w:=by
  refine ⟨⟨?_,?_,?_⟩,v.sides,?_,?_⟩
  · intro j mj
    exact (u.block 2 (sm.down (by decide)) j (v.sm mj) (.inl (by decide)) 0).trans (v.all.first _ mj)
  · intro j mj
    exact (u.block 2 (sm.down (by decide)) j (v.sm mj) (.inl (by decide)) 1).trans (v.all.last _ mj)
  · intro j mj i mi
    exact (u.block 7 (sm.down (by decide)) j (v.sm mj) (.inl (by decide)) _).trans (v.all.bits _ mj _ mi)
  · exact (u.block 5 (sm.down (by decide)) 0 small_zero (.inl (by decide)) _).trans v.count
  intro i j hit
  exact (u.block 14 (sm.down (by decide)) 2 (sm.down (by decide)) (.inl (by decide)) _).trans
    (v.key i j hit)

def tally:=Expr.load .gram (lit 5) .zero (lit 9)
def current:=Expr.load .gram (lit 14) (lit 2) (.reg .outer)
def left:=Expr.load .gram (lit 2) current .zero
def right:=Expr.load .gram (lit 2) current (lit 1)
def has (e:Expr):=Expr.load .gram (lit 7) (.reg .dig) e
def old:=Expr.load .gram (lit 8) (lit 22) (.add left (.reg .scale))
def check:=Expr.test (has left) .zero (.test (has right) .zero (.test old (.reg .labels) .zero))

theorem observe (v:Tabs h N w) (c:Const ρ) (slot:atReg ρ .outer i) (key:w.cs[i]?=some j) :
    Eval h ρ current j 36:=by
  rw [←v.key _ _ key]
  exact .load (c.literal 14 (by decide)) (c.literal 2 (by decide)) (var_read slot)

theorem fork (v:Tabs h N w) (c:State ρ N k) (slot:atReg ρ .outer i) (key:w.cs[i]?=some j)
    (mk:k∈w.cs) (mark:Axis h N (shield w k xs)) :
    Eval h ρ (has left) (bit (w.sets k (w.link j).1)) 60 ∧
    Eval h ρ (has right) (bit (w.sets k (w.link j).2)) 62 ∧
    Eval h ρ old (bit (shield w k xs (w.link j).1)) 108:=by
  have mj:=List.mem_of_getElem? key
  obtain ⟨p,q⟩:=v.sides _ mj
  have label:=observe v c.toConst slot key
  have a:Eval h ρ left (dir (w.link j).1) 43:=by
    rw [←v.all.first _ mj]
    exact .load (c.literal 2 (by decide)) label zero_read
  have r:Eval h ρ right (dir (w.link j).2) 45:=by
    rw [←v.all.last _ mj]
    exact .load (c.literal 2 (by decide)) label (c.literal 1 (by decide))
  refine ⟨?_,?_,?_⟩
  · rw [←v.all.bits _ mk _ p]
    exact .load (c.literal 7 (by decide)) (var_read c.parent) a
  · rw [←v.all.bits _ mk _ q]
    exact .load (c.literal 7 (by decide)) (var_read c.parent) r
  have eq:(dir (w.link j).1:Int)+ -1=(w.link j).1:=by unfold dir;omega
  have dec:=Eval.add a (var_read c.neg) (by rw [eq];exact nat_fits (c.width.small.down (Nat.le_of_lt p)))
  rw [eq] at dec
  rw [←mark _ p]
  exact .load (c.literal 8 (by decide)) (c.literal 22 (by decide)) dec

def flag (v:Bool):Nat:=if v then 1 else 0

theorem execute (v:Tabs h N w) (c:State ρ N k) (slot:atReg ρ .outer i) (key:w.cs[i]?=some j)
    (mk:k∈w.cs) (mark:Axis h N (shield w k xs)) (d:Docket w) (ord:w.cs=xs++j::ys) :
    ∃q,Eval h ρ check (flag (asks w k j)) q ∧ q≤234:=by
  obtain ⟨a,b',r⟩:=fork v c slot key mk mark
  rw [←probe_eq d mk ord,probe]
  cases p:w.sets k (w.link j).1
  · rw [p] at a
    exact ⟨_,.yes a zero_read,by decide⟩
  rw [p] at a
  cases q:w.sets k (w.link j).2
  · rw [q] at b'
    exact ⟨_,.no a (by decide) (.yes b' zero_read),by decide⟩
  rw [q] at b'
  cases t:shield w k xs (w.link j).1
  · rw [t] at r
    exact ⟨_,.no a (by decide) (.no b' (by decide) (.yes r (var_read c.one))),by decide⟩
  rw [t] at r
  exact ⟨_,.no a (by decide) (.no b' (by decide) (.no r (by decide) zero_read)),by decide⟩

#print axioms execute
end WordAudit.Nest
