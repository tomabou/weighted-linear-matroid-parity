import WordAuditCompact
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


def change:=Expr.test (.load .gram (lit 7) current (.add (.reg .ti) (.reg .labels)))
  (.load .gram (lit 8) (lit 22) (.reg .ti)) (.reg .labels)
def pick:=Cmd.both entry (fill change)
def reset:=Cmd.both (.store .gram (lit 8) (lit 24) .zero .zero) (fill .zero)

structure Record (h:Mem b) (N k:Nat) (w:Books P) (xs:List Nat):Prop where
  output:Output h (xs.filter (asks w k))
  cover:Axis h N (shield w k xs)

theorem clear (c:State ρ N k) (w:Books P) (h:Mem b) :
    ∃y q,Exec h ρ reset y q ∧ Kept h y ∧ Record y N k w [] ∧ q≤73+68*N:=by
  let a:=put h .gram 8 24 0 0
  have z:Exec h ρ (.store .gram (lit 8) (lit 24) .zero .zero) a 69:=
    .store (c.literal 8 (by decide)) (c.literal 24 (by decide)) zero_read zero_read
  have empty:Output a []:=
    ⟨written (c.space.down (by decide)) (c.space.down (by decide)) small_zero
      (nat_fits (small_zero (b:=b))),by simp⟩
  obtain ⟨y,q,run,frame,start,price⟩:=fill_ok (h:=a) (f:=shield w k []) (d:=1) (e:=.zero)
    c.toConst c.width (fun _ _ _ _=>⟨_,zero_read,by decide⟩)
  exact ⟨_,_,.both z run,(save _ _ (by decide) (by decide)).trans frame.toKept,
    ⟨empty.pass c.toConst frame,start⟩,by omega⟩

theorem changed (v:Tabs h N w) (c:State ρ N k) (slot:atReg ρ .outer i)
    (key:w.cs[i]?=some j) (marked:Axis h N (shield w k xs))
    (ord:w.cs=xs++j::ys) (d:Docket w) (mk:k∈w.cs) (yes:asks w k j=true) :
    ∃y q,Exec h ρ (fill change) y q ∧ Through h y ∧
       Axis y N (shield w k (xs++[j])) ∧ q≤4+187*N:=by
  rw [Nat.mul_comm 187 N]
  apply fill_ok (d:=120) c.toConst c.width
  intro t lt a front
  have e:=v.transport c.space front.toKept
  have r:Const (bind ρ .ti t):=⟨c.one,c.neg,c.space⟩
  have sm:=c.width.small.down (Nat.le_of_lt lt)
  have val:atReg (bind ρ .ti t) .ti t:=one_bound sm
  have idx:atReg (bind ρ .ti t) .outer i:=slot
  have address:Eval a (bind ρ .ti t) (.add (.reg .ti) (.reg .labels)) (dir t) 3:=by
    unfold dir
    rw [Int.natCast_add,Int.natCast_one]
    exact .add (var_read val) (var_read r.one) (by simpa using nat_fits (c.width.small.down lt))
  have bitAt:Eval a (bind ρ .ti t) (.load .gram (lit 7) current (.add (.reg .ti) (.reg .labels)))
      (bit (w.sets j t)) 55:=by
    rw [←e.all.bits _ (List.mem_of_getElem? key) _ lt]
    exact .load (r.literal 7 (by decide)) (observe e r idx key) address
  have prev:Eval a (bind ρ .ti t) (.load .gram (lit 8) (lit 22) (.reg .ti))
      (bit (shield w k xs t)) 64:=by
    rw [←marked t lt,←front.rest t sm (Nat.le_refl _)]
    exact .load (r.literal 8 (by decide)) (r.literal 22 (by decide)) (var_read val)
  rw [advance d mk ord,yes]
  cases eq:w.sets j t
  · rw [eq] at bitAt
    simp only [Bool.and_false,Bool.or_false]
    exact ⟨_,.yes bitAt prev,by decide⟩
  rw [eq] at bitAt
  simp only [Bool.and_true,Bool.or_true]
  exact ⟨_,.no bitAt (by decide) (var_read r.one),by decide⟩

theorem append (v:Tabs h N w) (c:State ρ N k) (slot:atReg ρ .outer i)
    (key:w.cs[i]?=some j) (r:Record h N k w xs) (ord:w.cs=xs++j::ys)
    (d:Docket w) (mk:k∈w.cs) (yes:asks w k j=true) :
    ∃y q,Exec h ρ pick y q ∧ Kept h y ∧
       Record y N k w (xs++[j]) ∧ q≤311+187*N:=by
  have count:Fits b w.cs.length:=by rw [←v.count];exact Subtype.property _
  have small:Small b ((xs.filter (asks w k)).length+1):=by
    have len:=List.length_filter_le (asks w k) xs
    have big:Small b w.cs.length:=count
    exact big.down (by rw [ord,List.length_append,List.length_cons];omega)
  obtain ⟨a,u,frame,data,rest⟩:=recording r.output c.toConst (observe v c.toConst slot key) small
  obtain ⟨y,q,run,keep,on,price⟩:=changed (v.transport c.space frame) c slot key
    (fun t lt=>(rest t).trans (r.cover _ lt)) ord d mk yes
  refine ⟨_,_,.both u run,frame.trans keep.toKept,⟨?_,on⟩,by omega⟩
  rw [List.filter_append,List.filter_cons,ite_eq_left yes,List.filter_nil]
  exact data.pass c.toConst keep

#print axioms clear
#print axioms append
end WordAudit.Nest
