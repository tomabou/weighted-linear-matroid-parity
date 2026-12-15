import WordAuditPairChild
namespace WordAudit.Pairs.Build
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

open WordWide (lit)
open WordRAM.Native.Low32.Ingest (bit)
open WordRAM.Native.Low32.Chrono.Tint (Reads load)
open WordAudit.Nest (Tabs Axis Output shield)
variable {ρ:Env b} {a' y' z':Mem b} {xs:List Nat} {g top p l₀ n q:Nat} {e e₁:Expr} {v:Int}

open BoardWalk
variable {s:Frontline F P} {pred pred':Nat→Prop} {q₀:Tiles}

variable {e₂:Expr} {G:ParityBR.Graph Nat} {L:List Nat}

def once:=Cmd.loop .old (.test backed .zero (.reg .labels)) childCmd
def children:=Cmd.loop .inner (at8 24 .zero) once
def collect (u:Input F P) (x:Sheet F P) (k:Nat) (t:WordAudit.Tick F P)
    (name:Nat→Nat) (L:List Nat):List Nat:=
  (L.filter (fun j=>(response u x j k t name).isSome)).map (grand u+·)

theorem choose (c:Base ρ u g) (a:Aim h x.pre.line name N) (v:Pack h N u x k t name)
    (r:Realized sc u x k t) (fj:Frame h a')
    (slot:atReg ρ .inner i) (hit:t.children.reverse[i]?=some j)
    (sz:Small b (g+(grand u+j)+1))
    (old:Draft M a' N x.pre.line name Q g (touch Q L)):
    ∃y n,Exec a' ρ once y n ∧ Frame a' y ∧
      Draft M y N x.pre.line name Q g (touch Q (L++collect u x k t name [j])) ∧ n≤4800:=by
  obtain ⟨_,seen⟩:=child_seen c.toConst v slot hit
  obtain ⟨n,got,le⟩:=seen _ fj
  have bd:n≤140:=le.trans (by decide)
  by_cases unit:grand u+j∈(Q).units
  · have c':Base (bind ρ .old 0) u g:=⟨⟨c.one,c.neg,c.space⟩,c.funds,c.fee⟩
    have st:atReg (bind ρ .old 0) .inner i:=slot
    obtain ⟨y,p,run,f,d,cost⟩:=triggered c' a v r fj st hit sz unit old
    have ne:((Nest.encode (response u x j k t name)):Int)≠0:=by
      simp [Nest.encode,response,r.unit,unit];omega
    have test:=Eval.no (y:=.zero) got ne (var_read c.one)
    rw [collect,List.filter_cons_of_pos (p:=fun j=>(response u x j k t name).isSome) ((selected r _).mpr unit),List.filter_nil,
      List.map_cons,List.map_nil]
    exact ⟨_,_,.loop (k:=1) test (.step .start small_zero run),f,d,by omega⟩
  have no:(response u x j k t name).isSome≠true:=fun p=>unit ((selected r _).mp p)
  rw [collect,List.filter_cons_of_neg (p:=fun j=>(response u x j k t name).isSome) no,List.filter_nil,List.map_nil,List.append_nil]
  rw [show Nest.encode (response u x j k t name)=0 by simp [response,r.unit,unit,Nest.encode]] at got
  exact ⟨_,_,.loop (k:=0) (.yes got zero_read) .start,.refl _,old,by omega⟩

theorem collect_run (c:Base ρ u g) (a:Aim h x.pre.line name N) (v:Pack h N u x k t name)
    (r:Realized sc u x k t) (fj:Frame h a')
    (sz:∀j∈t.children,Small b (g+(grand u+j)+1))
    (old:Draft M a' N x.pre.line name Q g (touch Q L)):
    ∃y n,Exec a' ρ children y n ∧ Frame a' y ∧
      Draft M y N x.pre.line name Q g (touch Q (L++collect u x k t name t.children.reverse)) ∧
      n≤80+4803*t.children.length:=by
  let l:=t.children.reverse
  have path (n:Nat) (le:n≤l.length):
      ∃y p,Steps a' ρ .inner once n y p ∧ Frame a' y ∧
        Draft M y N x.pre.line name Q g (touch Q (L++collect u x k t name (l.take n))) ∧
        p≤1+4803*n:=by
    induction n with
    | zero =>exact ⟨_,_,.start,.refl _,by simpa [collect] using old,by decide⟩
    | succ i ih =>
      have lt:i<l.length:=le
      obtain ⟨y,p,rx,fx,dx,px⟩:=ih (by omega)
      have sm:=v.stack.sm.down (Nat.le_of_lt lt)
      have c':Base (bind ρ .inner i) u g:=⟨⟨c.one,c.neg,c.space⟩,c.funds,c.fee⟩
      have st:atReg (bind ρ .inner i) .inner i:=one_bound sm
      obtain ⟨z,q,ry,fy,dy,py⟩:=choose c' a v r (fj.trans fx) st
        (List.getElem?_eq_getElem lt) (sz _ (List.mem_reverse.mp (List.getElem_mem lt))) dx
      refine ⟨_,_,.step rx sm ry,fx.trans fy,?_,by omega⟩
      rw [List.take_succ_eq_append_getElem lt]
      simpa only [collect,List.filter_append,List.map_append,List.append_assoc] using dy
  obtain ⟨y,n,run,f,d,l₀⟩:=path l.length (Nat.le_refl _)
  rw [List.take_length] at d
  have read:Eval a' ρ (at8 24 .zero) l.length 68:=by
    change Eval a' ρ _ t.children.reverse.length _
    rw [←v.stack.count,←fj.block 8 (c.space.down (by decide)) 24 (c.space.down (by decide)) (by decide) 0]
    exact .load (c.literal _ (by decide)) (c.literal _ (by decide)) zero_read
  rw [show l.length=t.children.length from List.length_reverse] at l₀
  exact ⟨_,_,.loop read run,f,d,by omega⟩

#print axioms collect_run
end WordAudit.Pairs.Build
