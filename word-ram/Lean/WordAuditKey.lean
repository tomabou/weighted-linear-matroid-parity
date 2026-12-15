import WordPairMachine
import WordCPUSource
import WordAuditBudget
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open ParityPriceRead (Enc)
open WordRAM
open WordGram (Terms combination)
variable {m k j i r w b:Nat} {mem:Mem b} {ρ:Env b}

def chosen (x:Sheet F P) (j:Nat) :=
  shortlist x.book j (x.book.tip j) x.routes x.line.desk.shelf.axes

def updated (x:Sheet F P) (δ:Lex P) :=
  x.book.tick x.pre.line.desk x.pre.line.mark δ

def Bids (n:Nat) (sc:Scalars P) (x:Sheet F P) (δ:Lex P) (j:Nat) (tag:Nat→Nat→Int) :=
  ∀i∈chosen x j,ParityRoute.small (tag i) ∧
    Enc sc (H (updated x δ) i-H (updated x δ) (x.book.tip j))
      (ParityRoute.code (tag i) (List.range n))

theorem tag_zero (ls:List Nat) :
    ParityRoute.code (fun _=>0) ls=0 := by
  induction ls with
  | nil => rfl
  | cons _ _ ih => rw [ParityRoute.code,ih];decide

theorem relative (a:Ready sc u x.pre) (mj:j∈x.book.cs) (δ:Lex P) :
    ∃tag,Bids (grand u) sc x δ j tag := by
  have st:=a.state.mounted.st
  have dock:Docket x.book:=Slice.docket st a.state.mounted.stock.cab
  have live:=a.state.folios.stored j mj
  obtain ⟨n,active,_,charge⟩:=live.1.node
  obtain ⟨d,owner⟩:=st.ports.cover j mj
  have step (i:Nat):=Reopen.Gauge.Stack.innerHeight (w:=x.book) (i:=i) st.ports st.escrow.toNetwork mj owner
  refine ⟨fun i=>if i=x.book.tip j then fun _=>0 else n.tag i,?_⟩
  intro i hi
  have both:= (List.mem_filter.mp hi).2
  rw [Bool.and_eq_true] at both
  obtain ⟨inside,el⟩:=both
  by_cases tip:i=x.book.tip j
  · subst i
    simp only [↓reduceIte,tag_zero]
    refine ⟨by intro l; exact (by decide : (-2:Int)≤0 ∧ (0:Int)≤2),?_⟩
    unfold Enc
    rw [IntModule.zero_zsmul]
    change (_-_)+(_-_)=(0:P)
    grind
  have route:i∈x.routes j:=(_root_.of_decide_eq_true el).resolve_left tip
  have use:= (active i).mpr route
  have eq : H (updated x δ) i-H (updated x δ) (x.book.tip j)=H x.book i-Reopen.Gauge.start x.book j:=by
    unfold updated
    have loc : H x.book (x.book.tip j)=Reopen.Gauge.start x.book j := dock.fromTip mj
    rw [step i inside δ,step (x.book.tip j) (dock.both mj).1 δ,loc]
    grind only
  simp only [eq,tip,↓reduceIte]
  exact ⟨(n.good _ use).small,charge i use⟩

#print axioms relative

theorem tags {t:Tick F P} {g:Bill} (paid:Debit a D y E g) (issue:Issued u x g D E t) (mj:j∈t.children) :
    ∃k δ,t.key=some (k,δ) ∧ Child x.book j k ∧ ∃tag,Bids (grand u) sc x δ j tag := by
  rcases issue.origin with ⟨rfl,_⟩|⟨k,δ,rfl,on,_,_,mask⟩
  · exact False.elim (List.not_mem_nil mj)
  have closed:ParityGuard.Closed x.line.desk.s.g x.line.desk.shelf.M:=by
    cases paid.event with
    | release closed => exact closed
    | _ => contradiction
  obtain ⟨rev,checked⟩:=List.mem_filter.mp mj
  have key:=List.mem_reverse.mp rev
  exact ⟨k,δ,rfl,(mask j key).mp checked,relative (a.before closed) key δ⟩

def pair (p q:Nat) : Terms Nat := [(p,1),(q,-1)]

theorem subcode (a b:Nat→Int) (ls:List Nat) :
    ParityRoute.code (fun i=>a i-b i) ls=
      ParityRoute.code a ls+ -ParityRoute.code b ls := by
  induction ls with
  | nil => rfl
  | cons i is ih => simp only [ParityRoute.code,ih];omega

variable {p q v:Nat} {tag:Nat→Nat→Int} {δ:Lex P} {V:Store}
theorem inner_compare (src:Bids (grand u) sc x δ j tag)
    (li:i∈chosen x j) (lv:v∈chosen x j)
    (decode:Coord→Option Nat) (orderOK:(order r w).filterMap decode=(List.range (grand u)).reverse)
    (call:Call ρ 2 r w) (pack:Packed mem m 1 (pair p q)) (tab:Table mem V m r w)
    (left:∀c,V p c=((decode c).map (tag i)).getD 0)
    (right:∀c,V q c=((decode c).map (tag v)).getD 0)
    (bounded:∀ a c,(V a c).natAbs≤2) (room:Room b 2 1 2 w) :
    let W:=updated x δ
    ∃ z cost, Eval mem ρ compareGram z cost ∧ Fits b z ∧ cost≤queryCost r w 2 ∧
      (H W i≤H W v ↔ (H W i).main≤(H W v).main ∧
        ((H W v).main≤(H W i).main→sign z ≠ .gt)) := by
  intro W
  obtain ⟨sx,ax⟩:=src i li
  obtain ⟨sy,ay⟩:=src v lv
  let f:=fun d=>tag i d-tag v d
  have eq:∀ c, combination V (pair p q) c=((decode c).map f).getD 0:=by
    intro c
    simp only [pair,combination,left,right,f]
    cases e:decode c <;> simp <;> omega
  obtain ⟨z,cost,ev,fit,h,fee⟩:=compare_ok call pack tab bounded room
  have narrow:WordTags.small32 f (List.range (grand u)).reverse:=by
    intro d _
    have := sx d
    have := sy d
    unfold f;omega
  rw [WordPairMachine.project_scan decode _ _ _ eq,orderOK,
    WordTags.radix_agrees f _ narrow,WordRadixTrace.horner_reverse] at h
  refine ⟨z,cost,ev,fit,fee,?_⟩
  have aux:=WordRadixTrace.aux_nonpos (ParityPriceRead.add sc ax (ParityPriceRead.neg sc ay))
  have av:(H W i).aux≤(H W v).aux ↔ ParityRoute.code f (List.range (grand u))≤0:=by
    rw [subcode,←aux]
    change _ ↔ ((H W i).aux-(H W (x.book.tip j)).aux) + -((H W v).aux-(H W (x.book.tip j)).aux) ≤ 0
    grind only
  rw [ParityPrice.compare,h,WordRadixTrace.sign32_ne_gt,av]

#print axioms tags
#print axioms inner_compare
end WordAudit
