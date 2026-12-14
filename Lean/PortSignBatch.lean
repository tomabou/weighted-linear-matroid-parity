import PortSignGate
/-! Loop over the actual fresh cards. Only upper pointer words are used;
the signed output, source pointers, and the final ledger charge are computed. -/
namespace PortSignInstall
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open TensorBlocks (Table)
open PortGauge.Deck (value)
open PortGauge.Cache (raw)
open PortChart.Replay (Untouched hop hopRun jumped)
open ParityPrice (Lex)
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option linter.unusedSectionVars false

variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E H J K L M N R S T U V W X Y Z : Nat}
  {g : Nat→Nat} {s : Nat→Bool} {f : Nat→Lex P} {ks ys xs : List Nat}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {w : Lex P}
open ParityPeelPass (Gate)
open ParityInstall (Tags)
variable {a : Tags Nat} {m₀ : Nat→Nat} {e : Gate Nat} {es : List (Gate Nat)}

def Gates (x : Ctrl F P) (N : Nat) (a : Tags Nat) (m₀ : Nat→Nat) :
    Nat→List (Gate Nat)→Prop
  | _,[] => True
  | J,p::ps => GateData x N J p a m₀ ∧ Gates x N a m₀ (J+7) ps

theorem Gates.next (h : Gates x N a m₀ J es) (e : Change x y T D N)
    (low : 49≤T) (src : T+2*N≤J) : Gates y N a m₀ J es := by
  induction es generalizing J with
  | nil => trivial
  | cons p ps ih => exact ⟨h.1.move e low src,ih h.2 (by omega)⟩

def setBoth (a : Tags Nat) (m₀ : Nat→Nat) (g : Nat→Nat) (p : Gate Nat) :=
  setSource (setSource g p.row (a.src p.row)) p.col (m₀ (a.src p.row))
def wire (a : Tags Nat) (m₀ : Nat→Nat) (g : Nat→Nat) (es : List (Gate Nat)) :=
  es.foldl (setBoth a m₀) g

def sourceOne (col : Bool) := pick col ;;ₚ link
def sourcePair := sourceOne false ;;ₚ sourceOne true ;;ₚ Replay.many 35 7
def sourceAll := loop (.le 18 35) sourcePair
def sourceFee (N m : Nat) := m*(36*N+87)+1

theorem Linked.untouched (h : Linked x N T D U g) (e : Untouched x y 27 33) :
    Linked y N T D U g := by
  have l := h.tune.low
  have k : Change x y T D N :=
    ⟨fun j h _=>e.same _ (by omega),fun _ _=>congrFun e.val _,e.field,e.res⟩
  refine ⟨h.tune.next k,fun i m=>(e.same _ (by omega)).trans (h.refs _ m),h.bound,?_⟩
  intro i m
  simpa only [raw,value,e.val] using! h.data _ m

theorem sourceOneRun (sc : Scalars P) (u : Input F P) (col : Bool)
    (m : Linked x N T D U g) (cur : x.index 35=J) (lo : T+2*N≤J)
    (h : GateData x N J e a m₀) :
    ∃y,Runs sc u (sourceOne col) x y (18*N+39) ∧ Change x y T D N ∧ y.index 35=J ∧
      Linked y N T D U (setSource g (target e col) (origin a m₀ e col)) := by
  have lt := m.tune.low
  obtain ⟨v,p,b,d,s⟩ := pickRun sc u col (by omega) cur h
  obtain ⟨y,q,r,k,f⟩ := linkRun sc u (m.untouched b) d s
    (by cases col;exact h.rows;exact h.cols) (by cases col;exact h.r;exact h.c)
  have b₀ : Change x v T D N :=
    ⟨fun j h _=>b.same _ (by omega),fun _ _=>congrFun b.val _,b.field,b.res⟩
  exact ⟨y,(p.seq q).mono (by omega),b₀.trans r,k.trans ((b.same 35 (by decide)).trans cur),f⟩

theorem sourcePairRun (sc : Scalars P) (u : Input F P)
    (m : Linked x N T D U g) (cur : x.index 35=J) (lo : T+2*N≤J)
    (h : GateData x N J e a m₀) :
    ∃y,Runs sc u sourcePair x y (36*N+85) ∧ Change x y T D N ∧ y.index 35=J+7 ∧
      Linked y N T D U (setBoth a m₀ g e) := by
  obtain ⟨v,p,b,d,r⟩ := sourceOneRun sc u false m cur lo h
  obtain ⟨z,c,f,j,w⟩ := sourceOneRun sc u true r d lo (h.move b m.tune.low lo)
  let y := setI z 35 (z.index 35+7)
  have k : Change z y T D N :=
    ⟨fun _ _ _=>set_ne _ _ (by omega),fun _ _=>rfl,rfl,rfl⟩
  have low := m.tune.low
  refine ⟨y,(p.seq (c.seq (Replay.manyRun sc u z 35 7))).mono (by omega),
    (b.trans f).trans k,by unfold y;rw [set_eq,j],
    w.tune.next k,fun _ _=>(set_ne _ _ (by omega)).trans (w.refs _ (by assumption)),w.bound,w.data⟩

theorem sourceAllRun (sc : Scalars P) (u : Input F P)
    (m : Linked x N T D U g) (cur : x.index 35=J) (lo : T+2*N≤J)
    (stop : x.index 18=J+7*es.length) (h : Gates x N a m₀ J es) :
    ∃y,Runs sc u sourceAll x y (sourceFee N es.length) ∧ Change x y T D N ∧
      Linked y N T D U (wire a m₀ g es) := by
  induction es generalizing J x g with
  | nil =>
    have done : test x (.le 18 35) := by rw [test,stop,cur];simp
    exact ⟨x,(Runs.stop sc u done sourcePair).mono (by simp [sourceFee]),Delta.self _ _ _ _ _,m⟩
  | cons p ps ih =>
    rw [List.length_cons] at stop ⊢
    have go : ¬test x (.le 18 35) := by rw [test,stop,cur];omega
    obtain ⟨v,e,c,j,r⟩ := sourcePairRun sc u m cur lo h.1
    have low := m.tune.low
    obtain ⟨y,d,f,b⟩ := ih r j (by omega)
      (by rw [c.ix 18 (by omega) (by omega),stop];omega) (h.2.next c low (by omega))
    exact ⟨y,(Runs.again go e d).mono (by unfold sourceFee;rw [Nat.succ_mul ps.length];omega),
      c.trans f,b⟩

#print axioms Gates.next
#print axioms Linked.untouched
#print axioms sourceOneRun
#print axioms sourcePairRun
#print axioms sourceAllRun

end PortSignInstall
