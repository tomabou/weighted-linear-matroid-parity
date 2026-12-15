import WordGaugeExpiry
import WordAllocator
/-! The actual chronological ledger pays for all slope changes,
including newly allocated and re-exposed addresses. -/
namespace WordOrbit.Raw
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7400
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}
open ParityGuard (Role move)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
variable {s v : Frontline F P} {w : Books P} {i j k d t : Nat} {δ : Lex P} {c : Cutout}

open WordOrbit.Address (axes fresh)

theorem swept {L : List Nat} (tr : Sweeper.Pass sc u w s L v)
    {v' : Frontline F P} {n : Nat} (l : Local v v' n) : Local s v' n := by
  obtain ⟨ks,len,yes⟩ := l
  obtain ⟨e,m,_,ax,_⟩ := tr.structural
  refine ⟨ks,len,?_⟩
  intro i mi act off
  have eq : raw v i=raw s i := by unfold raw; rw [e,m]
  obtain ⟨u,b⟩ := yes i (ax.symm ▸ mi) (fun z=>act (eq.symm.trans z)) (by rw [e];exact off)
  exact ⟨u,b.trans eq⟩

theorem locality (p : Debit a D y E b) :
    ∃n, Local x.line y.line n ∧ reward D+n≤reward E+2 := by
  have h := a.state.mounted.st
  cases p.event with
  | edit sel paid =>
    obtain ⟨n,l,t⟩ := edit h sel paid
    exact ⟨n,l,by omega⟩
  | join hit same fr paid =>
    obtain ⟨n,l,t⟩ := fuse h hit same fr paid
    exact ⟨n,l,by omega⟩
  | @rise i j _ _ => exact ⟨1,rise i j (Nat.le_refl _),by omega⟩
  | pulse _ tr _ _ => exact ⟨0,swept tr ⟨[],Nat.le_refl _,fun _ mi _ _=>⟨mi,rfl⟩⟩,by omega⟩
  | @release δ l q t d k E closed trail clean same names evt cap old paid =>
    refine ⟨2,swept trail (expiry old evt same names),?_⟩
    unfold Finished at paid
    split at paid
    · obtain ⟨_,_,_,_,_,_,_,_,_,eq⟩:=paid;omega
    omega

theorem many (h : Station sc u s w) (ks : List Nat) :
    ∃L:List Nat,L.length≤2*ks.length ∧
      ∀i∈s.desk.shelf.axes, raw s i≠.idle → s.desk.s.g.block i∈ks → i∈L := by
  induction ks with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons k ks ih =>
    obtain ⟨L,len,m⟩:=ih
    obtain ⟨M,w,q⟩:=tiny h k
    refine ⟨M++L,by rw [List.length_append,List.length_cons];omega,?_⟩
    intro i mi act mem
    rcases List.mem_cons.mp mem with e|e
    · exact List.mem_append_left _ (q _ mi e act)
    exact List.mem_append_right _ (m _ mi act e)

def active (x : Sheet F P) := (axes x).filter (fun i=>raw x.line i≠.idle)
def stable (x y : Sheet F P) := (active x).filter (fun i=>i∈axes y ∧ raw y.line i=raw x.line i)
def changed (x y : Sheet F P) :=
  (axes y).filter (fun i=>i∉axes x ∨ raw y.line i≠raw x.line i)

theorem oldCost (h : Ready sc u x) {n : Nat} (l : Local x.line y.line n) :
    ∃L : List Nat,L.length ≤ 2*n ∧ (active x ⊆ stable x y ++ L) ∧
      ∀ i∈active x, i∉stable x y → i∈L := by
  obtain ⟨ks,len,m⟩:=l
  obtain ⟨L,v,p⟩:=many h.state.mounted.st ks
  have t (i : Nat) (mi : i∈active x) (off : i∉stable x y) : i∈L := by
    obtain ⟨axis,a⟩:=List.mem_filter.mp mi
    have act : raw x.line i≠.idle := _root_.of_decide_eq_true a
    apply p _ axis act
    apply Classical.byContradiction
    intro inK
    exact off (List.mem_filter.mpr ⟨mi,decide_eq_true (m _ axis act inK)⟩)
  refine ⟨L,by omega,?_,t⟩
  intro i mi
  by_cases on : i∈stable x y
  · exact List.mem_append_left _ on
  exact List.mem_append_right _ (t _ mi on)

theorem belong (m : i∈stable x y) : i∈active y := by
  obtain ⟨mi,good⟩:=List.mem_filter.mp m
  have e : i∈axes y ∧ raw y.line i=raw x.line i := _root_.of_decide_eq_true good
  have a : raw x.line i≠.idle := _root_.of_decide_eq_true (List.mem_filter.mp mi).2
  exact List.mem_filter.mpr ⟨e.1,decide_eq_true (fun n=>a (e.2.symm.trans n))⟩

theorem charges (p : Debit a D y E b) :
    (changed x y).length + (active x).length + 4*reward D ≤
      (active y).length + 4*reward E + 10 := by
  obtain ⟨n,l,cost⟩:=locality p
  obtain ⟨L,len,sub,mem⟩:=oldCost a l
  have nd : (active x).Nodup := a.state.mounted.st.armed.ready.live.sparse.1.filter _
  have old := ParityForecast.distinct_cost nd sub
  have together : (changed x y ++ stable x y).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨p.after.state.mounted.st.armed.ready.live.sparse.1.filter _,nd.filter _,?_⟩
    intro i m j z same
    subst j
    have q : i∉axes x ∨ raw y.line i≠raw x.line i :=
      _root_.of_decide_eq_true (List.mem_filter.mp m).2
    obtain ⟨a,b⟩:=List.mem_filter.mp z
    have e : i∈axes y ∧ raw y.line i=raw x.line i := _root_.of_decide_eq_true b
    exact q.elim (fun ne=>ne (List.mem_filter.mp a).1) (fun ne=>ne e.2)
  have app : changed x y ++ stable x y ⊆ active y ++ L ++ fresh x y := by
    intro i m
    rcases List.mem_append.mp m with q|q
    · obtain ⟨mi,un⟩:=List.mem_filter.mp q
      by_cases old : i∈axes x
      · have diff : raw y.line i≠raw x.line i := (show i∉axes x ∨ raw y.line i≠raw x.line i
          from _root_.of_decide_eq_true un).resolve_left (fun no=>no old)
        apply List.mem_append_left
        by_cases idle : raw y.line i=.idle
        · apply List.mem_append_right
          apply mem
          · exact List.mem_filter.mpr ⟨old,decide_eq_true (fun z=>diff (idle.trans z.symm))⟩
          intro on
          have e : i∈axes y ∧ raw y.line i=raw x.line i :=
            _root_.of_decide_eq_true (List.mem_filter.mp on).2
          exact diff e.2
        exact List.mem_append_left _ (List.mem_filter.mpr ⟨mi,decide_eq_true idle⟩)
      exact List.mem_append_right _ (Address.on mi old)
    exact List.mem_append_left _ (List.mem_append_left _ (belong q))
  have new := ParityForecast.distinct_cost together app
  have pair := Address.pair p
  simp only [List.length_append] at old new
  omega

#print axioms charges
end WordOrbit.Raw

