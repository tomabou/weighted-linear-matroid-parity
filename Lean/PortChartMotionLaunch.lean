import PortChartMotionRun

/-! Derivation of all motion invariants from the actual phase-two chart, including the first pivot's passive column and residual singletons. Both the real sorted scanner and any subsequent same-clock continuation inherit the exact signed local certificate. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {i j k l r t b d : Nat}


namespace Exit
open ForestLine.Executable (Book Desk Fork Cutout Clip)
open ParityProgressWitness (height)
open ParityPivotDual (col)
open ParityOptimal (pop_append dummy_price)
variable {a : Desk F P} {mark : Nat → Option Nat} {c : Cutout}

open ParityGuard (Role move)
open ParityShieldPort (depth)
open ForestLine (Touch)
open ForestLine.Executable (Frontline)
variable {w : Books P} {δ : Lex P}

open PortWeighted (Started)
open PortLaunch (frontline desk)
open TensorBlocks (Table)
open ParityGuard (Closed)
variable {D : Job F P} {T : Table} {y : Ctrl F P} {program : Cmd}
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

omit [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
   in
theorem sourceSides (dk : root D.u k∈residual D.u D.d) :
    root D.u k∈(phase2 D.u D.d).B ∧ root D.u k+1∉(phase2 D.u D.d).B := by
  have x : root D.u k∈(phase2 D.u D.d).B := by
    rw [target_B D.even D.offer];exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ dk)
  refine ⟨x,?_⟩
  intro y
  rw [←singles D.even D.offer] at dk
  obtain ⟨e,m,eq⟩ := List.mem_map.mp dk
  obtain ⟨he,one⟩ := List.mem_filter.mp m
  obtain ⟨q,rfl⟩ := PortPivot.aligned D.even e he
  change 2*q=root D.u k at eq
  rw [←eq] at x y
  simp [ParityDefect.single,pair,x,y] at one

theorem silentStart (h : Started T program D y) (k : Nat)
    (absent : root D.u k+1∉(phase2 D.u D.d).B) :
    Silent (desk D.u D.sc T y) (root D.u k+1) := by
  intro j hit
  rcases hit with nz|nz
  · have m := ((PortLaunch.live h).sparse.2 _ _ nz).1
    rw [PortLaunch.shelfRead h] at m
    exact absent (by simpa only [ForestLine.Executable.Shelf.rows,List.append_nil] using m)
  rw [PortLaunch.shelfRead h] at nz
  exact nz (phase2_passive D.even _ _)

theorem tandemStart (h : Started T program D y) (j : Nat) (m : j<grand D.u) :
    Tandem (desk D.u D.sc T y) (2*j) (2*j+1) := by
  let a := desk D.u D.sc T y
  have same : a.s.g.role (2*j+1)=a.s.g.role (2*j) := by
    simp only [a,desk,PortLaunch.load,PortLaunch.launchFrame,show (2*j+1)/2=2*j/2 by omega]
  have role : a.s.g.role (2*j)=(PortLaunch.current D).role (2*j) :=
    congrFun (PortLaunch.roleRead h.fresh.signed) _
  have pos (i : Nat) : a.s.g.pos i=decide (i∈(phase2 D.u D.d).B) := by
    change decide (i∈a.shelf.B)=_
    rw [show a.shelf=_ from PortLaunch.shelfRead h]
  by_cases live : a.s.g.role (2*j)=.plus
  · have yes := (source_exact (x:=D.x) (sc:=D.sc) (d:=D.d) D.even (2*j)).mp
      (role.symm.trans live)
    obtain ⟨k,hk,which⟩ := yes
    have eq : 2*j=root D.u k := by have := launchIndex D.u D.even k;omega
    obtain ⟨l,r⟩ := sourceSides (D:=D) hk
    have diff : a.s.g.pos (2*j)≠a.s.g.pos (2*j+1) := by
      rw [pos,pos,eq,_root_.decide_eq_true l,_root_.decide_eq_false r]
      decide
    exact .inr ⟨diff,live,same.trans live,rfl,by rw [eq];exact silentStart h k r⟩
  have idle : a.s.g.role (2*j)=.idle := by
    simp only [a,desk,PortLaunch.load,PortLaunch.launchFrame] at live ⊢
    split <;> grind
  have both := PortLaunch.idleTogether (D:=D) (i:=2*j) (by omega) (role.symm.trans idle)
  rw [show 2*j/2=j by omega] at both
  have side : a.s.g.pos (2*j)=a.s.g.pos (2*j+1) := by
    rw [pos,pos]
    exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq,decide_eq_true_eq];exact both)
  exact .inl ⟨side,by change a.s.g.role _=reverseRole (a.s.g.role _);rw [same,idle];rfl,
    .inr idle⟩

theorem plainStart (h : Started T program D y) :
    Plain D.u (desk D.u D.sc T y) (fun _=>none) := by
  have all := (PortLaunch.launchedAxes h).2
  have len := totalColumns D.u D.even
  refine ⟨fun _ _ _=>rfl,?_,?_⟩
  · intro i m _
    have bound := List.mem_range.mp (all.mem_iff.mpr m)
    refine ⟨pair (i/2),PortLaunch.fullPair D.even (by omega),?_⟩
    intro j _
    change j/2=i/2 ↔ j=2*(i/2) ∨ j=2*(i/2)+1
    omega
  intro e m _
  obtain ⟨j,rfl⟩ := PortPivot.aligned D.even e m
  have live := (bothEnds (u:=D.u) m).1
  rw [graph,fullLabels D.u D.even] at live
  have bound : 2*j<span D.u := List.mem_range.mp live
  exact tandemStart h j (by omega)

theorem stationStart (h : Started T program D y) :
    let s := frontline D.u D.sc T y
    Station D.sc D.u s (initial D.u y) ∧ Forward s.desk s.mark := by
  refine ⟨⟨PortLaunch.launchArmed h,deposit h,openStart _ _ _ _,?_,plainStart h⟩,
    fun _ _ e=>nomatch e⟩
  exact ⟨fun _ m=>by contradiction,fun _ _ e=>by contradiction,fun _ _ e=>by contradiction⟩

theorem stationSearch (h : Started T program D y) :
    let s := frontline D.u D.sc T y
    let z := s.run.last
    let w := (initial D.u y).run s
    Station D.sc D.u z w ∧ Forward z.desk z.mark ∧ w.cap z.desk z.mark=none := by
  have begin' := stationStart h
  have end' := begin'.1.run
  have fw := end'.2 begin'.2
  exact ⟨end'.1,fw,Books.capFree fw⟩

theorem stationShift (h : PortLaunch.Sorted T D y)
    (closed : Closed (desk D.u D.sc T y).s.g (desk D.u D.sc T y).shelf.M)
    (step : h.sample.timed D.sc=some δ) :
    let s := frontline D.u D.sc T y
    let z := (s.shift δ).run.last
    let w := ((initial D.u y).tick s.desk s.mark δ).run (s.shift δ)
    0<δ ∧ Station D.sc D.u z w ∧ Forward z.desk z.mark ∧ w.cap z.desk z.mark=none := by
  have launch := stationStart h.start
  obtain ⟨pos,st,_⟩ := launch.1.orderedForward closed h.sample.rows h.sample.cols launch.2 step
  have end' := st.run
  have fw := end'.2 launch.2
  exact ⟨pos,end'.1,fw,Books.capFree fw⟩

#print axioms stationStart
#print axioms stationSearch
#print axioms stationShift
end Exit
end PortChart
