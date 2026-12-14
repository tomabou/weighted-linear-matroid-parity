import PortPackDyed
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PortGauge.Trim.Pack
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags Raw
open PortBill (physical)
open PortController (span grand)
open PortPivot (Bid)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live)
open StencilPort (header)
open PortChart.Replay (Untouched hop jumped hopRun)
open PortChart.Exit (Harvest Books reserve rack)
open PortChart.Exit.Reopen (tip bud)
open PortChart.Exit.Compact (Alias axis cut chart accounts capacity Indexed Ribbon address)
open PortChart.Exit.Reopen.Gauge.Heritage (post)
open Reroll (control Same)
open Form (Raw)
set_option maxHeartbeats 1900000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {q : Bid}
    {x y z : Ctrl F P} {s : Store F} {a : Alias} {h : Harvest F P}
    {i j k d l n m o : Nat} {N T U M V B X Y W Z D E J R K S : Nat}
    {g : ForestLine.Executable.Shelf F} {w : Books P} {p : Region}
    {L G H A rs cs ks : List Nat} {routes : Nat→List Nat} {side : Bool}


variable {f f' : Nat→Bool} {path : Nat→Nat} {b : Alias}

open PortChart.Exit.Compact (ledger bud_eq tip_eq)
open PortChart.Exit.Reopen.Gauge.Device (rotate)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem stencilRun (sc : Scalars P) (u : Input F P)
    (site : Lanes N U M T J D R ks.length)
    (row : Row x N U M T J D E ks.length)
    (endAt : E=J+7*ks.length)
    (source : Backup.mounted x N w J D R ks)
    (all : Keeper x N U M T a L)
    (active : ∀k∈ks,Useful w L k)
    (key : ks.map b.put=(List.range ks.length).reverse) :
    ∃y,Runs sc u stencil x y (ks.length*(27*N+35)+1) ∧ Dyed x y M J R N ks.length ∧
      Stamped y N w a b J D R ks := by
  induction ks generalizing x J D R with
  | nil =>
    have go : test x (.le 26 23) := by simp [test,row.now,row.last,endAt]
    rw [List.length_nil,Nat.zero_mul]
    exact ⟨x,Runs.stop sc u go stamp,⟨⟨rfl,rfl,rfl⟩,fun _ _ _ _ _=>rfl,by simp⟩,trivial⟩
  | cons k ks ih =>
    rw [List.length_cons] at row site endAt
    have go : ¬test x (.le 26 23) := by rw [test,row.now,row.last];omega
    rw [List.length_cons,List.range_succ,List.reverse_append,List.map_cons,
      show [ks.length].reverse=[ks.length] by rfl,List.singleton_append,List.cons.injEq] at key
    obtain ⟨y,q,f⟩:=stampRun sc u site row source.1 all (active _ List.mem_cons_self) key.1
    have t : Lanes N U M T (J+7) (D+2) (R+N) ks.length :=
      ⟨site.low,site.separate,site.below,by have :=site.view;omega,by have:=site.keys;omega,
      by have:=site.area;omega⟩
    obtain ⟨z,v,g₁,p₁⟩:=ih t f.front (by omega) (f.supply site source.2)
      (f.keeper site all) (fun _ m=>active _ (List.mem_cons_of_mem _ m)) key.2
    refine ⟨z,(Runs.again go q v).mono ?_,Dyed.extend f site g₁,⟨g₁.unshift site f.card,p₁⟩⟩
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul];omega

#print axioms stencilRun
end PortGauge.Trim.Pack
