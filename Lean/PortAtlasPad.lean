import PortAtlasWash

/-! Exact resident image, including padding beyond the last sender. -/
namespace PortAtlas
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortRecordBank (Trees)
open PortLaunch.Records (base)
open PortSeedPair (Filled pad skipRun writeRun pads)
open TensorBlocks (Table)
open StencilPort (header)
set_option maxHeartbeats 2500000

variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd} {prior : Request t price D x}

structure Padded (prior : Request t price D x)
    (y : Ctrl F P) (trees : Trees) : Prop extends Seeded prior y trees where
  base : y.index 80=(zone prior).Q
  stop : y.index 82=(zone prior).Q+12*count prior
  total : y.index 70=(zone prior).Q+12*2^(zone prior).d
  padding : pads y (zone prior) (count prior) (2^(zone prior).d)

theorem Seeded.padRun (h : Seeded prior y trees) (wide : 128≤header t) :
    ∃ z, Runs D.sc D.u pad y z (48*D.N) ∧
      Filled y z (zone prior) (count prior) ∧ Padded prior z trees := by
  have a := ready h.toReady
  have k := h.heap.send
  have len : y.index 27+count prior=y.index 30 := by
    unfold count labelsOf
    rw [←Nat.add_assoc,k.mid,k.link,k.stop]
  obtain ⟨v,r,b,stop⟩ := skipRun D.sc D.u a len
  obtain ⟨l,m,o,_⟩ := h.board.cache.sep.levels
  have bound : count prior≤2^(zone prior).d := by
    have c : 2*count prior≤(zone prior).size := h.board.capacity
    rw [PortRecordArena.Zone.size,PortRecordArena.Zone.depth,Nat.pow_succ] at c
    omega
  obtain ⟨z,s,f⟩ := writeRun D.sc D.u b stop (by omega) bound
  refine ⟨z,(r.seq s).mono ?_,f,keepAll f wide h,f.base,f.stop,f.total,f.data⟩
  have := (PortRecordScale.extent D.positive).2
  change 64*PortRecordScale.width D.u.n+22*count prior+25+
    (53*(PortRecordScale.width D.u.n-count prior)+2)≤48*(64*D.u.n)
  change count prior≤PortRecordScale.width D.u.n at bound
  have := D.positive
  omega

theorem Padded.paddedNext (h : Padded prior y trees) (wide : 128≤header t)
    (keep : ∀ i,i<58 ∨ 97≤i → z.index i=y.index i)
    (end70 : z.index 70=y.index 70) (base80 : z.index 80=y.index 80)
    (stop82 : z.index 82=y.index 82)
    (val : z.value=y.value) (field : z.field=y.field) (res : z.result=y.result) :
    Padded prior z trees := by
  have lo : 100≤(zone prior).Q := by
    obtain ⟨l,b,c,_⟩ := h.board.cache.sep.levels;exact Nat.le_trans l (Nat.le_trans b c)
  exact ⟨h.toSeeded.next wide keep val field res,base80.trans h.base,stop82.trans h.stop,
    end70.trans h.total,h.padding.copy (fun _ _ _=>keep _ (by omega))⟩

#print axioms Seeded.padRun
#print axioms Padded.paddedNext

end PortAtlas

