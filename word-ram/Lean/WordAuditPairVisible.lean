import WordAuditPairEmit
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

structure Half (old h:Mem b) (N:Nat) (s:Frontline F P) (name:Nat→Nat) (q:Tiles) (off:Nat):Prop
    extends Flags h N s name (visible q) where
  key:∀i∈q.ports,i≠q.t→get h .gram 8 0 i=off+q.key i+1
  pair:∀i∈q.ports,i≠q.t→get h .gram 8 9 i=q.pair i
  other:∀i<N,i∉q.ports ∨ i=q.t→get h .gram 8 0 i=get old .gram 8 0 i

def finish (t g:Expr):Cmd:=.both (paint t true) (paint g false)

theorem finalize (c:Const ρ) (a:Aim h s name N) (A:Mem b)
    (r:Realized sc u x k t) (w:Anchor.Witness sc u x k A name)
    (live:∀i∈(Q).ports,i∈s.desk.shelf.axes)
    (gate:(Q).g∈s.desk.shelf.axes)
    (old:Draft M h N s name Q g (touch Q (slots u x k t A name)))
    (x₁:Gets h ρ e (Q).t) (x₂:Gets h ρ e₁ (Q).g):
    ∃y n,Exec h ρ (finish e e₁) y n ∧ Frame h y ∧
      Half M y N s name Q g ∧ n≤360+2*load e+2*load e₁:=by
  have mem (i:Nat):i∈(Q).ports ↔ i=(Q).t ∨ touch Q (slots u x k t A name) i:=ports r w
  have tip:=live _ ((mem _).mpr (.inl rfl))
  obtain ⟨n,z,fee⟩:=colored c a tip x₁ true
  have ft:Frame h (tagged h s name (Q).t true):=(Frame.refl h).write (j:=26) (by decide) _ _
  have first:=tagged_ok true old.toFlags tip a.lit a.low a.decode
  obtain ⟨p,b,price⟩:=colored c (a.shift ft) gate (x₂.shift ft) false
  have last:=tagged_ok false first gate a.lit a.low (a.shift ft).decode
  have sm:=a.lit
  have keep (j:Nat) (lo:j≤66) (ne:j≠26) (i:Nat):
      get (tagged (tagged h s name (Q).t true) s name (Q).g false) .gram 8 j i=get h .gram 8 j i:=by
    unfold tagged
    rw [Nest.outside _ _ _ 8 (sm.down (by decide)) j (sm.down lo) (by omega),
        Nest.outside _ _ _ 8 (sm.down (by decide)) j (sm.down lo) (by omega)]
  refine ⟨_,_,.both z b,ft.write (j:=26) (by decide) _ _,
    ⟨retag last ?_,?_,?_,?_⟩,by omega⟩
  · intro i
    rw [visible,mem i]
    unfold toggle
    split_ifs <;> simp_all
  · intro i mi ne
    rw [keep 0 (by decide) (by decide)]
    exact old.key i (a.live i (live _ mi)) (((mem i).mp mi).resolve_left ne)
  · intro i mi ne
    rw [keep 9 (by decide) (by decide)]
    exact old.pair i (a.live i (live _ mi)) (((mem i).mp mi).resolve_left ne)
  intro i hi ex
  rw [keep 0 (by decide) (by decide)]
  apply old.other i hi
  intro seen
  rcases ex with no|eq
  · exact no ((mem i).mpr (.inr seen))
  obtain ⟨d,md,ok⟩:=seen
  obtain ⟨U,V,_⟩:=endpoints (q:=Q) r.sites.lay ((slot_eq r w).mp md)
  exact ok.elim (fun l=>U.2.1 (l.symm.trans eq)) (fun l=>V.2.1 (l.symm.trans eq))

#print axioms finalize
end WordAudit.Pairs.Build
