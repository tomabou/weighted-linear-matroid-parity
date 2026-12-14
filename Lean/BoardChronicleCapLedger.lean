import BoardChronicleClosing
import BoardChronicleCapForces
import BoardChronicleRecutStamp
import BoardChronicleSurge
namespace PortEpoch.Physical.Door
open Lean.Grind ParityCode ParityPrice
open FiveStore (Store)
open PortChart.Exit (Books)
open PortChart.Exit.Chronicle (dust AllSeats FullSeat AllChildren)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open PortController (grand)
open PortLedger (Record)
open PortBill (physical)
open PortPrefix (Book Extends size spent diff)
open PortPivotBook (held)
open TensorBlocks (Table)
open FiveBound (width)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {F P:Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u:Input F P} {w:Books P} {d e:Record} {M k N n i j a b c:Nat} {s:Store F}
  {V W:Book F P} {xs ys zs:List Ticket}


open PortChart.Exit (Station Cabinet)
open PortRoster (Roster)
open ForestLine.Executable (Frontline)
open Schur (parent gate)
open PortChart.Exit.Doorway (Counted)
open BoardWalk (Tiles)
variable {q:Tiles} {x y:Ctrl F P} {R S D p:Nat} {rows owners keys:List Nat}
  {t:Table} {X:Frontline F P} {rr:Roster} {sc:Scalars P}



open PortChart.Exit.Chronicle (Patch Surge reward)
open ForestLine.Executable (Desk Cutout)
open PortEpoch.Physical.Recut (note)
open PortOuterDebit (put)
open PortCue (sweptBook)
variable {r:Nat} {rr':Roster} {U Z:Book F P} {stream:List (FiveStore.Op F)}
  {Y:Frontline F P}

/-- The optional immediate latch has no outer event of its own. Its debt
is paid by the direct units of the one exposed cut, within this receipt. -/
structure Supplement (n:Nat) (d e:Record) (V W:Book F P) : Prop where
  extendsBook : Extends V W
  deal : ∃J es,Patch J 0 es ∧ W.log.edits=V.log.edits++es ∧ J+reward d≤reward e
  reads : W.log.queries=V.log.queries
  outer : W.log.outer=V.log.outer
  inner : W.log.inner=V.log.inner
  resets : V.resets≤W.resets

theorem Supplement.none (V:Book F P) (n:Nat) (p:reward d≤reward e) :
    Supplement n d e V V :=
  ⟨⟨rfl,List.prefix_refl _,List.prefix_refl _,List.prefix_refl _,List.prefix_refl _⟩,
    ⟨0,[],Patch.empty,(List.append_nil _).symm,by omega⟩,rfl,rfl,rfl,Nat.le_refl _⟩

theorem Supplement.add (V:Book F P) (n:Nat) (s:Store F) (a a':Desk F P)
    (ds:Nat→Option Nat) (c:Cutout) (k j i:Nat)
    (p:reward d+1+2*(c.keys a.s.g.block).length≤reward e) :
    Supplement n d e V (note V n s a a' ds c k j i) := by
  refine ⟨Recut.noteExt ..,⟨_,_,Recut.paidLayers ..,Recut.recorded ..,by omega⟩,?_,?_,?_,?_⟩ <;>
    unfold note PortPulseRetire.retired Recut.stage <;> cases a.s.before c <;>
      first | rfl | simp only [PortClip.append];omega

def releaseBook (u:Input F P) (V:Book F P) (s:Store F) (j:Nat)
    (keys:List Nat) (xs:List Ticket) (rr:Roster) (X:Frontline F P)
    (w:Books P) (k:Nat) (owners:List Nat) (rr':Roster) (r p:Nat) :=
  closing u.n (ledger u V s j keys xs rr X w k owners) rr' r p

local notation "L₀" => releaseBook u U s j keys xs rr X w k owners rr' r p
local notation "T₀" => rail u keys xs rr X w k owners


theorem releaseExt (u:Input F P) (U:Book F P) (s:Store F) (j:Nat)
    (keys:List Nat) (xs:List Ticket) (rr:Roster) (X:Frontline F P)
    (w:Books P) (k:Nat) (owners:List Nat) (rr':Roster) (r p:Nat) :
    Extends U (releaseBook u U s j keys xs rr X w k owners rr' r p) := by
  refine ⟨rfl,⟨Schur.edits s (w.link k).1 (w.link k).2 (w.stalk k),rfl⟩,?_,List.prefix_refl _,List.prefix_refl _⟩
  rw [releaseBook,closingQueries]
  exact ⟨_,rfl⟩

theorem Supplement.total (supp:Supplement u.n d e (L₀) W)
    (initial:U.initial=V.initial) (queries:U.log.queries=V.log.queries)
    (more:V.log.outer.length<U.log.outer.length) :
    Extends U W ∧ U.resets+j≤W.resets ∧
    W.log.queries=V.log.queries++((T₀)++[checkCell rr' r p]).map (Ticket.pack (physical u.n)) ∧
    W.log.outer=U.log.outer ∧ V.log.outer.length<W.log.outer.length ∧ W.initial=V.initial := by
  have ext:=supp.extendsBook
  have rel:=releaseExt u U s j keys xs rr X w k owners rr' r p
  refine ⟨⟨rel.same.trans ext.same,rel.edits.trans ext.edits,rel.reads.trans ext.reads,
      rel.outer.trans ext.outer,rel.inner.trans ext.inner⟩,supp.resets,?_,supp.outer,?_,
      ext.same.symm.trans initial⟩
  · rw [supp.reads,releaseBook,closingQueries,queries]
  · rw [supp.outer];exact more

theorem Supplement.charged (supp:Supplement u.n d e (L₀) W)
    (patch:Patch 0 (physical u.n) stream)
    (initial:U.initial=V.initial) (ed:U.log.edits=V.log.edits++stream)
    (queries:U.log.queries=V.log.queries)
    (outer:V.log.outer<+:U.log.outer) (inner:U.log.inner=V.log.inner)
    (more:V.log.outer.length<U.log.outer.length)
    (cost:(T₀).length+1≤42*physical u.n+10*N*physical u.n) :
    Surge u.n N d e V W ∧ W.log.outer=U.log.outer ∧
      physical u.n+(T₀).length+1≤(diff (spent u.n W) (spent u.n V)).scan := by
  obtain ⟨_,_,eq,out,strict,head⟩:=supp.total initial queries more
  obtain ⟨J,es,px,edit,pay⟩:=supp.deal
  have app:W.log.edits=(V.log.edits++stream)++((Schur.edits s (w.link k).1 (w.link k).2 (w.stalk k))++es):=by
    rw [edit,←ed,←List.append_assoc];rfl
  have checks:W.log.queries.length=V.log.queries.length+(T₀).length+1:=by
    simp only [eq,List.length_append,List.length_map,List.length_cons,List.length_nil,Nat.add_assoc]
  have act:Surge u.n N d e V W:=by
    exact Surge.further patch ((Schur.charged ..).concat px) (by omega) head app
      (by rw [eq];exact ⟨_,rfl⟩) (by omega) (out.symm ▸ outer)
      (supp.inner.trans inner)
  exact ⟨act,out,by
    rw [Nat.add_assoc];exact enrich act.extend (by omega) strict⟩

#print axioms Supplement.none
#print axioms Supplement.add
#print axioms releaseExt
#print axioms Supplement.charged
end PortEpoch.Physical.Door
