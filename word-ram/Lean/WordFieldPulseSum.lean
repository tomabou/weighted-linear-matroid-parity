import WordFieldPulseSlot
namespace WordRAM.FieldCPU.Pulse
open Lean.Grind ParityCode PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open ParityBud (ends)
open ForestLine.Executable
open PortController (grand)
set_option linter.unusedSimpArgs false
open ParityPriceRead (Enc)
open PortEpoch.Physical (keys armKeys)
open PortEpoch.Physical.Sparse (raw raw_iff selectedReal reals)
open PortChart.Exit.Reopen.Gauge (Docket)
open ParityShieldPort (depth)
open Reopen (H)
set_option maxRecDepth 6600
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w : Books P} {h : Harvest F P}
  {v : Harvest.Present sc u s w} {routes : Nat→List Nat} {storage : Nat→Nat→List Nat}
  {i j b r k : Nat} {xs ys B : List Nat} {x : Sheet F P}

open ParitySenderTrack (Way generated)
open WordOrbit (Contact)

theorem join {p q r:ParityPrice.Lex P} (eq : r=p+q) (nd : (xs++ys).Nodup)
    (a : Enc sc p (cost u B xs)) (b : Enc sc q (cost u B ys)) :
    Enc sc r (cost u B (xs++ys)) := by
  rw [plus nd,eq];exact ParityPriceRead.add sc a b

theorem path (v : Harvest.Present sc u s w) (lib : Library u s w routes storage)
    (d : Docket w) (p : Way v.base.armed.ready.live.family i xs j)
    (nd : (xs.flatMap (body sc u s w)).Nodup) :
    Enc sc (s.desk.s.g.h j - s.desk.s.g.h i)
      (cost u s.desk.shelf.B (xs.flatMap (body sc u s w))) := by
  induction p with
  | @last i _ =>
    have zero : cost u s.desk.shelf.B []=0:=by
      apply ParityChain.code_zero
      intro _ _;simp [digit,unit]
    rw [List.flatMap_nil,zero]
    unfold Enc
    rw [show s.desk.s.g.h i - s.desk.s.g.h i=0 by grind only,IntModule.zero_zsmul]
    change (0:P)+0=0;grind only
  | @next i j ys k role e p ih =>
    rw [List.flatMap_cons] at nd ⊢
    exact join (by grind only) nd (step v lib d role e) (ih (List.nodup_append.mp nd).2.1)

def arm (sc : Scalars P) (u : Input F P) (s : Frontline F P) (w : Books P) (i : Nat) :=
  (armKeys s.desk i).flatMap (selectedReal sc u s w)

theorem branch (v : Harvest.Present sc u s w) (lib : Library u s w routes storage)
    (d : Docket w) (q : Roots sc u s) (si : s.desk.s.g.role i=.plus)
    (nd : (arm sc u s w i).Nodup) :
    Enc sc (s.desk.s.g.h i-s.desk.s.origin)
      (cost u s.desk.shelf.B (arm sc u s w i)) := by
  let run:=v.base.armed.ready.live
  obtain ⟨o,l⟩:=generated run.family si
  have a : arm sc u s w i =
      selectedReal sc u s w (false,(ParitySenderTrack.track run.family i).1) ++
      (ParitySenderTrack.track run.family i).2.flatMap (body sc u s w) := by
    unfold arm armKeys
    rw [run.trackRead si]
    simp only [List.flatMap_cons,List.flatMap_nil,List.flatMap_assoc,List.append_nil,body]
    rfl
  rw [a] at nd ⊢
  have t:=root v q (ParitySenderTrack.start l) o
  have p:=path v lib d l (List.nodup_append.mp nd).2.1
  exact join (by grind only) nd t p

def impulse (x : Sheet F P) :=
  -(x.line.desk.s.origin+x.line.desk.s.origin)

theorem signed (a : PortChart.Exit.RoundState.Rotor.Ready sc u x) (c : Contact x) :
    Enc sc (impulse x) (cost u x.line.desk.shelf.B (reals sc u x.harvest)) := by
  have live:= (WordAudit.renewal a c).restart.contact
  let h:=x.harvest
  have perm:= (PortEpoch.Physical.Sparse.request live a.state.prior.main rfl).1
  have nd : (arm sc u h.front h.ledger h.v++arm sc u h.front h.ledger h.z).Nodup := by
    have nx:=perm.nodup_iff.mp
      ((live.exact.2.2.1.nodup_iff.mpr live.exact.2.2.2.1).filter _)
    rw [reals,keys,List.flatMap_append] at nx
    exact nx
  have d:=PortChart.Exit.Slice.docket a.state.mounted.st a.state.mounted.stock.cab
  have found:=live.phase.base.armed.ready.live.found live.collision
  have p:=branch live.phase a.state.prior.main d live.roots found.1.2.1 (List.nodup_append.mp nd).1
  have q:=branch live.phase a.state.prior.main d live.roots found.1.2.2 (List.nodup_append.mp nd).2.1
  rw [reals,keys,List.flatMap_append]
  refine join ?_ nd p q
  have pair:=found.2.1
  change -(h.front.desk.s.origin+h.front.desk.s.origin) =
    h.front.desk.s.g.h h.v-h.front.desk.s.origin+(h.front.desk.s.g.h h.z-h.front.desk.s.origin)
  change h.front.desk.s.g.h h.v+h.front.desk.s.g.h h.z=0 at pair
  grind only

#print axioms signed
end WordRAM.FieldCPU.Pulse
