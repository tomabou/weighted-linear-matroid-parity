import WordAuditRoomBasic
namespace WordAudit.Room
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open PortLedger (Record)
open WordOrbit WordRelative.Source Reopen WordOrbit.Address
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
set_option maxRecDepth 7600
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {bill : Bill} {D E G : Record} {bs : List Bill}
  {N i j k d n : Nat} {s : Frontline F P} {w v : Books P}
  {T : TensorBlocks.Table} {c : Cursor sc u}

open PortBill (physical)


open BoardWalk BoardCalendar
variable {B t r l p e g:Nat} {z₀:Book P} {q:Tiles} {f:Cutout}

variable {L:Log F P} {Z:RebuildLive.State F (ParityPrice.Lex P)} {mk:k∈Z.w.keys}
    {δ:ParityPrice.Lex P} {pool cells:Nat→Roster} {xs:Legs} {graph:ParityBR.Graph Nat}
local notation "A₀" => (Log.shade (L.openArm Z k mk δ q pool r p xs) cells)

theorem All.cascade (old:All N B L.desk.s) (hi:∀i∈L.desk.shelf.axes,i<N)
    (next:∀i<N,q.key i<l) (pos:0<l)
    (inst:Station.Cascade L Z k g r mk sc δ q pool e p xs cells graph t d z₀):
    All N (B+l) z₀:=by
  let a:=L.spread Z k mk δ q p xs.length
  have peak:L.offset≤B:=old.spare hi
  have keep:All N (B+l) (A₀).desk.s:=by
    intro i mi
    have same:(A₀).desk.s.g.block i=a.desk.s.g.block i:=congrFun
      (Thread.table (s:=L) (b:=Z) (m:=mk) (xs:=xs) (q:=q)
        (δ:=δ) (p:=p) (r:=r) (pool:=pool)).2.1 i
    rw [same]
    unfold a
    rw [Log.splitKey]
    split
    · have:=next i mi;omega
    have:=old i mi;omega
  have bound (i:Nat) (m:i∈xs.map Prod.snd):i<N:=by
    obtain ⟨⟨j,y⟩,mm,rfl⟩:=List.mem_map.mp m
    have port:=inst.layout.layout.pairFacts (inst.thread.route.member mm).1.swap
    have mem:=(inst.layout.reach _ (Tiles.listed.mp port.1).1).1
    exact hi _ (inst.paid.chart.axes.mem_iff.mpr mem)
  have lead:(A₀).desk.s.tipKey (conduit r xs)<B+l:=by
    let ys:=(xs.map Prod.snd).reverse
    change (Cutout.leader (conduit r xs) _)<_
    rw [Cutout.leader,conduit,Cutout.keys]
    simp only [ite_true,List.nil_append]
    have law (i:Nat) (m:i∈ys):i<N:=bound i (List.mem_reverse.mp m)
    change ((ys.map _).headD 0)<_
    generalize ys=w at law ⊢
    cases w with
    | nil=>simp;omega
    | cons i _=>exact keep _ (law _ List.mem_cons_self)
  have equal:=inst.post
  dsimp only at equal
  rw [equal]
  split
  · exact keep.fold lead
  exact keep

#print axioms All.cascade
end WordAudit.Room
