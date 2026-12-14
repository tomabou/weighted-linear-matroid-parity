import PortSignLoader
/-! Billed RAM sign installation from a realized post-pivot resident.
No updated p, cut-distance table, fresh source array, or side flags are
premises. The only extra price input is the persistent old column bank. -/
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
open ForestLine.Executable (Proposal)
open PortChart.Exit (Harvest reserve rack rackRows rackCols rackAxes)
open PortChart.Exit.Reopen.Gauge (feesContact)
open ParityBud (sep)
open ParityPivotDual (col)
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {h : Harvest F P} {b : Proposal F (Lex P)}
open PortGauge.Trim (Region Resident charges stripes)
open PortGauge.Reroll (control controlFloor controlEq)
open PortGauge.Form (Raw)
open StencilPort (header)
variable {a₀ : Region}
open PortGauge.Trim (Decoded unitRun decodeRun decodeFee)
open PortGauge.Reroll (takeWord)

def cmd (t : Table) := load t ;;ₚ perform
def fee (n : Nat) := 300*(physical n+1)*(physical n+1)

theorem room (ok : h.Contact sc u) (m : (rack h.board).axes.length≤N) :
    h.board.newGates.length≤N ∧ (rack h.board).rows.length≤N ∧
      (h.board.old++h.board.new).length≤N := by
  have v := congrArg List.length ok.annotation.layout.1
  simp only [ParityLayout.dr,List.length_map,PortChart.Exit.roster,List.length_reverse] at v
  change ((rack h.board).rows++(rack h.board).cols).length≤N at m
  rw [List.length_append] at m
  have r : (rack h.board).rows.length =
      (rack h.board).B.length+(rack h.board).D.length := List.length_append
  have e : h.board.newGates.length=h.board.new.length := List.length_map _
  rw [List.length_append] at v ⊢
  omega

theorem within (n i j k : Nat)
    (h : i≤physical n ∧ j≤physical n ∧ k≤physical n) :
    loadFee n+performFee (physical n) i j k≤fee n := by
  let N := physical n
  have a := Nat.mul_le_mul_right (36*N+87) h.1
  have b := Nat.mul_le_mul_right (5*N+15) h.2.1
  have c := Nat.mul_le_mul_right (24*N+24) h.2.2
  unfold N at a b c
  unfold loadFee decodeFee PortGauge.Reroll.seekFee performFee sourceFee rowFee payFee fee
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,
    Nat.mul_comm (physical n) 36,Nat.mul_comm (physical n) 24,Nat.mul_comm (physical n) 5] at *
  simp only [Nat.mul_assoc] at *
  omega

theorem run (ok : h.Contact sc u) (a : Resident t u h.board a₀ x)
    (dim : x.index 1=physical u.n)
    (bound : ∀i∈(rack h.board).axes,i<physical u.n)
    (size : (rack h.board).axes.length≤physical u.n)
    (pre : ∀i∈h.board.beforeRows++h.board.beforeCols,
      raw x a₀.old i=col h.board.beforeRows h.board.a i) :
    ∃y,Runs sc u (cmd t) x y (fee u.n) ∧ Frame x y a₀.T a₀.D (physical u.n) ∧
      Resident t u h.board a₀ y ∧ ∀i∈(rack h.board).axes,raw y a₀.D i=(reserve h.board).p i := by
  obtain ⟨z,p,e,m⟩ := loadRun sc a dim
  have f : Frame x z a₀.T a₀.D (physical u.n) :=
    ⟨fun _ k _=>e.same _ (by omega),fun _ _=>congrFun e.val _,e.field,e.res⟩
  have nd : (rack h.board).rows.Nodup :=
    (List.nodup_append.mp ok.vault.grounded.sparse.1).1
  obtain ⟨y,d,g,q⟩ := performRun sc u (m.work ok (f.resident a)) nd
    (fun _ h=>bound _ (List.mem_append_left _ h))
  have post := f.trans (Frame.ofChange g)
  refine ⟨y,(p.seq d).mono (within _ _ _ _ (room ok size)),post,post.resident a,?_⟩
  have prior : Pre h.board (raw z a₀.old) := by
    intro i hi
    rw [raw,value,e.val]
    exact pre _ hi
  exact fun i hi=>(q _ (bound i hi)).trans (interprets ok prior hi)

#print axioms room
#print axioms within
#print axioms run

end PortSignInstall
