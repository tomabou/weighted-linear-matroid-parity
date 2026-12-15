import PortChartArchive

/-! Initialize every ordinary status from the pair that actually entered the basis. The correspondence uses the phase-two pivot theorem, not a trusted optimality flag. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P} {i j k l r c a b : Nat}


open TensorBlocks (Table)
variable {D : Job F P} {t : Table}

/-- Characterize even endpoints of all ordinary pairs, including penalties. -/
theorem Job.entered (D : Job F P) (hj : j<count D.u) :
    2*j∈(phase2 D.u D.d).B ↔ j=D.d.line := by
  have absent : 2*j ∉ residual D.u D.d := by
    intro h
    have e : 2*j∈roots D.u := List.mem_of_mem_erase (List.mem_of_mem_erase h)
    obtain ⟨k,_,eq⟩ := List.mem_map.mp e
    rw [launchIndex D.u D.even] at eq
    omega
  rw [target_B D.even D.offer,List.mem_cons,List.mem_cons]
  have o := PortPivot.order D.u D.d.line
  constructor
  · rintro (eq|eq|bad)
    · omega
    · omega
    · exact False.elim (absent bad)
  · intro eq
    rcases o with h|h
    · exact .inr (.inl (by omega))
    · exact .inl (by omega)

structure StampAt (t : Table) (D : Job F P) (x : Ctrl F P) (j : Nat) (y : Ctrl F P) : Prop where
  low : Low x y
  header : Manifest t D.u D.d y
  ptr : y.index 51=flags t D.u.n+j
  cur : y.index 52=j
  unit : y.index 53=1
  data : ∀ i<j, y.index (flags t D.u.n+i)≠0 ↔ i=D.d.line

def flagCode := equal 52 30 (block [.save 51 53]) (block [.save 51 2])
def nextFlag := flagCode ;;ₚ block [.inc 51,.inc 52]

theorem flagRun (p : MapRegs D x) (q : StampAt t D x j y) :
    ∃ z, Runs D.sc D.u nextFlag y z 6 ∧ StampAt t D x (j+1) z := by
  have big := archiveMin t D.positive
  have off : flags t D.u.n=archive t D.u.n+6 := rfl
  have line : y.index 30 = D.d.line := (q.low.keep 30 (by decide)).trans (p.low 30 (by decide))
  let bit := if j=D.d.line then 1 else 0
  let w := setI y (flags t D.u.n+j) bit
  let z := after D.sc w [.inc 51,.inc 52]
  have zero := (q.low.keep 2 (by decide)).trans p.seed.2.2.1
  have r : Runs D.sc D.u flagCode y w 4 := by
    by_cases e : j=D.d.line
    · have yes : y.index 52=y.index 30 := by rw [line,q.cur,e]
      have g : after D.sc y [.save 51 53]=w := by rw [after,act,after,q.ptr,q.unit];simp [w,bit,e]
      rw [←g]
      exact (Runs.eq yes (straight D.sc D.u y [.save 51 53]) (block [.save 51 2])).mono (by decide)
    · have no : y.index 52≠y.index 30 := by rw [line,q.cur];exact e
      have g : after D.sc y [.save 51 2]=w := by rw [after,act,after,q.ptr,zero];simp [w,bit,e]
      rw [←g]
      exact Runs.ne no (straight D.sc D.u y [.save 51 2]) (block [.save 51 53])
  have fresh (i : Nat) (h : i≠51) (l : i≠52) (a : i<flags t D.u.n+j) : z.index i=y.index i := by
    simp only [z,after,act,key,ite_eq_right h,ite_eq_right l,w,ite_eq_right (show i≠flags t D.u.n+j by omega)]
  have k : Low y z := ⟨fun i hi=>fresh i (by omega) (by omega) (by omega),rfl,rfl,rfl⟩
  have m := q.header.move (y:=z) (fun i l h=>fresh i (by omega) (by omega) (by omega))
  refine ⟨z,r.seq (straight D.sc D.u w [.inc 51,.inc 52]),q.low.trans k,m,?_,?_,
    (fresh 53 (by decide) (by decide) (by omega)).trans q.unit,?_⟩
  · change w.index 51+1=_
    rw [show w.index 51=y.index 51 from ite_eq_right (by omega),q.ptr];rfl
  · change w.index 52+1=_
    rw [show w.index 52=y.index 52 from ite_eq_right (by omega),q.cur]
  · intro i hi
    by_cases e : i=j
    · subst i
      simp only [z,after,act,key,ite_eq_right (show flags t D.u.n+j≠51 by omega),
        ite_eq_right (show flags t D.u.n+j≠52 by omega),w,ite_true,bit]
      split <;> omega
    · rw [fresh _ (by omega) (by omega) (by omega)]
      exact q.data i (by omega)

def stamp (t : Table) :=
  storeInfo t ;;ₚ block [.lit 52 0,.lit 53 1] ;;ₚ loop (.le 4 52) nextFlag

theorem stampRun (t : Table) (p : MapRegs D x) :
    ∃ y, Runs D.sc D.u (stamp t) x y (60*D.N) ∧ Low x y ∧
      Manifest t D.u D.d y ∧ Tagged t D.u (phase2 D.u D.d).B y := by
  obtain ⟨w,r,k,q,m⟩ := infoRun t p
  let z := after D.sc w [.lit 52 0,.lit 53 1]
  have stable (i : Nat) (h : i<51 ∨ 100≤i) : z.index i=w.index i := by
    simp only [z,after,act,key,ite_eq_right (show i≠52 by omega),ite_eq_right (show i≠53 by omega)]
  have g : Low w z := ⟨fun _ hi=>stable _ (.inl hi),rfl,rfl,rfl⟩
  have begin : StampAt t D x 0 z :=
    ⟨k.trans g,m.move (fun i hi _=>stable i (.inr (Nat.le_trans (archiveMin _ D.positive) hi))),
      q,rfl,rfl,fun _ h=>by omega⟩
  have step : ∀ j, j<count D.u → ∀ y, StampAt t D x j y →
      ¬test y (.le 4 52) ∧ ∃ z, Runs D.sc D.u nextFlag y z 6 ∧ StampAt t D x (j+1) z := by
    intro j hj y s
    refine ⟨?_,flagRun p s⟩
    rw [test,s.cur,s.low.keep 4 (by decide),p.seed.2.2.2.1];omega
  have stop : ∀ y, StampAt t D x (count D.u) y → test y (.le 4 52) := by
    intro y s
    rw [test,s.cur,s.low.keep 4 (by decide),p.seed.2.2.2.1];omega
  obtain ⟨y,b,f⟩ := iterate (StampAt t D x) begin step stop
  refine ⟨y,(r.seq ((straight D.sc D.u w [.lit 52 0,.lit 53 1]).seq b)).mono ?_,f.low,f.header,
    fun i hi=>(f.data i hi).trans (D.entered hi).symm⟩
  have n := D.positive
  have cap := D.cap
  simp only [List.length_cons,List.length_nil,seekFee,Job.N]
  omega

end PortChart
