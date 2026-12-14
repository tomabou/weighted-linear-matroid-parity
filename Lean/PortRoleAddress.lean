import PortRoleDeck

/-! The durable role interval starts at arena + 280N. Its base is
computed by a real bounded unary loop, never passed in as an oracle. -/
namespace PortRole
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortChart.Replay (Untouched hop jumped hopRun)
open TensorBlocks (Table)
open PortRoster (Roster Encoded Layout)
open PortClockShift (code)
open PortScanArena (Arena Protected)
open PortFreshBank (Space)
open StencilPort (header)
open ParityGuard (Role)
open ForestLine.Executable (Book Desk Frontline)
set_option maxHeartbeats 1500000
set_option maxRecDepth 6400
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z w v : Ctrl F P} {u : Input F P} {t : Table}
  {N T n R i j k b l p q : Nat} {s : Book P} {a : Desk F P} {f : Frontline F P}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

def recover (t : Table) := PortScanMeta.locate t ;;ₚ block [.get 36 10]
def launchWords : List Atom := [.mov 37 12,.mov 35 1]
def position := block launchWords ;;ₚ hop 36 1 280
def address (t : Table) := (recover t ;;ₚ PortRoster.prep t) ;;ₚ position

structure Pointer (t : Table) (u : Input F P) (R : Nat) (x y : Ctrl F P) : Prop where
  keep : ∀ i, i<10 ∨ 37<i → y.index i=x.index i
  val : y.value=x.value
  field : y.field=x.field
  res : y.result=x.result
  count : y.index 35=physical u.n
  sides : y.index 37=extent t u
  dest : y.index 36=bank u.n R

theorem positionRun (sc : Scalars P) (u : Input F P) (d : x.index 1=physical u.n)
    (r : x.index 36=R) (p : x.index 12=extent t u) :
    ∃ y, Runs sc u position x y (283*physical u.n+5) ∧ Pointer t u R x y := by
  let v := after sc x launchWords
  have set : Runs sc u (block launchWords) x v 3 := (straight sc u x launchWords).mono (by decide)
  have eq : v.index 1=physical u.n := d
  have go := hopRun sc u v 36 1 280 (by decide) (by decide) (by decide)
  rw [eq] at go
  refine ⟨jumped v 36 280 (physical u.n),(set.seq go).mono (by omega),
    ?_,rfl,rfl,rfl,d,p,?_⟩
  · intro i low
    simp [jumped,v,after,launchWords,act,setI,put,show i≠11 by omega,
      show i≠36 by omega,show i≠35 by omega,show i≠37 by omega]
  change x.index 36+physical u.n*280=bank u.n R
  unfold bank;omega

theorem recoverRun (sc : Scalars P) (h : Space t u x) :
    ∃ y, Runs sc u (recover t) x y (PortScanMeta.fee (physical u.n)+1) ∧
      Untouched x y 10 36 ∧ y.index 36=x.index (PortFreshBank.top t u) ∧
      ∀ j, 21<j → j≠36 → y.index j=x.index j := by
  obtain ⟨z,g,k,l⟩ := PortScanMeta.locateRun sc h
  refine ⟨setI z 36 (z.index (z.index 10)),g.seq (straight sc u z [.get 36 10]),
    ⟨fun i hi=>(set_ne _ _ (by omega)).trans (k.same _ (by omega)),k.field,k.val,k.res⟩,
    ?_,fun j hi n=>(set_ne _ _ n).trans (k.same _ (by omega))⟩
  have := PortFreshBank.before t u
  rw [set_eq,l,k.same _ (by unfold PortFreshBank.top;omega)]

theorem addressRun (sc : Scalars P) (wide : 128≤header t)
    (sp : Space t u x) (arena : Arena t u R x) (dim : x.index 1=physical u.n) :
    ∃ y, Runs sc u (address t) x y (448*physical u.n+67) ∧ Pointer t u R x y := by
  obtain ⟨v,c,f,r,k⟩ := recoverRun sc sp
  have high := PortScanArena.below t u
  have layout : Layout t u v := by
    refine ⟨(k _ (by omega) (by omega)).trans sp.dim,
      (k _ (by omega) (by omega)).trans sp.pairs,sp.small,?_⟩
    rw [k _ (by omega) (by omega)]
    exact sp.room
  obtain ⟨w,e,m,l⟩ := PortRoster.prepRun sc layout
  have a := (m.same 1 (by decide)).trans ((f.same 1 (by decide)).trans dim)
  have b := (m.same 36 (by decide)).trans (r.trans arena.first)
  have p : w.index 12=extent t u := by simpa using! l.memory
  obtain ⟨y,g,d⟩ := positionRun sc u a b p
  refine ⟨y,((c.seq e).seq g).mono ?_,?_,d.val.trans (m.val.trans f.val),
    d.field.trans (m.field.trans f.field),d.res.trans (m.res.trans f.res),
    d.count,d.sides,d.dest⟩
  · unfold PortScanMeta.fee physical
    omega
  intro i lo
  apply Eq.trans ((d.keep i lo).trans (m.same i (by omega)))
  rcases lo with a|b
  · exact f.same _ (.inl a)
  exact k i (by omega) (by omega)

#print axioms positionRun
#print axioms recoverRun
#print axioms addressRun

end PortRole
