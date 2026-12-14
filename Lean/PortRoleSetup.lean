import PortRoleSource

/-! Recover the old arena base into 97, not from the current (already
advanced) allocator. Reconstruct the actual endpoint pointer and the
remote role base, then emit the four class inputs in physical order. -/
namespace PortRole
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open TensorBlocks (Table)
open PortScanArena (Arena Protected mark)
open StencilPort (header)
open ForestLine.Executable (Desk Frontline)
open PortClip (Risen AfterWake born risingDesk)
open PortPriorityWitness (Seen)
open PortLaunch.Records (ptr base)
open PortClockShift (code)
open PortScanTariff (packet)
open ParityPrice (Lex)
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v w orig : Ctrl F P} {t : Table}
  [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {D : Job F P} {cost : Cmd} {δ : Lex P} {prior : PortRosterBootPC.Ready t cost D orig}
  {i j R : Nat}
open PortRecordStart (original output roles Sources Payload Banks)
open PortRecordBank (Trees labels)
open PortLaunch (orderedR orderedC)
open PortRoster (Encoded Shows)
variable {a : Desk F P} {trees : Trees}
open PortChart.Replay (hop jumped hopRun)
open PortRecordStart (quota quotaRun)

def raw (t : Table) := (PortScanMeta.fetch t ;;ₚ PortRoster.prep t) ;;ₚ block [.mov 23 14]
def armAt (t : Table) := (raw t ;;ₚ quota) ;;ₚ block [.mov 36 97] ;;ₚ hop 36 1 280

structure Trim (x y : Ctrl F P) : Prop where
  keep : ∀ i,i<10 ∨ (37<i ∧ i≠97) → y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

structure Feed (t : Table) (D : Job F P) (R : Nat) (x y : Ctrl F P) : Prop extends Trim x y where
  addr : y.index 23=base t D
  alloc : y.index 97=R
  q : y.index 10=queueBase t D.u
  side : y.index 12=extent t D.u

structure InputAt (t : Table) (D : Job F P) (R : Nat) (x y : Ctrl F P) : Prop extends Trim x y where
  addr : y.index 23=base t D
  alloc : y.index 97=R
  read : PortClass.Start y (4*D.u.n) (bank D.u.n R) (extent t D.u) (output t D.u)
    (original D) (bits D.u.n R x)

theorem Plan.feed (h : Plan t D R a x) (wide : 128≤header t) :
    ∃ y, Runs D.sc D.u (raw t) x y (165*D.N+63) ∧ Feed t D R x y := by
  obtain ⟨v,c,f,r,k⟩ := PortScanMeta.fetchRun D.sc h.space
  have high := PortScanArena.below t D.u
  have layout : PortRoster.Layout t D.u v := by
    refine ⟨(k _ (by omega) (by omega)).trans h.space.dim,
      (k _ (by omega) (by omega)).trans h.space.pairs,h.space.small,?_⟩
    rw [k _ (by omega) (by omega)]
    exact h.space.room
  obtain ⟨w,e,m,l⟩ := PortRoster.prepRun D.sc layout
  have b := (m.same 97 (by decide)).trans (r.trans h.arena.first)
  have p : w.index 12=extent t D.u := by simpa using! l.memory
  have g : w.index 10=queueBase t D.u := by simpa using! l.left
  have d : w.index 14=base t D := by simpa only [base,Nat.add_zero,Job.N] using! l.right
  refine ⟨setI w 23 (w.index 14),((c.seq e).seq (straight D.sc D.u w [.mov 23 14])).mono ?_,
    ⟨?_,m.field.trans f.field,m.val.trans f.val,m.res.trans f.res⟩,d,b,g,p⟩
  · change _+1≤_
    unfold PortScanMeta.fee Job.N physical
    omega
  intro i lo
  apply Eq.trans ((set_ne _ _ (by omega)).trans (m.same i (by omega)))
  rcases lo with e|e
  · exact f.same _ (.inl e)
  exact k i (by omega) e.2

theorem Plan.inputAt (h : Plan t D R a x) (wide : 128≤header t) :
    ∃ y, Runs D.sc D.u (armAt t) x y (450*D.N+72) ∧ InputAt t D R x y := by
  obtain ⟨v,p,b⟩ := h.feed wide
  obtain ⟨w,q,m⟩ := quotaRun D.sc D.u ((b.keep 1 (by decide)).trans h.dim)
  let z := setI w 36 (w.index 97)
  have launch : Runs D.sc D.u (block [.mov 36 97]) w z 1 := straight D.sc D.u w _
  have width : z.index 1=D.N := (m.keep 1 (by decide)).trans ((b.keep _ (by decide)).trans h.dim)
  have run := hopRun D.sc D.u z 36 1 280 (by decide) (by decide) (by decide)
  rw [width] at run
  let y := jumped z 36 280 D.N
  have save (i : Nat) (l : i≠11) (g : i≠36) : y.index i=w.index i := by
    unfold y jumped z;rw [set_ne _ _ l,set_ne _ _ g,set_ne _ _ g]
  have keep (i : Nat) (l : i<10 ∨ 37<i ∧ i≠97) : y.index i=x.index i :=
    (save i (by omega) (by omega)).trans ((m.keep i (by omega)).trans (b.keep i l))
  have hi := h.span wide
  have eq : physical D.u.n=D.N := rfl
  have loc := PortScanArena.order t D.u
  have alloc : w.index 97=R := (m.keep _ (by decide)).trans b.alloc
  refine ⟨y,((p.seq q).seq (launch.seq run)).mono ?_,
    ⟨keep,m.field.trans b.field,m.val.trans b.val,m.res.trans b.res⟩,
    (save 23 (by decide) (by decide)).trans ((m.keep 23 (by decide)).trans b.addr),
    (save 97 (by decide) (by decide)).trans alloc,
    ⟨⟨(save 35 (by decide) (by decide)).trans m.size,?_,
       (save 37 (by decide) (by decide)).trans (m.base.trans b.side),?_,?_⟩,?_,?_⟩⟩
  · unfold Job.N;omega
  · change w.index 97+D.N*280=bank D.u.n R
    unfold bank;omega
  · intro i _
    exact keep _ (by unfold bank;omega)
  · intro i l
    have lt : i<64*D.u.n := by omega
    have above := (PortRole.space h.arena wide).1
    exact (keep _ (by omega)).trans (h.sides i lt)
  · unfold bank
    exact ⟨by omega,by omega,by unfold output Job.N physical at *;omega,.inr (by omega)⟩
  rw [save 27 (by decide) (by decide),m.out,b.q]
  unfold output
  omega

#print axioms Plan.feed
#print axioms Plan.inputAt

end PortRole
