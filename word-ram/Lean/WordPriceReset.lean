import WordPriceBank
import BoardReleaseGuard
import PortChartContactRestart
namespace WordSize
open Lean.Grind ParityCode ParityPrice ParityGuard ParityProgressWitness ParityShieldPort
  PortChart.Exit ForestLine.Executable
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
set_option linter.unusedSectionVars false
variable {F P : Type} [IntModule P] [LE P] [DecidableLE P] [DecidableEq F] [Field F]
  {sc : Scalars P} {u : Input F P} {a : Desk F P} {s : Frontline F P}
  {w : Books P} {mark : Nat → Option Nat}
  {i j x y k d l B S M A H n : Nat} {δ : Lex P} {π : Axis (Lex P)}

open ParityBud
variable {w' w'' : Books P} {t b : Nat} {c : Cutout}

theorem Reprice.id : Reprice u w w := ⟨fun _ _ => .inl rfl,fun _ m => .inr ⟨m,rfl⟩⟩
theorem Reprice.erase : Reprice u w (Station.forgetKey w k) :=
  ⟨fun _ _ => .inl rfl,fun _ m => .inr ⟨List.mem_of_mem_erase m,rfl⟩⟩
theorem Reprice.trans (a : Reprice u w w') (b : Reprice u w' w'') : Reprice u w w'' := by
  constructor
  · intro i m
    have x := a.real i m
    have y := b.real i m
    grind
  intro k m
  rcases b.face _ m with z|⟨n,e⟩
  · exact .inl z
  rw [e]
  exact a.face _ n

theorem Reprice.folder (real : ∀ i∈ends (graph u),i∈a.shelf.axes)
    (fresh : a.shelf.Fresh (a.tag c t b)) : Reprice u w (w.folder a c t b) := by
  constructor
  · intro i m
    left
    unfold Books.folder
    split <;> exact oldPrice fresh (real i m)
  intro k m
  unfold Books.folder at *
  cases e : a.s.before c with
  | none =>
    rw [e] at m
    exact .inr ⟨m,rfl⟩
  | some r =>
    rw [e] at m
    change k∈Desk.spare w.cs :: w.cs at m
    by_cases eq : k=Desk.spare w.cs
    · exact .inl (ite_eq_left eq)
    exact .inr ⟨(List.mem_cons.mp m).resolve_left eq,ite_eq_right eq⟩

theorem Reprice.respond (real : ∀ i∈ends (graph u),i∈a.shelf.axes)
    (fresh : a.shelf.Fresh (a.tag c t b)) (v : Desk.Response) :
    Reprice u w (w.respond a c t b v) := by
  cases v
  · exact Reprice.folder real fresh
  · exact Reprice.id
  exact Reprice.id

variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {h : Harvest F P} {routes : Nat → List Nat}
open Reopen

theorem Reprice.augmentation (a : h.Contact sc u) : Reprice u h.ledger (reserve h.board) := by
  constructor
  · intro i m
    have price := a.weight m
    change h.board.signed i=h.ledger.p i ∨ h.board.signed i= -h.ledger.p i
    unfold ParityPivotDual.col at price
    split at price <;> split at price <;> grind
  intro k mk
  exact .inr ⟨a.annotation.rosterOrder.mem_iff.mp mk,rfl⟩

theorem collision (h : Station sc u s w) (m : s.desk.meet=some (i,j))
    (send : Senders π S s.desk) : π.Small (3*S) s.desk.s.origin := by
  obtain ⟨⟨_,x,y⟩,sum,_⟩ := h.armed.ready.live.found m
  have g := plus (δ:=0) send x y (by rw [sum];grind)
  rw [show s.desk.s.origin-0=s.desk.s.origin by grind only] at g
  exact g.mono (by omega)

theorem Capital.mono (v : Capital π M a mark w) (e : M≤B) : Capital π B a mark w :=
  fun _ m => (v _ m).mono e

theorem Capital.augmented (ok : h.Restart sc u routes)
    (small : Interior π S h.front.desk h.front.mark h.ledger)
    (send : Senders π S h.front.desk)
    (post : Interior π S (h.restarted u routes).desk (h.restarted u routes).mark (reserve h.board))
    (v : Capital π M h.front.desk h.front.mark h.ledger) :
    Capital π (M+8*S) (h.restarted u routes).desk (h.restarted u routes).mark (reserve h.board) := by
  have origin := collision ok.contact.phase.base ok.contact.collision send
  have bank := (v.bank ok.contact.phase.base small origin).carry (Reprice.augmentation ok.contact)
  exact (bank.withdraw ok.present.base post origin).mono (by omega)

#print axioms Reprice.augmentation
#print axioms Capital.augmented
end WordSize
