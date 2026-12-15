import WordPriceRelease
namespace WordSize
open Lean.Grind ParityCode ParityPrice ParityGuard ParityProgressWitness ParityShieldPort
  PortChart.Exit ForestLine.Executable
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
set_option linter.unusedSectionVars false
variable {F P : Type} [IntModule P] [LE P] [DecidableLE P] [DecidableEq F] [Field F]
  {sc : Scalars P} {u : Input F P} {a : Desk F P} {s : Frontline F P}
  {w : Books P} {mark : Nat → Option Nat}
  {i j k d t B S M A H n : Nat} {δ : Lex P} {π : Axis (Lex P)}

variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {z : Frontline F P} {v : Books P} {c : Cutout}


def Stored (π : Axis (Lex P)) (H : Nat) (a : Desk F P) :=
  ∀ i∈a.shelf.axes,π.Small H (a.s.g.h i)

def fee (S n M : Nat) := 2*(M+slack n S) + n*(M+4*S)

structure Basis (π : Axis (Lex P)) (S n : Nat) (s : Frontline F P) (w : Books P) : Prop where
  sent : Senders π S s.desk
  safe : Interior π S s.desk s.mark w
  cuts : w.cs.length≤n

structure Bounds (π : Axis (Lex P)) (S n M H : Nat) (s : Frontline F P) (w : Books P) : Prop where
  ws : S+S≤M
  total : Capital π M s.desk s.mark w
  origin : π.Small (M+slack n S) s.desk.s.origin
  stored : Stored π H s.desk

theorem slack_mono {l : Nat} (h : l≤n) : slack l S≤slack n S := by
  have g := Nat.mul_le_mul_right (S+S) h
  unfold slack margin;omega

theorem depthFee {ks : List Nat} (l : ks.length≤n)
    (p : ∀ k∈ks, π.Small B (w.q k)) : π.Small (n*B) (depth w.sets w.q ks i) := by
  suffices π.Small (ks.length*B) (depth w.sets w.q ks i) from
    this.mono (Nat.mul_le_mul_right _ l)
  clear l
  induction ks with
  | nil => exact π.empty _
  | cons k ks ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm,depth]
    apply Axis.Small.add _ (ih fun j m => p j (List.mem_cons_of_mem _ m))
    split
    · exact p k List.mem_cons_self
    exact π.empty _

theorem Bounds.change (bound : Bounds π S n M H s w)
    (eq : z.desk.s=s.desk.s) (key : z.mark=s.mark)
    (axes : z.desk.shelf.axes=s.desk.shelf.axes) : Bounds π S n M H z w := by
  obtain ⟨ws,tot,o,h⟩ := bound
  simp only [Capital,grade] at tot
  unfold Stored at h
  exact ⟨ws,by simpa only [Capital,grade,eq,key,axes] using tot,by rw [eq];exact o,
    by simpa only [Stored,eq,axes] using h⟩

theorem Basis.change (localB : Basis π S n s w)
    (eq : z.desk.s=s.desk.s) (key : z.mark=s.mark)
    (axes : z.desk.shelf.axes=s.desk.shelf.axes) : Basis π S n z w := by
  obtain ⟨p,r,c⟩ := localB
  exact ⟨by simpa only [Senders,eq] using p,by simpa only [Interior,eq,key,axes] using r,c⟩

theorem Bounds.clock (h : Station sc u s w) (base : Basis π S n s w)
    (b : Bounds π S n M H s w) (tick : s.desk.timed (w.cap s.desk s.mark) sc=some δ) :
    Bounds π S n (M+8*S) (H+fee S n M) (s.shift δ) (w.tick s.desk s.mark δ) := by
  obtain ⟨o,m,_⟩ := event h base.safe base.sent b.total.still tick b.origin
  have slack' := slack_mono (S:=S) base.cuts
  refine ⟨by have := b.ws;omega,b.total.bump.mono (by omega),o.mono (by omega),?_⟩
  intro i mi
  have z := b.stored i mi
  change π.Small _ (move (s.desk.s.g.role i) (s.desk.s.g.h i) δ)
  cases s.desk.s.g.role i
  · exact (z.sub m).mono (by unfold fee;omega)
  · exact z.mono (by omega)
  exact (z.add m).mono (by unfold fee;omega)

theorem Bounds.grow (h : Station sc u s w) (post : Station sc u (s.rising i j) w)
    (base : Basis π S n s w) (later : Basis π S n (s.rising i j) w)
    (b : Bounds π S n M H s w) (hit : s.desk.discover=some (i,j)) :
    Bounds π S n (M+8*S) (H+fee S n M) (s.rising i j) w := by
  obtain ⟨_,a,c,g,e⟩ := h.armed.ready.live.discovered hit
  have k := b.total.woke h (x:=i) (y:=j) ⟨a,c,e,g⟩ post base.sent later.sent b.ws
  exact ⟨by have := b.ws;omega,k.mono (by omega),b.origin.mono (by omega),
    fun _ m => (b.stored _ m).mono (by omega)⟩

theorem observed (fr : a.shelf.Fresh (a.tag c t d)) (r : Desk.Response) :
    (r.apply a c t d).s.origin = a.s.origin ∧
    ∀ i∈(r.apply a c t d).shelf.axes, (r.apply a c t d).s.g.h i=(w.respond a c t d r).p i ∨
      i∈a.shelf.axes ∧ (r.apply a c t d).s.g.h i=a.s.g.h i := by
  cases r with
  | swing | scrub => exact ⟨rfl,fun _ m => .inr ⟨m,rfl⟩⟩
  | fuse =>
    refine ⟨rfl,?_⟩
    intro i m
    rcases Shelf.axisRead.mp m with old|⟨_,e⟩
    · exact .inr ⟨old,(Book.oldAxis fr old).1⟩
    left
    change (a.s.fold c t d).g.h i=(w.folder a c t d).p i
    change i=t ∨ i=d at e
    rw [folder_value]
    rcases e with rfl|rfl <;> simp only [Book.fold,↓reduceIte]

theorem Bounds.join (h : Station sc u s w) (post : Station sc u (s.fuseAt i j t d) v)
    (base : Basis π S n s w) (later : Basis π S n (s.fuseAt i j t d) v)
    (b : Bounds π S n M H s w) (hit : s.desk.meet=some (i,j))
    (fr : s.desk.shelf.Fresh (s.desk.tag (s.desk.indexedFork i j) t d))
    (bk : v=w.fuse s i j t d) :
    Bounds π S n (M+8*S) (H+fee S n M) (s.fuseAt i j t d) v := by
  subst v
  let r := s.desk.route s.mark (s.desk.indexedFork i j)
  have cap := collision h hit base.sent
  have bank := (b.total.bank h base.safe cap).carry
    (Reprice.respond (fun _ m => realAxis h m) fr r)
  obtain ⟨eq,seen⟩ := observed (w:=w) fr r
  have o : π.Small (3*S) (s.fuseAt i j t d).desk.s.origin := eq.symm ▸ cap
  refine ⟨by have := b.ws;omega,(bank.withdraw post later.safe o).mono (by omega),o.mono (by omega),?_⟩
  intro x m
  rcases seen x m with fresh|⟨old,stay⟩
  · have g := bank.read post later.safe m
    exact (fresh.symm ▸ g : π.Small _ ((r.apply s.desk _ t d).s.g.h x)).mono
      (by unfold fee slack;omega)
  exact (stay.symm ▸ b.stored x old : π.Small _ ((r.apply s.desk _ t d).s.g.h x)).mono (by omega)

#print axioms Bounds.join
#print axioms Bounds.clock
#print axioms Bounds.grow
end WordSize
