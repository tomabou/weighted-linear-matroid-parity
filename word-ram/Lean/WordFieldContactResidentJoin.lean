import WordFieldContactCardLedger
import WordFieldContactGhost
import WordFieldContactInstall

namespace WordRAM.FieldCPU.ContactSeed.CardWords
open Lean.Grind ParityCode
open PortChart.Exit
open PortGauge
open PortBill (physical)
open StencilPort (header)
set_option maxHeartbeats 1300000
set_option maxRecDepth 9000
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {h : Harvest F P} {t : TensorBlocks.Table} {X U Y : Ctrl F P}
  {S W : FiveStore.Store F} {q : Nat}

structure Formed (t : TensorBlocks.Table) (u : Input F P) (h : Harvest F P) (X : Ctrl F P) : Prop where
  place : Trim.Placement t u h.board (region t u h)
  reserve : (region t u h).A≤X.index (header t+1)
  ctrl : Trim.Words X (Reroll.control t u.n) (region t u h)
  old : X.index (Reroll.control t u.n+15)=(region t u h).old
  raw : PortGauge.Form.Raw X (region t u h).X (rack h.board).axes
  ends : X.index (region t u h).E=(region t u h).J
  cards : Deck (physical u.n) (region t u h).M (region t u h).A (region t u h).E X
    (region t u h).B (region t u h).R (h.board.oldGates++h.board.newGates)

theorem oldLength (h : Harvest F P) : h.board.oldGates.length=h.board.old.length := by
  simp [ForestLine.Executable.Proposal.oldGates]
theorem newLength (h : Harvest F P) : h.board.newGates.length=h.board.new.length := by
  simp [ForestLine.Executable.Proposal.newGates,ParityConnect.reserved]

theorem Formed.blanks (r : Formed t u h X) :
    PortTwin.Seed.Form t u (region t u h).A (region t u h).J X h.board.newGates := by
  have l : (rack h.board).rows.length+(rack h.board).cols.length≤physical u.n := by
    have f:=r.place.above
    change (region t u h).L≤(region t u h).B at f
    unfold region at f
    dsimp at f
    omega
  have eq : (region t u h).J=(region t u h).B+7*h.board.oldGates.length := by
    rw [oldLength];exact r.place.middle
  obtain ⟨_,rest⟩:=Deck.combine.mp r.cards
  rw [←eq] at rest
  exact blankForm X l r.reserve (PortTwin.Seed.Control.item r.ctrl) rest.blank r.ends

theorem formedAfterDeck
    (place : Trim.Placement t u h.board (region t u h))
    (reserve : (region t u h).A≤X.index (header t+1))
    (control : Trim.Words X (Reroll.control t u.n) (region t u h))
    (old : X.index (Reroll.control t u.n+15)=(region t u h).old)
    (raw : PortGauge.Form.Raw X (region t u h).X (rack h.board).axes)
    (ends : X.index (region t u h).E=(region t u h).J)
    (cards : Deck (physical u.n) (region t u h).M (region t u h).A (region t u h).E Y
      (region t u h).B (region t u h).R (h.board.oldGates++h.board.newGates))
    (frame : ∀i, 36<i → (i<(region t u h).B ∨ (region t u h).E≤i) →
      (i<(region t u h).R ∨ (region t u h).R+physical u.n*(h.board.old++h.board.new).length≤i) →
        Y.index i=X.index i) :
    Formed t u h Y := by
  let z:=region t u h
  let Z:=Reroll.control t u.n
  have hbase:36<header t:=by unfold header RollRowRoute.fence RollRowRoute.bank;omega
  have zlo:header t+1≤Z:=by unfold Z;rw [Reroll.controlEq];omega
  have order:=place.order
  have c0 : Z+16≤z.T := place.lower
  have c1 : z.T≤z.B := Nat.le_trans (Nat.le_add_right _ _) place.maps
  have top : Z+15<z.B := by omega
  have lo : z.B≤z.J ∧ z.J≤z.E ∧ z.E≤z.R :=
    ⟨order.2.2.1,order.2.2.2.1,order.2.2.2.2.1.trans (order.2.2.2.2.2.1.trans order.2.2.2.2.2.2.1)⟩
  have BtoR : z.B≤z.R := lo.1.trans (lo.2.1.trans lo.2.2)
  have loE : Z≤z.E := (Nat.le_add_right Z 15).trans ((Nat.le_of_lt top).trans (lo.1.trans lo.2.1))
  have first (i : Nat) (l : header t+1≤i) (v : i≤Z+15) : Y.index i=X.index i :=
    frame i (by omega) (.inl (Nat.lt_of_le_of_lt v top)) (.inl ((Nat.lt_of_le_of_lt v top).trans_le BtoR))
  have suffix (i : Nat) (a : z.E≤i) (b : i<z.R) : Y.index i=X.index i :=
    frame i (by omega) (.inr a) (.inl b)
  have close : z.E<z.R := by unfold z region;dsimp;omega
  refine ⟨place,by rw [first _ (by omega) (by omega)];exact reserve,
    Trim.held control (fun i a b=>first _ (by omega) (by omega)),
    (first _ (by omega) (by omega)).trans old,?_,(suffix _ (by omega) close).trans ends,cards⟩
  apply Trim.rawMove raw
  intro i a b
  have endEq : z.V=z.X+(rack h.board).axes.length := place.limit
  have a0 : z.E≤z.X := place.axes
  have b0 : z.V≤z.R := place.peak
  rw [←endEq] at b
  exact suffix _ (Nat.le_trans a0 a) (Nat.lt_of_lt_of_le b b0)

theorem setupFacts (legal : u.Legal) (a : Trim.Placement t u h.board (region t u h)) :
    PortChart.archive t u.n≤Reroll.control t u.n ∧ PortGauge.Deck.key t u.n+1≤Reroll.control t u.n ∧
      PortChart.positions t u≤Reroll.control t u.n ∧
      (region t u h).M+physical u.n≤Reroll.control t u.n ∧
      Reroll.control t u.n+15<(region t u h).B ∧ (region t u h).E<(region t u h).A := by
  obtain ⟨_,p,b⟩:=PortTwin.Seed.space t u legal.1 legal.2.1
  have low : PortChart.archive t u.n≤PortChart.positions t u := by
    unfold PortChart.positions PortChart.queueBase PortChart.flags
    omega
  have bot := PortTwin.Seed.bottom t u.n
  have stop := PortTwin.Seed.scratchStop t u
  have sp : (region t u h).M=PortTwin.Seed.scratch t u := rfl
  rw [sp,stop]
  have first:=a.lower
  have second:=a.maps
  have fin:=a.order
  have eq : (region t u h).R+1≤(region t u h).A := by unfold region;dsimp;omega
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem stableOuter (legal : u.Legal) (r : Formed t u h X)
    (arrival : PortTwin.Seed.Arrival t u S (region t u h).A (region t u h).J X U h)
    (built : PortTwin.Built t u S W (PortTwin.Seed.scratch t u) (region t u h).A (region t u h).J U Y h q) :
    ∀i,Reroll.control t u.n≤i → i<(region t u h).A → i≠Reroll.control t u.n+13 →
      (i<(region t u h).J∨(region t u h).E≤i) → Y.index i=X.index i := by
  obtain ⟨arch,key,pos,scratch,_,_⟩:=setupFacts legal r.place
  have eq : (region t u h).E=(region t u h).J+7*h.board.newGates.length := by
    rw [newLength];exact r.place.last
  intro i lo hi ne off
  have a:=arrival.preserve i (by omega) hi (.inr (by omega)) ne (by rw [←eq];exact off)
  have g:=built.guard.keep i (by omega) hi (.inr (by change (region t u h).M+physical u.n≤i;omega))
  exact g.trans a

theorem formedOld (legal : u.Legal) (r : Formed t u h X)
    (arrival : PortTwin.Seed.Arrival t u S (region t u h).A (region t u h).J X U h)
    (built : PortTwin.Built t u S W (PortTwin.Seed.scratch t u) (region t u h).A (region t u h).J U Y h q) :
    Deck (physical u.n) (region t u h).M (region t u h).A (region t u h).E Y
      (region t u h).B (region t u h).R h.board.oldGates := by
  let z:=region t u h
  have eq : z.J=z.B+7*h.board.oldGates.length := by rw [oldLength];exact r.place.middle
  have b: Reroll.control t u.n+15<z.B := (setupFacts legal r.place).2.2.2.2.1
  have je : z.J≤z.E := by
    have eq : z.E=z.J+7*h.board.new.length := r.place.last
    rw [eq]
    omega
  have er : z.E≤z.R := by
    have a : z.E≤z.X:=r.place.axes
    have b : z.X≤z.V := by
      have lv : z.V=z.X+(rack h.board).axes.length := r.place.limit
      rw [lv]
      omega
    exact a.trans (b.trans r.place.peak)
  have ea : z.E<z.A := (setupFacts legal r.place).2.2.2.2.2
  have narrow : z.R+physical u.n*h.board.oldGates.length≤z.A := by
    have le := Nat.mul_le_mul_left (physical u.n) (show h.board.oldGates.length≤(h.board.old++h.board.new).length from by
      simp [oldLength])
    have cap : z.R+physical u.n*(h.board.old++h.board.new).length≤z.A:=r.place.fit
    exact (Nat.add_le_add_left le _).trans cap
  have fr (i : Nat) (lo : Reroll.control t u.n≤i) (hi : i<z.A)
      (ne : i≠Reroll.control t u.n+13) (off : i<z.J∨z.E≤i) : Y.index i=X.index i :=
    stableOuter legal r arrival built i lo hi ne off
  have jb : z.B≤z.J := by rw [eq];exact Nat.le_add_right _ _
  have rb : z.B≤z.R := jb.trans (je.trans er)
  apply (Deck.combine.mp r.cards).1.move
  · intro i lo hi
    change z.B≤i at lo
    change i<z.B+7*h.board.oldGates.length at hi
    rw [←eq] at hi
    have top : Reroll.control t u.n+15<i := Nat.lt_of_lt_of_le b lo
    exact fr i (by omega) (Nat.lt_trans hi (Nat.lt_of_le_of_lt je ea)) (by omega) (.inl hi)
  intro i lo hi
  change z.R≤i at lo
  change i<z.R+physical u.n*h.board.oldGates.length at hi
  have top : Reroll.control t u.n+15<i := Nat.lt_of_lt_of_le b (rb.trans lo)
  exact fr i (by omega) (hi.trans_le narrow) (by omega) (.inr (er.trans lo))


theorem pointersJoin {n b r : Nat} (x : Ctrl F P) (L R : List Nat)
    (l : Trim.ptrs x n b r L) (p : Trim.ptrs x n (b+7*L.length) (r+n*L.length) R) :
    Trim.ptrs x n b r (L++R) := by
  induction L generalizing b r with
  | nil => simpa using p
  | cons a as ih =>
    refine ⟨l.1,ih l.2 ?_⟩
    rw [List.length_cons,show b+7*(as.length+1)=b+7+7*as.length by omega,
      show r+n*(as.length+1)=r+n+n*as.length by rw [Nat.mul_succ];omega] at p
    exact p

theorem physicalInstalled (legal : u.Legal) (r : Formed t u h X)
    (arrival : PortTwin.Seed.Arrival t u S (region t u h).A (region t u h).J X U h)
    (built : PortTwin.Built t u S W (PortTwin.Seed.scratch t u) (region t u h).A (region t u h).J U Y h q)
    (freshPtr : Trim.ptrs Y (physical u.n) (region t u h).J
      ((region t u h).R+physical u.n*h.board.old.length) h.board.new) :
    PhysicalResident t u h.board (region t u h) Y := by
  let z:=region t u h
  have grown : z.A≤Y.index (header t+1) := (r.reserve.trans arrival.frame.alloc).trans built.guard.alloc
  have ⟨_,_,_,_,after,finish⟩:=setupFacts legal r.place
  have o:=r.place.order
  have w:=stableOuter legal r arrival built
  have m:=formedOld legal r arrival built
  have prepared := PortTwin.cards.move arrival.site.deck (built.guard.still arrival.site.gap)
  have oldPtr : Trim.ptrs Y (physical u.n) z.B z.R h.board.old := m.ptrs (oldLength h).symm
  refine ⟨r.place,grown,?_,?_,?_,m.polished,prepared,?_⟩
  · apply Trim.held r.ctrl
    intro i lo hi
    exact w _ lo (by omega) (by omega) (.inl (by omega))
  · exact (w _ (by omega) (by omega) (by omega) (.inl (by omega))).trans r.old
  · apply Trim.rawMove r.raw
    intro i lo hi
    have lim:=r.place.limit
    exact w _ (by omega) (by omega) (by omega) (.inr (by omega))
  apply pointersJoin _ _ _ oldPtr
  rw [←r.place.middle]
  exact freshPtr

theorem retainPointerSlots {n J R : Nat} {ks : List Nat} (l : Trim.ptrs X n J R ks)
    (keep : ∀i<ks.length,Y.index (J+7*i+3)=X.index (J+7*i+3)) :
    Trim.ptrs Y n J R ks := by
  induction ks generalizing J R with
  | nil => trivial
  | cons k ks ih =>
    refine ⟨?_,ih l.2 ?_⟩
    · have f : Y.index (J+3)=X.index (J+3) := by
        simpa only [Nat.mul_zero,Nat.add_zero] using keep 0 (Nat.zero_lt_succ _)
      exact f.trans l.1
    intro i hi
    have q := keep (i+1) (by simpa using hi)
    rw [show J+7+7*i+3=J+7*(i+1)+3 by omega]
    exact q

theorem Formed.pointersNew (r : Formed t u h X) :
    Trim.ptrs X (physical u.n) (region t u h).J
      ((region t u h).R+physical u.n*h.board.old.length) h.board.new := by
  have p := (Deck.combine.mp r.cards).2.ptrs (cs:=h.board.new) (newLength h).symm
  rw [oldLength,←r.place.middle] at p
  exact p

theorem physicalInstalledRetained (legal : u.Legal) (r : Formed t u h X)
    (arrival : PortTwin.Seed.Arrival t u S (region t u h).A (region t u h).J X U h)
    (built : PortTwin.Built t u S W (PortTwin.Seed.scratch t u) (region t u h).A (region t u h).J U Y h q)
    (keep : ∀i<h.board.newGates.length,
      Y.index ((region t u h).J+7*i+3)=X.index ((region t u h).J+7*i+3)) :
    PhysicalResident t u h.board (region t u h) Y := by
  refine physicalInstalled legal r arrival built (retainPointerSlots r.pointersNew ?_)
  intro i hi
  exact keep _ (by rw [newLength];exact hi)

#print axioms physicalInstalledRetained
#print axioms physicalInstalled
#print axioms Formed.blanks
#print axioms formedOld
end WordRAM.FieldCPU.ContactSeed.CardWords
