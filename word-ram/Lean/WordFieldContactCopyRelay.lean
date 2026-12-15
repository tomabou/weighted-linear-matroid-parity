import WordFieldContactCopyHistory
namespace WordRAM.FieldCPU.ContactSeed.CopyMap
open WordRAM Native
open WordRAM.Native.Low32 (Const)
open WordWide (lit)
set_option maxHeartbeats 1300000
set_option maxRecDepth 9200
set_option linter.unusedSectionVars false

def archiveE := Expr.load .gram (lit 7) (.reg .seen) (.reg .inner)
def relayBody (publish : Bool) :=
  if publish then Cmd.store .gram (lit 7) (.reg .seen) (.reg .inner) (mapVal .inner)
  else Cmd.store .gram (lit 31) (lit 6) (.reg .inner) archiveE
def relay (publish : Bool) := Cmd.loop .inner (.reg .terms) (relayBody publish)

def plane (publish : Bool) : Nat := if publish then 7 else 31
def lane (publish : Bool) (N : Nat) := if publish then N+1 else slot

structure RelayFrame (h z : Mem b) (publish : Bool) (N : Nat) : Prop where
  keep : ∀ a (x y t : Ix b),
    (a≠.gram ∨ x.val≠plane publish ∨ y.val≠lane publish N) → z a x y t=h a x y t

theorem RelayFrame.get {h z : Mem b} {p : Bool} {N : Nat} (fr : RelayFrame h z p N)
    (a : Bank) (i j k : Nat) (si : Small b i) (sj : Small b j)
    (d : a≠.gram ∨ i≠plane p ∨ j≠lane p N) : get z a i j k=get h a i j k := by
  apply congrArg (fun t : Word b=>t.val) (fr.keep _ _ _ _ ?_)
  rwa [idx_eq si,idx_eq sj]

variable {b N : Nat} {h : Mem b} {ρ : Env b}

theorem transfer (publish : Bool) (fixed : Const ρ) (count : atReg ρ .terms N)
    (whereAt : atReg ρ .seen (N+1:Nat)) :
    ∃z,Exec h ρ (relay publish) z (4+99*N) ∧ RelayFrame h z publish N ∧
      ∀i<N,get z .gram (plane publish) (lane publish N) i =
        get h .gram (plane (!publish)) (lane (!publish) N) i := by
  have s31 := fixed.space.down (show 31≤66 by decide)
  have s7 := fixed.space.down (show 7≤66 by decide)
  have s6 := fixed.space.down (show slot≤66 by decide)
  have sd : Small b (plane publish) := by cases publish <;> assumption
  have sk : Small b (lane publish N) := by cases publish; exact s6;exact whereAt.small
  have sd' : Small b (plane (!publish)) := by cases publish <;> assumption
  have sk' : Small b (lane (!publish) N) := by cases publish; exact whereAt.small;exact s6
  obtain ⟨z,run,fr,done⟩:=GaugeClass.loop (c:=96) (i:=.inner) (body:=relayBody publish) (h:=h) count
    (fun n z=>RelayFrame h z publish N ∧ ∀i<n,get z .gram (plane publish) (lane publish N) i =
      get h .gram (plane (!publish)) (lane (!publish) N) i)
    ⟨⟨fun _ _ _ _ _=>rfl⟩,fun _ v=>by omega⟩ (by
    rintro i hi q ⟨fr,prior⟩
    let d:=get h .gram (plane (!publish)) (lane (!publish) N) i
    let Z:=put q .gram (plane publish) (lane publish N) i d
    have si := count.small.down (Nat.le_of_lt hi)
    have c : Const (bind ρ .inner i) := ⟨fixed.one,fixed.neg,fixed.space⟩
    have pos : atReg (bind ρ .inner i) .inner i := one_bound si
    have row : atReg (bind ρ .inner i) .seen (N+1:Nat) := whereAt
    have valid : Fits b d := (h .gram (idx b (plane (!publish))) (idx b (lane (!publish) N)) (idx b i)).property
    have eq : get q .gram (plane (!publish)) (lane (!publish) N) i=d :=
      fr.get _ _ _ _ sd' sk' (.inr (.inl (by cases publish <;> decide)))
    have kept : RelayFrame h Z publish N := ⟨by
      intro a x y t ne
      unfold Z put
      rw [ite_eq_right (by grind)]
      exact fr.keep _ _ _ _ ne⟩
    have perform : Exec q (bind ρ .inner i) (relayBody publish) Z 96 := by
      cases publish
      · change get q .gram 7 (N+1) i=d at eq
        have val := Eval.load (a:=.gram) (c.literal (h:=q) 7 (by decide)) (var_read row) (var_read pos)
        rw [eq] at val
        exact .store (c.literal 31 (by decide)) (c.literal 6 (by decide)) (var_read pos) val
      · change get q .gram 31 6 i=d at eq
        have val := Eval.load (a:=.gram) (c.literal (h:=q) 31 (by decide)) (c.literal 6 (by decide)) (var_read pos)
        rw [eq] at val
        exact .store (c.literal 7 (by decide)) (var_read row) (var_read pos) val
    refine ⟨Z,perform,kept,?_⟩
    intro j hj
    unfold Z
    rw [read_put _ _ _ sd sk (count.small.down (show j≤N by omega)) _ _ _ valid]
    by_cases ej:j=i
    · subst j
      rw [ite_eq_left (by simp)]
    rw [ite_eq_right (fun p=>ej p.2.2.2)]
    exact prior _ (by omega))
  refine ⟨z,?_,fr,done⟩
  change Exec h ρ (.loop .inner (.reg .terms) (relayBody publish)) z (4+99*N)
  rw [show 4+99*N=4+N*(96+3) by omega]
  exact run

#print axioms transfer
end WordRAM.FieldCPU.ContactSeed.CopyMap
