import WordRepackRenew
import WordGaugeRetain13
namespace WordRAM.Native.Repack.Active
open Ordinary WordGram ParityCode
open WordBootAuxCPU (atPC jumpAt)
open WordBootGate (save ownEnv)
open WordBootWeightInit (litAt)
open WordBootWeightAbs (compAt)
open WordWide (lit)
open Lean.Grind ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor Reopen
open WordRelative.Source WordOrbit.Address

open PortController (span grand)
open WordOrbit.Packed (previous priorAxis)
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {b m r w i j n a k f : Nat} {h g y : Mem b} {ρ : Env b} {c : Bank}
  {S : Nat→Nat} {H D : File b} {V : Store} {M : Nat→Int} {K : Nat}
  {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {σ : State b f} {C : Codec F f} {I : InputROM b f} {code : List Code}
  {u : Input F P} {sc : Scalars P} {A : Harvest F P} {routes : Nat→List Nat}


variable {c₀ : PortChart.Exit.RoundState.Rotor.Cursor sc u} {T : TensorBlocks.Table}

def bring (p : Nat) : List Code := [.execute false Low32.Ingest.reentry]++refresh (p+1)
theorem footprint (p : Nat) : (bring p).length=16 := rfl

def toll (d a n r w : Nat) := Low32.Ingest.charge d a n+fee r (n+1) w

theorem transfer (front tail : List Code) (pc : Small b (front.length+15))
    (s : Low32.Ingest.Incoming H.main (contactAt c₀).x.harvest (axes (after c₀)))
    (reg : Low32.Ingest.Config H.env (span u) (after c₀).book.cs.length (axes (after c₀)).length)
    (reach : Reach T sc u (after c₀)) (legal : u.Legal)
    (live : Live (contactAt c₀).x.harvest H.main S m)
    (tab : TripleTable H V M m r w K) (sm : Small b m) (sr : Small b (2*r)) :
    let s' := sources (contactAt c₀).x.harvest u S
    let z := after c₀
    let n := (axes z).length
    ∃B q,Run C I (front++bring front.length++tail) (atPC σ H front.length)
      (.step (atPC σ B (front.length+16))) q ∧ q≤toll (span u) z.book.cs.length n r w ∧
      Virtual.StateOf B (V ∘ s') (M ∘ s') (n+1) r w K (fun _=>0) (fun _=>0) 1 ∧
      atReg B.env .labels (n+1) ∧
      Low32.Flat.Index B.main z.book (axes z) Low32.Ingest.dir (PortBill.physical u.n+1) ∧
      Low32.Ingest.previousAt (contactAt c₀).x.harvest u B.main n ∧
      (∀p, Small b p → (p=0 ∨ 6≤p) → ∀j k,get B.main .gram p j k=get H.main .gram p j k) := by
  let pr := front++bring front.length++tail
  let a := (contactAt c₀).x.harvest
  let z := after c₀
  have room : Small b front.length := pc.down (by omega)
  have step : Native.fetch pr (go σ front.length)=.execute false Low32.Ingest.reentry := by
    have e := WordBootCell.embedded front (bring front.length) tail 0 (show 0<16 by decide)
    rw [Nat.add_zero] at e
    change pr.getD (idx b front.length).val _=_
    rw [idx_eq room];exact e
  obtain ⟨h,t,idx0,prev,keep,gr⟩ := Low32.Ingest.retain13 (codec:=C) (I:=I) s reg reach legal step
  let J : File b := {H with main:=h}
  have tab' : TripleTable J V M m r w K :=
    ⟨tab.br,tab.bw,tab.aux,fun i hi=>by change get h _ _ _ _=_;unfold get;rw [keep];exact tab.main i hi,
      tab.norm,tab.size⟩
  have live' : Live a h S m :=
    ⟨live.zero,fun j hj=>(gr 13 (reg.space.down (by decide)) (.inr (by decide)) _ _).trans
      (live.row _ hj),live.bound⟩
  have sz : z.book.cs.length=(reserve a.board).cs.length := List.length_map _
  have q := readPrevious (WordRelative.Source.cycle c₀).1.restart live' prev
    (by rw [←sz];exact reg.full.symm)
  let init : List Code := [.execute false Low32.Ingest.reentry]
  have len : (front++init).length=front.length+1 := by rw [List.length_append];rfl
  obtain ⟨B,k,e,d,v,l,g,_⟩ := run (C:=C) (I:=I) (σ:=σ) (H:=J) (front++init) tail
    (pc.down (by omega)) q tab' sm sr reg.toConst reg.count reg.room
  rw [len] at e
  have move : Ordinary.next (go σ front.length)=go σ (front.length+1) := by unfold Ordinary.next go;rw [idx_eq room]
  rw [move] at t
  simp only [pr,bring,init,List.append_assoc] at t e ⊢
  refine ⟨B,_,t.append e,Nat.add_le_add_left d _,v,l,?_,?_,?_⟩
  · refine ⟨idx0.dim,?_,?_,?_,?_,?_⟩ <;> intros <;> unfold get <;>rw [g]
    · apply idx0.lhs;assumption
    · apply idx0.rhs;assumption
    · apply idx0.tipAt;assumption
    · apply idx0.ptr;assumption
    · apply idx0.mask <;>assumption
  · intro i hi;unfold get;rw [g];exact prev _ hi
  intro p sp d0 j k0;unfold get;rw [g];exact gr p sp d0 j k0

theorem tollBound (d a n r w g : Nat) (pos : 1≤g) (sz : d+2*a=n) (lim : n≤6*g)
    (lo : 1≤w) (wide : w*w≤4*g) (blk : r≤w) : toll d a n r w ≤ 7000*(g*g*w) := by
  have l := cost (n+1) r w 7 g pos (by omega) lo wide blk
  have a' : a ≤ 3*g := by omega
  have an := Nat.mul_le_mul a' lim
  rw [show 3*g*(6*g)=18*(g*g) by ring] at an
  have k : g ≤ g*g := Nat.le_mul_of_pos_left _ pos
  have k' : g*g ≤ g*g*w := Nat.le_mul_of_pos_right _ lo
  unfold toll Low32.Ingest.charge Low32.Ingest.fee Low32.Ingest.cost
  rw [show a*(4+n*(1+2*4+1+(1+2*1+1+1)+58+1+3)+3)=7*a+77*(a*n) by ring]
  omega

#print axioms transfer
end WordRAM.Native.Repack.Active
