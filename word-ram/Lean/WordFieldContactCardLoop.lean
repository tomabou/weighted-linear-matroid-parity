import WordFieldContactCardOnce
import WordFieldContactDeckOrder

namespace WordRAM.FieldCPU.ContactSeed.CardWords
open Lean.Grind WordRAM Native Ordinary ParityCode ParityRectRun
open WordRAM.Native.Low32.Chrono.Tint
open WordRAM.FieldCPU.DonorScan.Deck (read)
open WordBootAuxCPU (atPC leAt jumpAt inst)
open WordBootGate (save captureAt)
open WordBootCursor (write write_read write_other)
set_option maxHeartbeats 1400000
set_option maxRecDepth 9500
set_option linter.unusedSectionVars false

def stub (front : List Code) :=
  front++[.ordinary (.le (.reg 25) (.reg 29) (headPC (front++[.ordinary .abort,.ordinary .abort,.ordinary .abort,.ordinary .abort])+15)),
     .ordinary (.dec (.reg 25) (.reg 25)),.capture .outer (.reg 25),.compute false .hit .zero]

def loopAfter (front : List Code) := headPC (stub front)+15
def loopImage (front back : List Code) (e : Expr) :=
  cardImage (stub front) (.ordinary (.jump front.length)::back) e

theorem stubLen (front : List Code) : (stub front).length=front.length+4 := by simp [stub]
theorem exitEq (front : List Code) :
    headPC (front++[.ordinary .abort,.ordinary .abort,.ordinary .abort,.ordinary .abort])+15=loopAfter front := by
  unfold loopAfter headPC
  rw [fieldsLen,fieldsLen,stubLen]
  simp

variable {F : Type} [Lean.Grind.Field F] [DecidableEq F]
  {b f pc j : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f}
  {H : File b} {prog front back : List Code}

theorem decAt (room : Small b pc)
    (hit : prog.getD pc (.ordinary .abort)=.ordinary (.dec (.reg 25) (.reg 25))) :
    Tick C I prog (atPC σ H pc)
      (.step (atPC (write σ 25 (read σ 25-1)) H (pc+1))) 1 := by
  apply inst room hit (R:=.step _)
  simp [Ordinary.dispatch,si,socket,next,go,write,labelAt,idx_eq room,DonorScan.Deck.read]

theorem branch (e : Expr) (area : Small b (front.length+4)) :
    DonorScan.Deck.Site (loopImage front back e) b front.length
      [.ordinary (.le (.reg 25) (.reg 29) (loopAfter front)),
       .ordinary (.dec (.reg 25) (.reg 25)),.capture .outer (.reg 25),.compute false .hit .zero] := by
  refine ⟨area,?_⟩
  let lead := [Code.ordinary (.le (.reg 25) (.reg 29) (loopAfter front)),
    Code.ordinary (.dec (.reg 25) (.reg 25)),Code.capture .outer (.reg 25),.compute false .hit .zero]
  let rest := issueFields (stub front).length++
    (ChartNative.body materialize (fieldsFront (stub front)).length++
      (Code.ordinary (.jump (headPC (stub front)))::(DonorScan.Deck.Bits.loader e (headPC (stub front))++
        Code.ordinary (.jump front.length)::back)))
  have eq : loopImage front back e=stub front++rest := by
    simp only [loopImage,cardImage,afterCard,ChartNative.code,rest,fieldsFront,List.append_assoc,List.cons_append,List.nil_append]
  have head : stub front=front++lead := by unfold stub lead;rw [exitEq]
  rw [eq,head]
  exact WordBootCell.embedded front lead rest

theorem readNext (e : Expr) (area : Small b (front.length+4))
    (space : Small b 66) (next : read σ 25=j+1) (zero : read σ 29=0) :
    let τ:=write σ 25 j
    Run C I (loopImage front back e) (atPC σ H front.length)
      (.step (atPC τ (save (save H .outer j) .hit 0) (stub front).length)) 8 ∧
      read τ 25=j ∧ (∀i,Small b i→i ≠ 25 → read τ i=read σ i) ∧ τ.data=σ.data ∧ τ.out=σ.out := by
  intro τ
  have place := branch (front:=front) (back:=back) e area
  have line0:=leAt (C:=C) (I:=I) (σ:=σ) (H:=H) (a:=25) (c:=29) (dest:=loopAfter front)
    (area.down (by omega)) (place.line 0 (show 0<4 by decide))
  rw [show labelAt σ (.reg 25)=j+1 from next,show labelAt σ (.reg 29)=0 from zero,
    ite_eq_right (by omega)] at line0
  have line1:=decAt (C:=C) (I:=I) (σ:=σ) (H:=H) (area.down (by omega)) (place.line 1 (show 1<4 by decide))
  rw [next,show j+1-1=j by omega] at line1
  have sj : Small b j := by
    have fit : Small b (read σ 25) := (σ.ix (idx b 25)).isLt
    rw [next] at fit
    exact fit.down (by omega)
  have ij : labelAt τ (.reg 25)=j:=write_read _ _ sj
  have line2:=captureAt (C:=C) (I:=I) (σ:=τ) (H:=H) (a:=.reg 25) (dst:=.outer)
    (area.down (by omega)) (place.line 2 (show 2<4 by decide))
  rw [ij] at line2
  have line3 := DonorScan.Deck.compute (C:=C) (I:=I) (σ:=τ) (H:=save H .outer j)
    (dst:=.hit) (area.down (by omega)) (place.line 3 (show 3<4 by decide)) Eval.zero fits_zero
  refine ⟨?_,ij,fun _ hi neq=>write_other _ _ (space.down (show 25≤66 by decide)) hi neq,rfl,rfl⟩
  rw [stubLen]
  simpa only [Nat.zero_add,Nat.add_zero,Nat.add_assoc] using (Run.more line0 (.more line1 (.more line2 (.one line3))))

theorem loopStop (e : Expr) (area : Small b (front.length+4)) (next : read σ 25=0) :
    Run C I (loopImage front back e) (atPC σ H front.length)
      (.step (atPC σ H (loopAfter front))) 1 := by
  have place := branch (front:=front) (back:=back) e area
  have t := leAt (C:=C) (I:=I) (σ:=σ) (H:=H) (a:=25) (c:=29) (dest:=loopAfter front)
    (area.down (by omega)) (place.line 0 (show 0<4 by decide))
  rw [show labelAt σ (.reg 25)=0 from next,ite_eq_left (Nat.zero_le _)] at t
  exact .one t

#print axioms readNext
end WordRAM.FieldCPU.ContactSeed.CardWords
