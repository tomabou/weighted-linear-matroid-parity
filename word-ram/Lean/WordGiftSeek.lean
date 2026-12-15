import WordOriginRegenerate
import WordContactMachine
import WordAuditFullDims
namespace WordRAM.FieldCPU.Gift.Restore
open Ordinary Native ParityCode Lean.Grind
open Native.Probe (index set set_index set_ok Lines)
open WordBootAuxCPU (atPC inst jumpAt)
open WordBootGate (save captureAt ownEnv sameEnv)
open WordBootWeightInit (litAt)
set_option maxHeartbeats 1600000
set_option maxRecDepth 6400
set_option linter.unusedSectionVars false
variable {F : Type} [Lean.Grind.Field F] [DecidableEq F] {b f n i j k p t : Nat}
  {C : Codec F f} {I : InputROM b f} {σ τ : State b f} {H G L : File b}
  {prog : List Code}

def diff : Expr := .add (.load .gram (.reg .tj) .zero (.reg .labels))
    (.mul (.reg .scale) (.reg .blk))

def seek (p : Nat) : List Code:=
  [.lit .scale (-1),.lit .labels 1,.lit .tj 13,.ordinary (.lit (.reg 23) 0),
   .capture .blk (.reg 23),.branch diff .zero (p+8),
   .ordinary (.inc (.reg 23) (.reg 23)),.ordinary (.jump (p+4))]

structure Fixed (H : File b) : Prop where
  neg : atReg H.env .scale (-1)
  one : atReg H.env .labels 1
  loc : atReg H.env .tj 13

structure Keeps (H G : File b) : Prop where
  main : G.main=H.main
  aux : G.aux=H.aux
  br : G.env .blocks=H.env .blocks
  bw : G.env .width=H.env .width

theorem Keeps.trans (h : Keeps H G) (g : Keeps G L) : Keeps H L :=
  ⟨g.main.trans h.main,g.aux.trans h.aux,g.br.trans h.br,g.bw.trans h.bw⟩

theorem seekStep (site : Lines b p (seek p) prog)
    (read : get H.main .gram 13 0 1=(n:Nat)) (fixed : Fixed H)
    (curr : index σ 23=i) (le : i≤n) (fit : Small b n) :
    ∃G, Run C I prog (atPC σ H (p+4))
      (.step (atPC σ G (if n=i then p+8 else p+6))) 16 ∧ Fixed G ∧ Keeps H G :=by
  have space : Small b (p+8):=site.cap
  let G:=save H .blk i
  have a : Tick C I prog (atPC σ H (p+4)) (.step (atPC σ G (p+5))) 3:=by
    have h:=captureAt (C:=C) (I:=I) (σ:=σ) (H:=H) (dst:=.blk) (a:=.reg 23)
      (space.down (show p+4≤p+8 by omega)) (site.line 4 (by change 4<8;decide))
    rw [show labelAt σ (.reg 23)=i from curr] at h
    exact h
  have fg : Fixed G:=⟨fixed.neg,fixed.one,fixed.loc⟩
  have bval : Eval G.main G.env diff (↑n+(-1)*↑i) 8:=by
    have key : Eval G.main G.env (.load .gram (.reg .tj) .zero (.reg .labels)) n 4:=by
      rw [←read]
      exact .load (var_read fg.loc) zero_read (var_read fg.one)
    refine .add key (.mul (var_read fg.neg) (var_read (ownEnv H .blk (nat_fits (fit.down le)))) ?_) ?_
    · simp only [Fits,neg_one_mul,Int.natAbs_neg,Int.natAbs_natCast];exact fit.down le
    · unfold Fits;unfold Small at fit;omega
  have ok:=space.down (show p+5≤p+8 by omega)
  have z : Tick C I prog (atPC σ G (p+5)) (chosen (go σ (p+5)) G (↑n+(-1)*↑i) 0 (p+8)) 13:=by
    unfold Tick Native.fetch atPC
    change Do C I (go σ (p+5)) G (prog.getD (idx b (p+5)).val _) _ _
    rw [idx_eq ok,site.line 5 (by change 5<8;decide)]
    exact .branch bval .zero
  have eq : chosen (go σ (p+5)) G (↑n+(-1)*↑i) 0 (p+8) =
      .step (atPC σ G (if n=i then p+8 else p+6)):=by
    unfold chosen atPC next go
    rw [idx_eq ok]
    by_cases h : n=i
    · rw [ite_eq_left h,ite_eq_left (by omega)]
    · rw [ite_eq_right h,ite_eq_right (by omega)]
  rw [eq] at z
  exact ⟨G,.more a (.one z),fg,rfl,rfl,rfl,rfl⟩

#print axioms seekStep
end WordRAM.FieldCPU.Gift.Restore
