import WordWidthSearch

/-! The actual ceiling division for the companion block count uses only
additions and comparisons, and is billed for every addition. -/
namespace WordWidthCount
open WordRAM WordRAM.Native WordRAM.Ordinary ParityCode
open WordBootAuxCPU (atPC jumpAt)
open WordBootGate (save ownEnv sameEnv)
open WordBootPrimaryCPU (diff diff_eval)
open WordAudit (blockWidth blockCount)

def addW : Expr := .add (.reg .seen) (.reg .width)
def addR : Expr := .add (.reg .blocks) (.reg .outer)
def code (p out : Nat) : List Code :=
  [.branch (diff .labels .seen) .zero out,
   .compute false .seen addW,.compute false .blocks addR,.ordinary (.jump p)]

structure Ready (H : File b) (n r : Nat) : Prop extends WordWidthSearch.Ready H n (blockWidth n) where
  blocks : atReg H.env .blocks r
  cover : atReg H.env .seen (r*blockWidth n : Nat)

theorem enough (n r : Nat) : n≤r*blockWidth n ↔ blockCount n≤r := by
  let s := blockWidth n
  have h : 0<s := by unfold s blockWidth; omega
  unfold blockCount
  change n≤r*s ↔ (n+s-1)/s≤r
  have v : (n+s-1)/s≤r ↔ n+s-1<(r+1)*s :=
    Nat.lt_succ_iff.symm.trans (Nat.div_lt_iff_lt_mul h)
  rw [v,Nat.add_mul,Nat.one_mul]
  omega

variable {b f : Nat} {F : Type} [Lean.Grind.Field F] [DecidableEq F]
  {C : Codec F f} {I : InputROM b f} {σ : State b f} {H : File b}

theorem run (front tail : List Code) (out : Nat) (site : Small b (front.length+3))
    {n r : Nat} (hn : 1≤n) (lim : r≤blockCount n)
    (room : Small b (5*n)) (a : Ready H n r) :
    ∃ T q, Run C I (front++code front.length out++tail) (atPC σ H front.length)
      (.step (atPC σ T out)) q ∧ q≤21*(blockCount n-r)+10 ∧
      Ready T n (blockCount n) ∧ T.main=H.main ∧ T.aux=H.aux := by
  let p := front.length
  let s := blockWidth n
  let c := blockCount n
  have ⟨spos,cs,_,sq⟩ := WordAudit.blockDims hn
  let fuel := c-r
  have ef : fuel=c-r := rfl
  clear_value fuel
  induction fuel using Nat.strongRecOn generalizing r H with
  | ind fuel ih =>
    have aSize : r*s≤4*n := Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans lim cs)) sq
    have df : Fits b ((n:Int)-(r*s : Nat)) := by unfold Fits Small at *; omega
    have ev := diff_eval H.main H.env .labels .seen a.neg (by rw [a.size,a.cover]; exact df)
    rw [a.size,a.cover] at ev
    have loc (j : Nat) (hj : j≤3) := site.down (show p+j≤p+3 by omega)
    have entry (j : Nat) (hj : j<4) := WordBootCell.embedded front (code p out) tail j hj
    have t0 := WordBootPivotBlock.compareAt (C:=C) (I:=I) (σ:=σ) (H:=H)
      (loc 0 (by decide)) (entry 0 (by decide)) ev
    by_cases done : r=c
    · have e : n≤r*s := (enough n r).mpr (by omega)
      rw [ite_eq_left (by omega : (n:Int)-(r*s : Nat)≤0)] at t0
      have hr : Ready H n (blockCount n) := by change Ready H n c; rw [←done]; exact a
      exact ⟨H,10,.one t0,by omega,hr,rfl,rfl⟩
    · have e : ¬n≤r*s := fun h => by have q := (enough n r).mp h; omega
      rw [ite_eq_right (by omega : ¬(n:Int)-(r*s : Nat)≤0)] at t0
      have r' : r+1≤c := by omega
      have next : (r+1)*s≤4*n := Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans r' cs)) sq
      have mark : Fits b ((r+1)*s : Nat) := nat_fits (room.down (by omega))
      have row : Fits b (r+1 : Nat) := nat_fits (room.down (by
        have h : r+1≤(r+1)*s := Nat.le_mul_of_pos_right (r+1) spos
        exact Nat.le_trans (Nat.le_trans h next) (by omega)))
      let J := save H .seen ((r+1)*s : Nat)
      let G := save J .blocks (r+1 : Nat)
      have v1 : Eval H.main H.env addW ((r+1)*s : Nat) 3 := by
        have e : (((r+1)*s : Nat) : Int)=((r*s : Nat) : Int)+s := by rw [Nat.succ_mul,Nat.cast_add]
        rw [e]
        exact .add (var_read a.cover) (var_read a.wide) (e ▸ mark)
      have v2 : Eval J.main J.env addR (r+1 : Nat) 3 := by
        rw [Nat.cast_add,Nat.cast_one]
        exact .add
          (var_read ((sameEnv H (by decide : Reg.blocks ≠ .seen) _).trans a.blocks))
          (var_read ((sameEnv H (by decide : Reg.outer ≠ .seen) _).trans a.one))
          (by simpa only [Nat.cast_add,Nat.cast_one] using row)
      have t1 := WordBootWeightAbs.compAt (C:=C) (I:=I) (σ:=σ) (H:=H)
        (loc 1 (by decide)) (entry 1 (by decide)) v1 mark
      have t2 := WordBootWeightAbs.compAt (C:=C) (I:=I) (σ:=σ) (H:=J)
        (loc 2 (by decide)) (entry 2 (by decide)) v2 row
      have t3 := jumpAt (C:=C) (I:=I) (σ:=σ) (H:=G) site (entry 3 (by decide))
      have preserve (q : Reg) (h : q≠.seen) (j : q≠.blocks) :
        (G.env q).val=(H.env q).val :=
        (sameEnv J j _).trans (sameEnv H h _)
      have nb : Ready G n (r+1) := by
        refine ⟨⟨?_,?_,?_,?_⟩,ownEnv J .blocks row,?_⟩
        · exact (preserve .labels (by decide) (by decide)).trans a.size
        · exact (preserve .width (by decide) (by decide)).trans a.wide
        · exact (preserve .scale (by decide) (by decide)).trans a.neg
        · exact (preserve .outer (by decide) (by decide)).trans a.one
        · exact (sameEnv J (by decide : Reg.seen ≠ .blocks) _).trans (ownEnv H .seen mark)
      obtain ⟨T,q,rs,fee,done',e1,e2⟩ := ih (fuel-1) (by omega) (r:=r+1) r' nb (by omega)
      exact ⟨T,10+(5+(5+(1+q))),.more t0 (.more t1 (.more t2 (.more t3 rs))),
        by omega,done',e1,e2⟩

#print axioms run
end WordWidthCount
