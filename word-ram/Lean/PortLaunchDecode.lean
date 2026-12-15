import PortLaunchSpin

/-! Normalize the two absolute launch names by subtracting the
recovered ordinary count, and return a concrete finite decoder.
The instruction list depends on the fixed table only. -/
namespace PortLaunch
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart PortWeighted
  PortController ParityPrice PortPivot
open TensorBlocks (Table)
open ParityPriceDigits (count)

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {D : Job F P} {t : Table} {x y : Ctrl F P} {w : Counters P} {j : Nat}

def adjustOps : List Atom := [.dec 15,.dec 16,.inc 26]
def adjust := block [.dec 13,.lit 26 0] ;;ₚ loop (.le 13 26) (block adjustOps)
def decoder (t : Table) := prepare t ;;ₚ walk ;;ₚ adjust

def latch (x : Ctrl F P) : Bid := ⟨x.index 14,x.index 15,x.index 16⟩
def origin (x : Ctrl F P) : Lex P := ⟨x.value 3,x.value 4⟩

structure Decoded (t : Table) (D : Job F P) (x : Ctrl F P) : Prop where
  fresh : Fresh t D x
  cols : x.index 10 = D.u.n
  rows : x.index 12 = D.u.m
  bound : x.index 13 = count D.u
  winner : latch x = D.d
  pairs : x.index 17 = grand D.u
  time : origin x = -stamp D

theorem Decoded.jump (a : Decoded t D x) (p : Nat) : Decoded t D (ParityRectRun.jump x p) :=
  ⟨((Still.refl x).jump p).fresh a.fresh,a.cols,a.rows,a.bound,a.winner,a.pairs,a.time⟩

structure Trim (t : Table) (D : Job F P) (i : Nat) (x : Ctrl F P) : Prop where
  fresh : Fresh t D x
  n : x.index 10 = D.u.n
  m : x.index 12 = D.u.m
  c : x.index 13 = count D.u
  l : x.index 14 = D.d.line
  a : x.index 15 = tLine D - i
  b : x.index 16 = mLine D - i
  total : x.index 17 = grand D.u
  time : origin x = -stamp D
  progress : x.index 26 = i

theorem Ended.adjust (a : Ended t D x) :
    ∃ y, Runs D.sc D.u PortLaunch.adjust x y (5*count D.u+3) ∧ Decoded t D y := by
  have start : Trim t D 0 (after D.sc x [.dec 13,.lit 26 0]) := by
    refine ⟨(afterLow _ _ _ (by decide : [.dec 13,.lit 26 0].all lowAtom=true)).fresh a.fresh,
      a.n,a.m,?_,a.l,a.a,a.b,a.total,ParityPrice.ext a.main a.aux,rfl⟩
    change x.index 13-1=_
    rw [a.c,Nat.add_sub_cancel]
  have next (j : Nat) (h : j < count D.u) (z : Ctrl F P) (p : Trim t D j z) :
      ¬test z (.le 13 26) ∧ ∃ v, Runs D.sc D.u (block adjustOps) z v 3 ∧ Trim t D (j+1) v := by
    refine ⟨by rw [test,p.c,p.progress];omega,_,straight _ _ _ adjustOps,
      ⟨(afterLow _ _ _ (by decide : adjustOps.all lowAtom = true)).fresh p.fresh,
       p.n,p.m,p.c,p.l,?_,?_,p.total,p.time,congrArg Nat.succ p.progress⟩⟩
    · change z.index 15-1=_
      rw [p.a,Nat.sub_sub]
    change z.index 16-1=_
    rw [p.b,Nat.sub_sub]
  obtain ⟨z,q,v⟩ := iterate (Trim t D) start next (fun z p => by rw [test,p.c,p.progress];omega)
  refine ⟨z,((straight _ _ _ [.dec 13,.lit 26 0]).seq q).mono ?_,
      v.fresh,v.n,v.m,v.c,?_,v.total,v.time⟩
  · change 2+(count D.u*(3+2)+1) ≤ _
    omega
  rw [latch,v.l,v.a,v.b,tLine,mLine,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]

variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem decodeRun (h : Fresh t D x) :
    ∃ z, Runs D.sc D.u (decoder t) x z (640*D.u.n) ∧ Decoded t D z := by
  obtain ⟨y,r,v,w,c,d⟩ := prepared h
  have a : Scan t D 0 y := ⟨v,w,c,d⟩
  obtain ⟨z,q,p⟩ := a.run (grand D.u) (Nat.zero_add _)
  obtain ⟨f,m,data⟩ := p.adjust
  refine ⟨_,(r.seq (q.seq m)).mono ?_,data⟩
  have := D.positive
  have := D.cap
  have := D.m
  unfold grand
  omega

theorem Decoded.readback (a : Decoded t D x) :
    latch x = bid D.u D.sc x ∧ origin x = -signedTime D.u D.sc x := by
  rw [exactBid a.fresh.signed,exactTime a.fresh.signed]
  exact ⟨a.winner,a.time⟩

#print axioms Decoded.jump
#print axioms Ended.adjust
#print axioms decodeRun
#print axioms Decoded.readback

end PortLaunch
