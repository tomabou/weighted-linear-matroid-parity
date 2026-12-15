import WordGrowRosterPiece
namespace WordAudit.Foreign.Weave.Roster
set_option maxHeartbeats 1200000
set_option maxRecDepth 6400
variable {s t u:Slots} {d a r j n x z e m k q t₁ t₂ w₁ w₂:Nat} {B D N E:List Nat}

def band:Plot:=phase 12 24 19 ⋈ₛ gather 13 17 ⋈ₛ phase 14 24 20 ⋈ₛ gather 15 18

structure Setup (s:Slots) (a d z:Nat) (B D N E:List Nat) (t₁ t₂ w₁ w₂:Nat):Prop where
  origin:s 10=a
  scratch:s 11=d
  first:s 12=a+B.length
  second:s 13=a+B.length+D.length
  third:s 14=a+B.length+D.length+N.length
  last:s 15=a+B.length+D.length+N.length+E.length
  retR:s 17=t₁
  retC:s 18=t₂
  newR:s 19=w₁
  newC:s 20=w₂
  skip:s 24=z

theorem bandRun (cfg:Setup s a d z B D N E t₁ t₂ w₁ w₂)
    (src:s 21=a) (dst:s 22=d) (input:Fetch s a (B++D++N++E))
    (lo:26<a) (apart:a+(B++D++N++E).length≤d) (ok:z∉B++D++N++E):
    ∃t,Paint band s t (10*(B++D++N++E).length+18) ∧
      Wrote s t d (compose B D N E z t₁ t₂ w₁ w₂) ∧
      t 22=d+(compose B D N E z t₁ t₂ w₁ w₂).length:=by
  obtain ⟨bdn,ee⟩:=input.split
  obtain ⟨bd,nn⟩:=bdn.split
  obtain ⟨bb,dd⟩:=bd.split
  simp only [List.length_append] at apart nn ee
  rw [←Nat.add_assoc] at nn
  rw [←Nat.add_assoc,←Nat.add_assoc] at ee
  simp only [List.mem_append,not_or] at ok
  have ld:26<d:=by omega
  obtain ⟨v,rv,fv,srcv,dstv⟩:=mergePhase src dst bb ld lo (by omega)
    cfg.first (by unfold safe; decide) (by decide) cfg.skip ok.1.1.1 cfg.newR
      (by unfold safe;decide) (by decide)
  have h₁:Fetch v (a+B.length) D:=fv.transport dd (by omega) (.inr (by omega))
  obtain ⟨w,rw,fw,srcw,dstw⟩:=gatherRun srcv dstv h₁ (by omega) (by omega) (.inr (by omega))
    ((fv.reg (r:=13) ld (by unfold safe;decide) (by decide)).trans cfg.second)
    (by unfold safe;decide) (by decide)
    ((fv.reg (r:=17) ld (by unfold safe;decide) (by decide)).trans cfg.retR)
    (by unfold safe;decide) (by decide)
  have ww:=fv.merge fw ld
  rw [Nat.add_assoc,←List.length_append] at dstw
  have h₂:Fetch w (a+B.length+D.length) N:=ww.transport nn (by omega) (.inr (by omega))
  obtain ⟨y,ry,fy,srcy,dsty⟩:=mergePhase srcw dstw h₂ (by omega) (by omega) (by omega)
    ((ww.reg (r:=14) ld (by unfold safe;decide) (by decide)).trans cfg.third)
    (by unfold safe;decide) (by decide)
    ((ww.reg (r:=24) ld (by unfold safe;decide) (by decide)).trans cfg.skip) ok.1.2
    ((ww.reg (r:=20) ld (by unfold safe;decide) (by decide)).trans cfg.newC)
    (by unfold safe;decide) (by decide)
  have wy:=ww.merge fy ld
  rw [Nat.add_assoc,←List.length_append] at dsty
  have h₃:Fetch y (a+B.length+D.length+N.length) E:=wy.transport ee (by omega) (.inr (by omega))
  obtain ⟨t,rt,ft,_,dstt⟩:=gatherRun srcy dsty h₃ (by omega) (by omega) (.inr (by omega))
    ((wy.reg (r:=15) ld (by unfold safe;decide) (by decide)).trans cfg.last)
    (by unfold safe;decide) (by decide)
    ((wy.reg (r:=18) ld (by unfold safe;decide) (by decide)).trans cfg.retC)
    (by unfold safe;decide) (by decide)
  have wt:=wy.merge ft ld
  refine ⟨t,(rv.join (rw.join (ry.join rt))).le (by simp only [List.length_append];omega),?_,?_⟩
  · simpa only [compose,List.append_assoc] using wt
  simp only [compose,List.length_append] at dstt ⊢
  omega

#print axioms bandRun
end WordAudit.Foreign.Weave.Roster
