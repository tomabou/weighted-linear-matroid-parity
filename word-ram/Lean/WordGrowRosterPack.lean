import WordGrowRosterBand
import WordAuditPaper
namespace WordAudit.Foreign.Weave.Roster
set_option maxHeartbeats 1000000
set_option maxRecDepth 6500
variable {s t u:Slots} {d a r j n x z e m k q t₁ t₂ w₁ w₂:Nat} {B D N E:List Nat}

def openBand :=copy 21 10 ⋈ₛ copy 22 11
def flipBand :=copy 26 22 ⋈ₛ copy 21 11 ⋈ₛ copy 22 10
def closeBand:=copy 26 22 ⋈ₛ copy 21 10
def repack:=openBand ⋈ₛ band ⋈ₛ flipBand ⋈ₛ gather 26 24 ⋈ₛ closeBand

def side (i:Nat):Prop:=i<21 ∨ 23<i ∧ i≠26

structure Packed (s t:Slots) (a d:Nat) (xs:List Nat):Prop where
  list:Fetch t a xs
  orig:t 21=a
  finish:t 26=a+xs.length
  frame:∀i,side i→(i<a ∨ a+xs.length≤i)→(i<d ∨ d+xs.length≤i)→t i=s i

theorem rebound {xs:List Nat} (start:s 10=a) (tmp:s 11=d) (key:s 24=z)
    (source:s 22=d+xs.length) (input:Fetch s d xs) (no:z∉xs) (lo:26<a)
    (apart:a+xs.length≤d):
    ∃t,Paint (flipBand ⋈ₛ gather 26 24 ⋈ₛ closeBand) s t (10*xs.length+6) ∧
      Fetch t a xs ∧ t 21=a ∧ t 26=a+xs.length ∧
      ∀i,side i→(i<a ∨ a+xs.length≤i)→t i=s i:=by
  let l:=write s 26 (d+xs.length)
  let y:=write l 21 d
  let v:=write y 22 a
  have g₁:Paint (copy 26 22) s l 1:=by unfold l;rw [←source];exact .act _ _
  have g₂:Paint (copy 21 11) l y 1:=by unfold y;rw [←tmp];exact .act _ _
  have g₃:Paint (copy 22 10) y v 1:=by unfold v;rw [←start];exact .act _ _
  have keep (i:Nat) (h:side i):v i=s i:=by
    unfold side at h
    simp [v,y,l,write,show i≠22 by omega,show i≠21 by omega,show i≠26 by omega]
  have seq:Fetch v d xs:=by
    intro j x h
    rw [keep _ (.inr ⟨by omega,by omega⟩)]
    exact input j x h
  obtain ⟨u,run,wr,_,adv⟩:=gatherRun (s:=v) (a:=d) (d:=a) (e:=26) (r:=24)
    rfl rfl seq lo (by omega) (.inl apart) rfl (by unfold safe;decide) (by decide)
      (z:=z) key (by unfold safe;decide) (by decide)
  rw [filterKeep no] at wr adv
  let j:=write u 26 (a+xs.length)
  let t:=write j 21 a
  have g₄:Paint (copy 26 22) u j 1:=by unfold j;rw [←adv];exact .act _ _
  have cg:j 10=a:=(wr.reg (r:=10) lo (by unfold safe;decide) (by decide)).trans start
  have g₅:Paint (copy 21 10) j t 1:=by unfold t;rw [←cg];exact .act _ _
  have stay (i:Nat) (h:side i):t i=u i:=by
    unfold side at h
    simp [t,j,write,show i≠21 by omega,show i≠26 by omega]
  refine ⟨_,((g₁.join (g₂.join g₃)).join (run.join (g₄.join g₅))).le (by omega),?_,rfl,rfl,?_⟩
  · intro i x h
    rw [stay _ (.inr ⟨by omega,by omega⟩)]
    exact wr.now _ _ h
  intro i h₁ h₂
  have g:safe i:=by unfold side at h₁;unfold safe;omega
  rw [stay i h₁,wr.frame i g h₂,keep i h₁]

theorem repackRun (cfg:Setup s a d z B D N E t₁ t₂ w₁ w₂)
    (input:Fetch s a (B++D++N++E)) (lo:26<a) (apart:a+(B++D++N++E).length+2≤d)
    (ok:z∉B++D++N++E):
    ∃t,Paint repack s t (20*(B++D++N++E).length+46) ∧
      Packed s t a d (compose B D N E z t₁ t₂ w₁ w₂):=by
  let l:=write s 21 a
  let v:=write l 22 d
  have g₁:Paint (copy 21 10) s l 1:=by unfold l;rw [←cfg.origin];exact .act _ _
  have g₂:Paint (copy 22 11) l v 1:=by unfold v;rw [←cfg.scratch];exact .act _ _
  have keep (i:Nat) (h:safe i):v i=s i:=by
    unfold safe at h
    simp [v,l,write,show i≠22 by omega,show i≠21 by omega]
  have table:Setup v a d z B D N E t₁ t₂ w₁ w₂:=⟨cfg.origin,cfg.scratch,cfg.first,
    cfg.second,cfg.third,cfg.last,cfg.retR,cfg.retC,cfg.newR,cfg.newC,cfg.skip⟩
  have seq:Fetch v a (B++D++N++E):=by
    intro i x h
    rw [keep _ (.inr (by omega))]
    exact input _ _ h
  obtain ⟨w,run,wr,adv⟩:=bandRun table rfl rfl seq lo (by omega) ok
  have ld:26<d:=by omega
  have len:=composeLen B D N E z t₁ t₂ w₁ w₂
  obtain ⟨t,p,h,i,j,k⟩:=rebound
    ((wr.reg (r:=10) ld (by unfold safe;decide) (by decide)).trans table.origin)
    ((wr.reg (r:=11) ld (by unfold safe;decide) (by decide)).trans table.scratch)
    ((wr.reg (r:=24) ld (by unfold safe;decide) (by decide)).trans table.skip)
    adv wr.now (composeNo ok) lo (by omega)
  refine ⟨t,((g₁.join g₂).join (run.join p)).le (by omega),h,i,j,?_⟩
  intro i h₁ h₂ h₃
  have g:safe i:=by unfold side at h₁;unfold safe;omega
  rw [k _ h₁ h₂,wr.frame _ g h₃,keep i g]

theorem repackPeak:peak repack≤26:=by decide
theorem repackWidth:width repack=92:=by decide
#print axioms repackRun
end WordAudit.Foreign.Weave.Roster
