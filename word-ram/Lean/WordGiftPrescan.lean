import WordGiftLogical
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7600
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat→Nat} {g : Birth F P}

open Ordinary
open WordBootAuxCPU (atPC inst leAt jumpAt)
open WordBootGate (captureAt save ownEnv captured)
open WordBootCursor (bump addAt bump_other bump_read write_other write_read)
open Pane (Directory key address)
open Probe (index)
namespace Prescan
variable {f₀ D pc : Nat} {C : Codec F f₀} {I : InputROM b f₀}
  {σ τ υ : State b f₀} {H L : File b} {prog : List Code}
  {X : RollCode.Tape F} {name : Nat→Nat} {s : Frontline F P} {ct : Ctrl F P}

open Scan (Keep Valid load ptr done loadAt exitAt)

def side (s : Frontline F P) (i : Nat) := if i∈s.desk.shelf.rows then 0 else 1


open Decode (rowAt nameAt bumpAll Lookup labels table Data Pad fresh stable advance directory)
open Tint (number)
def draw : Cmd := .loop .terms (.test (.load .gram (lit 8) .zero (.reg .blk)) .zero (.reg .labels))
  (.both (.store .gram (lit 8) (lit 12) (.reg .old) (.reg .blk))
  (.both (.store .gram (lit 8) (lit 13) (.reg .blk) (.reg .old))
    (.store .gram (lit 8) (lit 14) (.reg .blk) (.test (.reg .hit) .zero (lit 1)))))

theorem stage (c : Const ρ) (a : tracks h 0 N (number s.desk)) (mi : i<N)
    (oi : atReg ρ .blk i)
    (e : i∈s.desk.shelf.axes → atReg ρ .old (name i) ∧ ((ρ .hit).val=0 ↔ i∈s.desk.shelf.rows)) :
    ∃q,Exec h ρ draw (if i∈s.desk.shelf.axes then table h s name i else h) q ∧ q≤195 := by
  have x := Eval.load (a:=.gram) (c.literal (h:=h) (8:Nat) (by decide))
    (show Eval h ρ .zero (0:Nat) 1 from .zero) (var_read oi)
  rw [a i mi,number] at x
  split
  next m =>
    rw [ite_eq_left m] at x
    obtain ⟨u,y⟩:=e m
    let r:=bind ρ .terms (0:Nat)
    have f : Const r:=⟨c.one,c.neg,c.space⟩
    have v : atReg r .old (name i):=u
    have w : atReg r .blk i:=oi
    have sideAt (H : Mem b) : ∃q,Eval H r (.test (.reg .hit) .zero (lit 1)) (side s i) q ∧ q≤5:=by
      unfold side
      split
      next z =>
        have h : Eval H r (.reg .hit) 0 1:=var_read (y.mpr z)
        exact ⟨_,.yes h zero_read,by decide⟩
      next z =>
        have h : (r .hit).val≠0:=mt y.mp z
        exact ⟨_,.no (.reg _) h (f.literal _ (by decide)),by decide⟩
    obtain ⟨q,t,l⟩:=sideAt (put (put h .gram 8 12 (name i) i) .gram 8 13 i (name i))
    refine ⟨_,.loop (k:=1) (.no x (by omega) (var_read c.one)) (.step .start small_zero
      (.both (.store (f.literal _ (by decide)) (f.literal _ (by decide)) (var_read v) (var_read w))
      (.both (.store (f.literal _ (by decide)) (f.literal _ (by decide)) (var_read w) (var_read v))
        (.store (f.literal _ (by decide)) (f.literal _ (by decide)) (var_read w) t)))),by omega⟩
  next m =>
    rw [ite_eq_right m] at x
    exact ⟨_,.loop (k:=0) (.yes x .zero) .start,by decide⟩

def code (pc : Nat) : List Code :=
  [.ordinary (.le (.reg 10) (.reg 11) (pc+11)),
   .ordinary (.mov (.reg 12) (.ptr 13)),
   .ordinary (.inc (.reg 12) (.reg 12)),
   .capture .hit (.ptr 12),
   .ordinary (.inc (.reg 12) (.reg 12)),
   .capture .old (.ptr 12),
   .capture .blk (.reg 11),
   .execute false draw,
   .ordinary (.inc (.reg 11) (.reg 11)),
   .ordinary (.inc (.reg 13) (.reg 13)),
   .ordinary (.jump pc),
   .ordinary (.lit (.reg 12) 0)]

structure Placed (b pc : Nat) (prog : List Code) : Prop where
  room : Small b (pc+12)
  atCode : ∀i,i<12→prog.getD (pc+i) (.ordinary .abort)=(code pc).getD i (.ordinary .abort)

theorem placed (front back : List Code) (room : Small b (front.length+12)) :
    Placed b front.length (front++code front.length++back) :=
  ⟨room,fun i h=>WordBootCell.embedded front (code front.length) back i h⟩

theorem executeAt {p q : Nat} (room : Small b p)
    (entry : prog.getD p (.ordinary .abort) = .execute false draw) (run : Exec H.main H.env draw out q) :
    Tick C I prog (atPC σ H p) (.step (atPC σ {H with main:=out} (p+1))) (q+1) := by
  unfold Tick Native.fetch atPC
  rw [show (go σ p).pc.val=p from idx_eq room,entry]
  have h : onward (go σ p) (H.save false out)=.step (atPC σ {H with main:=out} (p+1)):=by
    simp [onward,File.save,go,Ordinary.next,atPC,idx_eq room]
  unfold atPC at h
  rw [←h];exact Do.execute (lane:=false) run


structure Progress (start H : File b) (N i : Nat) (s : Frontline F P) (name : Nat→Nat) : Prop where
  active : tracks H.main 0 N (number s.desk)
  const : Const H.env
  same : Pad start.main H.main
  aux : H.aux=start.aux
  fresh : ∀ r : Reg, r ≠ .blk → r ≠ .old → r ≠ .hit → H.env r=start.env r
  partials : ∀j<i,j∈s.desk.shelf.axes→Data H.main s name j

theorem initial (h : tracks H.main 0 N (number s.desk)) (c : Const H.env) (name : Nat→Nat) :
    Progress H H N 0 s name :=
  ⟨h,c,⟨fun _ _ _ _ _ _=>rfl,fun _ _=>rfl⟩,rfl,fun _ _ _ _=>rfl,fun _ lt=>by omega⟩

theorem cycle (loc : Placed b pc prog) (h : Lookup D N s name σ) (v : Scan.Valid σ N D i)
    (mi : i<N) (a : Progress L H N i s name) :
    ∃Y q,Run C I prog (atPC σ H pc) (.step (atPC (bumpAll σ) Y pc)) q ∧
      q≤212 ∧ Progress L Y N (i+1) s name := by
  have room (i : Nat) (l : i≤12):=loc.room.down (show pc+i≤pc+12 by omega)
  have f:=a.const
  let t:=nameAt σ
  let B:=save H .hit (labelAt (rowAt σ) (.ptr 12))
  let S:=save B .old (labelAt t (.ptr 12))
  let U:=save S .blk (labelAt t (.reg 11))
  have sc : Const U.env:=⟨f.one,f.neg,f.space⟩
  have oi : atReg U.env .blk i:=by
    have eq : labelAt t (.reg 11)=i:=(stable h 11 (h.reg.down (by decide)) (by decide)).2.trans v.2.1
    exact (ownEnv S _ (captured _ _)).trans (congrArg Nat.cast eq)
  have live (m : i∈s.desk.shelf.axes) : atReg U.env .old (name i) ∧
      ((U.env .hit).val=0 ↔ i∈s.desk.shelf.rows):=by
    obtain ⟨e,b⟩:=labels h v mi m
    have r : atReg S.env .old (name i):=
      (ownEnv _ _ (captured _ _)).trans (congrArg Nat.cast e)
    have z : atReg B.env .hit (labelAt (rowAt σ) (.ptr 12)):=ownEnv _ _ (captured _ _)
    refine ⟨r,?_⟩
    change (B.env .hit).val=0 ↔ _
    unfold atReg at z
    rw [z,Int.natCast_eq_zero];exact b
  obtain ⟨q,drawn,lq⟩:=stage sc (show tracks U.main 0 N (number s.desk) from a.active) mi oi live
  let Y:={U with main:=if i∈s.desk.shelf.axes then table H.main s name i else H.main}
  have test:=leAt (C:=C) (I:=I) (σ:=σ) (H:=H) (a:=10) (c:=11) (dest:=pc+11)
    (room 0 (by decide)) (loc.atCode 0 (by decide))
  rw [v.1,v.2.1,ite_eq_right (by omega)] at test
  have rd:=loadAt (C:=C) (I:=I) (σ:=σ) (H:=H) (room 1 (by decide)) (loc.atCode 1 (by decide))
  have a₁:=addAt (C:=C) (I:=I) (σ:=load σ) (H:=H) (r:=12) (room 2 (by decide)) (loc.atCode 2 (by decide))
  have seen:=captureAt (C:=C) (I:=I) (σ:=rowAt σ) (H:=H) (dst:=.hit) (a:=.ptr 12)
    (room 3 (by decide)) (loc.atCode 3 (by decide))
  have a₂:=addAt (C:=C) (I:=I) (σ:=rowAt σ) (H:=B) (r:=12) (room 4 (by decide)) (loc.atCode 4 (by decide))
  have inner:=captureAt (C:=C) (I:=I) (σ:=t) (H:=B) (dst:=.old) (a:=.ptr 12)
    (room 5 (by decide)) (loc.atCode 5 (by decide))
  have outer:=captureAt (C:=C) (I:=I) (σ:=t) (H:=S) (dst:=.blk) (a:=.reg 11)
    (room 6 (by decide)) (loc.atCode 6 (by decide))
  have set:=executeAt (C:=C) (I:=I) (σ:=t) (H:=U) (room 7 (by decide)) (loc.atCode 7 (by decide)) drawn
  have i₁:=addAt (C:=C) (I:=I) (σ:=t) (H:=Y) (r:=11) (room 8 (by decide)) (loc.atCode 8 (by decide))
  have i₂:=addAt (C:=C) (I:=I) (σ:=bump t 11) (H:=Y) (r:=13) (room 9 (by decide)) (loc.atCode 9 (by decide))
  have j:=jumpAt (C:=C) (I:=I) (σ:=bumpAll σ) (H:=Y) (dest:=pc) (room 10 (by decide)) (loc.atCode 10 (by decide))
  refine ⟨Y,_,.more test (.more rd (.more a₁ (.more seen (.more a₂ (.more inner (.more outer
    (.more set (.more i₁ (.more i₂ (.one j)))))))))),by omega,?_⟩
  have si : Small b i:=h.small.down (by omega)
  have sn (j : Nat) (m : j<N) (mj : j∈s.desk.shelf.axes) : Small b (name j):=by
    obtain ⟨_,_,_,_,r,_⟩:=h.atKey j m mj
    rw [←r];exact Fin.isLt _
  have keep : Pad H.main Y.main:=by
    have b : Pad H.main H.main:=⟨fun _ _ _ _ _ _=>rfl,fun _ _=>rfl⟩
    dsimp only [Y];split
    next m=>exact (fresh f.space si (sn i mi m) b s).1
    exact b
  refine ⟨?_,sc,⟨fun _ x _ y ne z=>(keep.gr _ x _ y ne z).trans (a.same.gr _ x _ y ne z),
    fun _ u=>(keep.other _ u).trans (a.same.other _ u)⟩,a.aux,?_,?_⟩
  · intro t m
    rw [keep.gr _ (f.space.down (by decide)) 0 (f.space.down (by decide)) (.inr (.inl (by decide))),a.active _ m]
  · intro r x y z;simp [Y,U,S,B,save,bind,x,y,z,a.fresh r x y z]
  intro j mj l
  dsimp only [Y];split
  next m =>
    obtain ⟨_,u,r⟩:=fresh f.space si (sn i mi m) a.same s
    by_cases e : j=i
    · subst j;exact u
    exact r _ e (fun eq=>e (h.inj j i l m eq)) (h.small.down (by omega)) (sn _ (by omega) l) (a.partials j (by omega) l)
  next m=>
    have ne : j≠i:=fun e=>m (e ▸ l)
    exact a.partials j (by omega) l

theorem full (loc : Placed b pc prog) (h : Lookup D N s name σ) (v : Scan.Valid σ N D i)
    (mi : i≤N) (a : Progress L H N i s name) :
    ∃τ Y q,Run C I prog (atPC σ H pc) (.step (atPC τ Y (pc+12))) q ∧
      q≤212*(N-i)+2 ∧ Progress L Y N N s name ∧ Keep σ τ ∧ Scan.Valid τ N D N ∧ index τ 12=0 := by
  suffices aux : ∀n,N=i+n →
    ∃τ Y q,Run C I prog (atPC σ H pc) (.step (atPC τ Y (pc+12))) q ∧
      q≤212*(N-i)+2 ∧ Progress L Y N N s name ∧ Keep σ τ ∧ Scan.Valid τ N D N ∧ index τ 12=0
      from aux _ (Nat.add_sub_of_le mi).symm
  intro n
  induction n generalizing H σ i with
  | zero =>
    intro eq
    have : i=N:=by omega
    subst i
    have test:=leAt (C:=C) (I:=I) (σ:=σ) (H:=H) (a:=10) (c:=11) (dest:=pc+11)
      (show Small b pc from loc.room.down (by omega)) (loc.atCode 0 (by decide))
    rw [v.1,v.2.1,ite_eq_left (Nat.le_refl _)] at test
    have fin:=exitAt (C:=C) (I:=I) (σ:=σ) (H:=H)
      (loc.room.down (show pc+11≤pc+12 by omega)) (loc.atCode 11 (by decide))
    have held (i : Nat) (si : Small b i) (ne : i≠12) :
        labelAt (done σ) (.reg i)=labelAt σ (.reg i):=write_other _ _ (h.reg.down (by decide)) si ne
    exact ⟨_,_,_,.more test (.one fin),by omega,a,⟨fun i s _ n _=>held i s n,rfl,rfl⟩,
      ⟨(held _ (h.reg.down (by decide)) (by decide)).trans v.1,
       (held _ (h.reg.down (by decide)) (by decide)).trans v.2.1,
       (held _ (h.reg.down (by decide)) (by decide)).trans v.2.2⟩,write_read _ _ small_zero⟩
  | succ n ih =>
    intro eq
    obtain ⟨Y,q,run,len,b⟩:=cycle (C:=C) (I:=I) loc h v (by omega) a
    obtain ⟨keep,next⟩:=advance h v (by omega)
    obtain ⟨τ,U,t,rs,c,f,fr,start,last⟩:=ih (h.keep keep) next (by omega) b (by omega)
    exact ⟨τ,U,_,run.append rs,by omega,f,keep.trans fr,start,last⟩

theorem scan (loc : Placed b pc prog) (d : Directory b n D N X s name)
    (disp : Consult.Display C ct X σ n) (model : WordField.Indexed s name t)
    (start : Scan.Valid σ N D 0) (live : tracks H.main 0 N (number s.desk)) (c : Const H.env) :
    ∃τ Y q,Run C I prog (atPC σ H pc) (.step (atPC τ Y (pc+12))) q ∧
      q≤212*N+2 ∧ Progress H Y N N s name ∧ Consult.Display C ct X τ n := by
  have a:=directory d disp model
  obtain ⟨τ,Y,q,r,l,p,k,h,z⟩:=full (C:=C) (I:=I) loc a start (Nat.zero_le _) (initial (s:=s) live c name)
  have hi:=d.hi
  refine ⟨τ,Y,q,r,l,p,?_,k.data.trans disp.data,k.out.trans disp.out,?_⟩
  · intro i si f
    unfold StencilQuiet.Fixed at f
    rw [k.fixed _ si (by omega) (by omega) (by omega),disp.fixed _ si (by unfold StencilQuiet.Fixed;omega)]
  intro i u
  by_cases e : i=11
  · subst i;have q : index τ 11=N:=h.2.1;omega
  by_cases g : i=12
  · subst i;omega
  by_cases l : i=13
  · subst i;have q : index τ 13=Pane.key D N N:=h.2.2
    unfold Pane.key at q;omega
  rw [k.fixed _ (a.reg.down (by omega)) e g l];exact disp.low i u

#print axioms scan
end Prescan
end WordRAM.Native.Low32.Chrono

