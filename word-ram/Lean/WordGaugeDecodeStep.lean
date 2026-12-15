import WordGaugeDecodeKey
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
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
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
namespace Decode
variable {f₀ D pc : Nat} {C : Codec F f₀} {I : InputROM b f₀}
  {σ τ υ : State b f₀} {H L : File b} {prog : List Code}
  {X : RollCode.Tape F} {name : Nat→Nat} {s : Frontline F P} {ct : Ctrl F P}

open Scan (Keep Valid load ptr done loadAt exitAt)

def code (pc : Nat) : List Code :=
  [.ordinary (.le (.reg 10) (.reg 11) (pc+11)),
   .ordinary (.mov (.reg 12) (.ptr 13)),
   .ordinary (.inc (.reg 12) (.reg 12)),
   .capture .seen (.ptr 12),
   .ordinary (.inc (.reg 12) (.reg 12)),
   .capture .inner (.ptr 12),
   .capture .outer (.reg 11),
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
  active : Present H.main N s.desk.shelf.axes
  const : Const H.env
  same : Pad start.main H.main
  aux : H.aux=start.aux
  fresh : ∀r,r≠.outer→r≠.inner→r≠.seen→H.env r=start.env r
  partials : ∀j<i,j∈s.desk.shelf.axes→Data H.main s name j

theorem initial (h : Present H.main N s.desk.shelf.axes) (c : Const H.env) (name : Nat→Nat) :
    Progress H H N 0 s name :=
  ⟨h,c,⟨fun _ _ _ _ _ _=>rfl,fun _ _=>rfl⟩,rfl,fun _ _ _ _=>rfl,fun _ lt=>by omega⟩

theorem cycle (loc : Placed b pc prog) (h : Lookup D N s name σ) (v : Scan.Valid σ N D i)
    (mi : i<N) (a : Progress L H N i s name) :
    ∃Y q,Run C I prog (atPC σ H pc) (.step (atPC (bumpAll σ) Y pc)) q ∧
      q≤212 ∧ Progress L Y N (i+1) s name := by
  have room (i : Nat) (l : i≤12):=loc.room.down (show pc+i≤pc+12 by omega)
  have f:=a.const
  let t:=nameAt σ
  let B:=save H .seen (labelAt (rowAt σ) (.ptr 12))
  let S:=save B .inner (labelAt t (.ptr 12))
  let U:=save S .outer (labelAt t (.reg 11))
  have sc : Const U.env:=⟨f.one,f.neg,f.space⟩
  have oi : atReg U.env .outer i:=by
    have eq : labelAt t (.reg 11)=i:=(stable h 11 (h.reg.down (by decide)) (by decide)).2.trans v.2.1
    exact (ownEnv S _ (captured _ _)).trans (congrArg Nat.cast eq)
  have live (m : i∈s.desk.shelf.axes) : atReg U.env .inner (name i) ∧
      ((U.env .seen).val=0 ↔ i∈s.desk.shelf.rows):=by
    obtain ⟨e,b⟩:=labels h v mi m
    have r : atReg S.env .inner (name i):=
      (ownEnv _ _ (captured _ _)).trans (congrArg Nat.cast e)
    have z : atReg B.env .seen (labelAt (rowAt σ) (.ptr 12)):=ownEnv _ _ (captured _ _)
    refine ⟨r,?_⟩
    change (B.env .seen).val=0 ↔ _
    unfold atReg at z
    rw [z,Int.natCast_eq_zero];exact b
  obtain ⟨q,drawn,lq⟩:=stage sc (show Present U.main N s.desk.shelf.axes from a.active) mi oi live
  let Y:={U with main:=if i∈s.desk.shelf.axes then table H.main s name i else H.main}
  have test:=leAt (C:=C) (I:=I) (σ:=σ) (H:=H) (a:=10) (c:=11) (dest:=pc+11)
    (room 0 (by decide)) (loc.atCode 0 (by decide))
  rw [v.1,v.2.1,ite_eq_right (by omega)] at test
  have rd:=loadAt (C:=C) (I:=I) (σ:=σ) (H:=H) (room 1 (by decide)) (loc.atCode 1 (by decide))
  have a₁:=addAt (C:=C) (I:=I) (σ:=load σ) (H:=H) (r:=12) (room 2 (by decide)) (loc.atCode 2 (by decide))
  have seen:=captureAt (C:=C) (I:=I) (σ:=rowAt σ) (H:=H) (dst:=.seen) (a:=.ptr 12)
    (room 3 (by decide)) (loc.atCode 3 (by decide))
  have a₂:=addAt (C:=C) (I:=I) (σ:=rowAt σ) (H:=B) (r:=12) (room 4 (by decide)) (loc.atCode 4 (by decide))
  have inner:=captureAt (C:=C) (I:=I) (σ:=t) (H:=B) (dst:=.inner) (a:=.ptr 12)
    (room 5 (by decide)) (loc.atCode 5 (by decide))
  have outer:=captureAt (C:=C) (I:=I) (σ:=t) (H:=S) (dst:=.outer) (a:=.reg 11)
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
    rw [keep.gr _ (f.space.down (by decide)) 3 (f.space.down (by decide)) (.inr (.inl (by decide))),a.active _ m]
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

#print axioms cycle
end Decode
end WordRAM.Native.Low32.Chrono
