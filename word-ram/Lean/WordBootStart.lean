import WordBootCount

/-! Cold positive-even bootstrap: the counted dimensions are the physical
indices entering the standard matrix loader. Its legacy price tape is a
ghost used only to reuse the specification of the loaded matrix. -/
namespace WordBootStart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open WordRAM WordRAM.Native WordRAM.Ordinary WordRAM.Address
open WordBootAuxCPU (atPC leAt jumpAt)
open WordBootLoader (source atNative)

def header : List Code :=
  WordBootCount.ops ++
  [.ordinary (.le (.reg 0) (.reg 2) 11), .ordinary (.jump 32),
   .ordinary .yes] ++ List.replicate 20 (.ordinary .abort)

def prog (tail : List Code) := header ++ WordBootLoader.ops ++ tail

theorem header_size : header.length=32 := rfl

variable {b f : Nat} {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {u : Input F P} {x : Ctrl F P} {C : Codec F f} {weights : Ix b→Word b} {H : File b}

abbrev width (u : Input F P) := initial source u+(6*(u.m/2)+2)

def ghost (sc : Scalars P) (u : Input F P) (x : Ctrl F P) : Ctrl F P :=
  {x with pc := 32, value := fun r =>
    if r=0 then ParityPenalty.radius u.G u.w else
    if r=3 then sc.unitW else if r=4 then SinglePortStart.height u sc else
    if r=5 then ParityPad.penalty u sc else
    if r=6 then -(SinglePortStart.height u sc + SinglePortStart.height u sc) else 0}

omit [DecidableEq F] in
theorem ghost_entry (sc : Scalars P) (hx : PortController.Counting u x (u.m%2))
    (even : u.m%2=0) : PortController.Entry sc u (ghost sc u x) := by
  refine ⟨rfl,hx.height,hx.width,hx.zero,?_,rfl,rfl,rfl,rfl,rfl,rfl,hx.clean,hx.empty⟩
  rw [even] at hx
  exact hx.count

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem lower_reg {r j : Nat} (ix : x.index r=j) (rRoom : Small b r) (jRoom : Small b j) :
    labelAt (lower b C x) (.reg r)=j := by
  simp only [labelAt,socket,lower,idx_eq rRoom,ix,idx_eq jRoom]

omit [Field F] [DecidableEq F] in
theorem go_eq (sc : Scalars P) : atPC (lower b C x) H 32 = atNative C (ghost sc u x) H := rfl

theorem positive (sc : Scalars P) (tail : List Code) (legal : u.Legal) (even : u.m%2=0)
    (room : Small b (max 32 (width u)+32*u.m*u.n)) :
    ∃ y t, Run C ⟨image b C u,weights⟩ (prog tail) (atNative C u.start H)
      (.step (atNative C y H)) t ∧ PortController.Loaded sc u y ∧ t≤6*(u.m/2)+5+32*u.m*u.n ∧
      Bounded y (max 32 (width u)+32*u.m*u.n) := by
  let rest := [.ordinary (.le (.reg 0) (.reg 2) 11),.ordinary (.jump 32),.ordinary .yes] ++
    List.replicate 20 (.ordinary .abort) ++ WordBootLoader.ops ++ tail
  obtain ⟨z,pre,q,bounded⟩ := WordBootCount.count (u:=u) (C:=C) (weights:=weights) (H:=H) sc rest
    (room.down (by change width u ≤ _; omega))
  have q0 : Run C ⟨image b C u,weights⟩ (prog tail) (atNative C u.start H)
      (.step (atPC (lower b C z) H 2)) (6*(u.m/2)+2) := by
    have eq : atNative C z H=atPC (lower b C z) H 2 := by simp only [atNative,atPC,lower,go,q.pc]
    rw [eq] at pre
    simpa only [rest,prog,header,List.append_assoc] using pre
  have r (j : Nat) (hj : j≤32) : Small b j := room.down (by omega)
  have z2 : labelAt (lower b C z) (.reg 2)=0 := lower_reg q.zero (r 2 (by decide)) small_zero
  have z3 : labelAt (lower b C z) (.reg 3)=0 := lower_reg (q.rest.trans even) (r 3 (by decide)) small_zero
  have z0 : labelAt (lower b C z) (.reg 0)=u.m :=
    lower_reg q.height small_zero (room.down (by have h := legal.1; unfold width initial; omega))
  have st := leAt (C:=C) (I:=⟨image b C u,weights⟩) (σ:=lower b C z) (H:=H)
    (pr:=prog tail) (pc:=2) (a:=3) (c:=2) (dest:=9) (r 2 (by decide)) rfl
  rw [z2,z3,ite_eq_left (Nat.le_refl 0)] at st
  have pk := leAt (C:=C) (I:=⟨image b C u,weights⟩) (σ:=lower b C z) (H:=H)
    (pr:=prog tail) (pc:=9) (a:=0) (c:=2) (dest:=11) (r 9 (by decide)) rfl
  rw [z2,z0,ite_eq_right (Nat.not_le_of_gt legal.1)] at pk
  have j := jumpAt (C:=C) (I:=⟨image b C u,weights⟩) (σ:=lower b C z) (H:=H)
    (pr:=prog tail) (pc:=10) (dest:=32) (r 10 (by decide)) rfl
  have k : Bounded (ghost sc u z) (max 32 (width u)) :=
    ⟨Nat.le_max_left _ _,fun i => Nat.le_trans (bounded.2 i) (Nat.le_max_right _ _)⟩
  obtain ⟨y,t,run,loaded,fee,yBound⟩ := WordBootLoader.load (C:=C) (weights:=weights) (H:=H)
    header tail header_size legal even (ghost_entry sc q even) k (by unfold width; omega) room
  exact ⟨y,6*(u.m/2)+2+(1+(1+(1+t))),q0.append
    (.more st (.more pk (.more j (by rwa [go_eq sc])))),loaded,by omega,yBound⟩

#print axioms positive
end WordBootStart
