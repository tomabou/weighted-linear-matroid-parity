import PortArmScratch
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Stream the remaining suffixes through a two-hop label-to-owner
lookup; repeated marks are ordinary idempotent writes, not a set oracle. -/
namespace PortArm
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortChart.Replay (Untouched jumped hop hopRun)
open StencilPort (header)
open TensorBlocks (Table)
open PortBill (physical)
open PortScanArena (mark dynamic Stays Arena)
set_option maxHeartbeats 920000
set_option maxRecDepth 5000
variable {F P : Type} {x y z : Ctrl F P} {u : Input F P} {tab : Table}
  {N A B T L D t b i j p q k R : Nat} {f : Nat→Nat} {g : Nat→Bool}

open ForestLine.Executable (Book Desk Cutout trim)
namespace Stack
variable {s : Book P} {z₀ z₁ xs ys : List Nat} {E H V J a c d e h r : Nat}


def stroke : List Atom := [.get 19 21,.get 19 19,.save 19 20,.inc 21]
def spray := loop (.le 22 21) (block stroke)
def brush (a b : Nat) := block [.mov 21 a,.mov 22 b,.lit 20 1] ;;ₚ spray
def dab := block [.lit 20 1,.save 26 20]
def color := brush 12 13 ;;ₚ brush 14 15 ;;ₚ dab


variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]


theorem sprayRun (sc : Scalars P) (u : Input F P)
    (low : 36<T) (d : Directory T N x s) (pile : Pile T x B E xs) (lo : limit T N≤B)
    (fit : ∀ j∈xs,j<N) (beg : x.index 21=B) (last : x.index 22=E) (one : x.index 20=1) :
    ∃ y, Runs sc u spray x y (6*xs.length+1) ∧ Scratch T N x y ∧
      Ink T N x y (xs.map s.g.block) := by
  induction xs generalizing x B with
  | nil =>
    have l : B=E := pile.len
    have stop : test x (.le 22 21) := by rw [test,beg,last,l];omega
    exact ⟨x,Runs.stop sc u stop _,Scratch.refl _ _ _,fun _ _=>by simp⟩
  | cons i xs ih =>
    obtain ⟨head,more,p⟩ := pile.pop
    have h : ¬test x (.le 22 21) := by rw [test,beg,last];omega
    have sm := fit i (by simp)
    have ok := d.slots.bounded _ sm
    let a := setI (setI x 19 (slot T i)) 19 (owner T N (s.g.block i))
    let b := setI a (owner T N (s.g.block i)) 1
    let c := setI b 21 (B+1)
    have top : 36<owner T N (s.g.block i) := by unfold owner;omega
    have fetch : act sc (act sc x (.get 19 21)) (.get 19 19)=a := by
      rw [act,act,beg,head,set_eq,set_ne _ _ (by unfold slot;omega),d.slots.addr _ sm]
    have write : act sc a (.save 19 20)=b := by
      have e : a.index 20=1 := by simp [a,setI,put,one]
      rw [act,e,show a.index 19=_ from set_eq _ _ _]
    have e : act sc b (.inc 21)=c := by
      have v : b.index 21=B := by simp [b,a,setI,put,show 21≠owner T N (s.g.block i) by omega,beg]
      rw [act,v]
    have step : Runs sc u (block stroke) x c 4 := by
      have r := straight sc u x stroke
      simp only [stroke,after,fetch,write,e] at r
      exact r
    have a' : Untouched x a 18 23 :=
      ⟨fun _ l=>(set_ne _ _ (by omega)).trans (set_ne _ _ (by omega)),rfl,rfl,rfl⟩
    have c' : Untouched b c 18 23 := ⟨fun _ l=>set_ne _ _ (by omega),rfl,rfl,rfl⟩
    have m := ((Scratch.fresh T N a').trans (Scratch.store _ _ _ 1 ok)).trans (Scratch.fresh _ _ c')
    have dye : Ink T N x c [s.g.block i] := by
      intro j q
      rw [c'.same _ (by unfold owner;omega)]
      exact (ink a T N (s.g.block i)).move (x:=x)
        (fun k l=>a'.same _ (by unfold owner;omega)) _ q
    have pc : Pile T c (B+1) E xs := p.move (fun j l g=>m.keep.same _
      (by unfold limit at lo;omega) (by omega))
    have stop : c.index 22=E := by simp [c,b,a,setI,put,last,show 22≠owner T N (s.g.block i) by omega]
    have flag : c.index 20=1 := by simp [c,b,a,setI,put,one,show 20≠owner T N (s.g.block i) by omega]
    obtain ⟨y,r,n,v⟩ := ih (m.directory low d) pc (by omega)
      (fun j h=>fit _ (List.mem_cons_of_mem _ h)) (set_eq _ _ _) stop flag
    exact ⟨y,(Runs.again h step r).mono (by simp;omega),m.trans n,dye.concat v⟩

theorem brushRun (sc : Scalars P) (u : Input F P)
    (low : 36<T) (d : Directory T N x s) (v : View T N x a b xs) (hb : b≤17) :
    ∃ y, Runs sc u (brush a b) x y (48*N+4) ∧ Scratch T N x y ∧
      Ink T N x y (xs.map s.g.block) := by
  let z := after sc x [.mov 21 a,.mov 22 b,.lit 20 1]
  have e : Runs sc u (block [.mov 21 a,.mov 22 b,.lit 20 1]) x z 3 := straight sc u _ _
  have m : Untouched x z 18 23 := by
    refine ⟨?_,rfl,rfl,rfl⟩
    intro i h;simp only [z,after,act];repeat rw [set_ne _ _ (by omega)]
  have lo := v.lo
  have hi := v.hi
  have len := v.pile.len
  unfold limit at lo
  have p := v.pile.move (y:=z) (fun j l _=>m.same _ (by omega))
  have f := Scratch.fresh T N m
  obtain ⟨y,r,n,g⟩ := sprayRun sc u low (f.directory low d) p v.lo v.fit
    (by simp [z,after,act,setI,put]) (by simp [z,after,act,setI,put,show b≠21 by omega])
    (set_eq _ _ _)
  exact ⟨y,(e.seq r).mono (by omega),f.trans n,g.move (fun _ _=>m.same _ (by unfold owner;omega))⟩

theorem dabRun (sc : Scalars P) (u : Input F P) (low : 36<T)
    (tip : x.index 26=owner T N k) (small : k<N) :
    ∃ y, Runs sc u dab x y 2 ∧ Scratch T N x y ∧ Ink T N x y [k] := by
  let z := setI x 20 1
  let y := setI z (owner T N k) 1
  have e : Runs sc u dab x y 2 := by
    have h := straight sc u x [.lit 20 1,.save 26 20]
    simp only [after,act,set_ne _ _ (show 26≠20 by decide),set_eq,tip] at h
    exact h
  have f : Untouched x z 18 23 := ⟨fun _ l=>set_ne _ _ (by omega),rfl,rfl,rfl⟩
  exact ⟨y,e,(Scratch.fresh _ _ f).trans (Scratch.store _ _ _ _ small),
    (ink z T N k).move (fun _ _=>f.same _ (by unfold owner;omega))⟩

#print axioms brushRun
#print axioms dabRun
end Stack
end PortArm
