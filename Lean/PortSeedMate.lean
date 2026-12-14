import PortTwinSelect
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! A literal linear scan of an arbitrary matching order. We use
a parallel two-word pointer stream against ONE scratch mask. Only
the pointers are saved; a separate unary difference recovers raw ids. -/
namespace PortTwin
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live Returned)
open PortGauge.Deck (Gap Guard Anchor Saved Changes Still Focus Source Copy key steer steerFee)
open StencilGaugeLane (flags)
open ParityPeelPass (Gate)
open ParityInstall (Tags write build)
open PortChart.Replay (Untouched)
set_option maxHeartbeats 1900000
set_option maxRecDepth 6300
set_option linter.unusedSectionVars false

variable {F P : Type} {u : Input F P} {t : Table} {x y z : Ctrl F P}
    {N M A J E k i j n : Nat} {ps : List (Gate Nat)} {p : Gate Nat}
    {a : Tags Nat} {m : Nat→Nat} {s s₁ s₂ : Store F} {l : Nat}
    {col rev : Bool}

namespace Seed
open StencilPivotQueue (Pairs words)
variable {xs : Pairs} {P₀ b d r : Nat}

def arcs (x : Ctrl F P) (M : Nat) : Nat → Pairs → Prop
  | _,[] => True
  | b,(i,j)::xs => x.index b=M+i ∧ x.index (b+1)=M+j ∧ arcs x M (b+2) xs

theorem arcs.keep (h : arcs x M b xs)
    (e : ∀k,b≤k → k<b+2*xs.length → y.index k=x.index k) :
    arcs y M b xs := by
  induction xs generalizing b with
  | nil => trivial
  | cons a xs ih =>
    obtain ⟨i,j⟩ := a
    rw [List.length_cons] at e
    exact ⟨(e _ (by omega) (by omega)).trans h.1,(e _ (by omega) (by omega)).trans h.2.1,
      ih h.2.2 (fun _ _ _=>e _ (by omega) (by omega))⟩

def points (M : Nat) (p : Gate Nat) (x : Ctrl F P) (i j : Nat) :=
  x.index (M+i)=(p.mark i).toNat ∧ x.index (M+j)=(p.mark j).toNat

def hit (M i j : Nat) (x : Ctrl F P) := x.index 17=M+i ∧ x.index 18=M+j

def next : List Atom := [.get 13 12,.get 14 13,.inc 12,.get 15 12,.get 16 15,.inc 12]
def pick : List Atom := [.mov 17 13,.mov 18 15]
def visit := block next ;;ₚ fork (.le 14 16) skip (block pick)
def probe := loop (.le 46 12) visit
def seek := block [.mov 12 45] ;;ₚ probe

theorem trans (h : Untouched x y i j) (g : Untouched y z i j) :
    Untouched x z i j := ⟨fun _ l=>(g.same _ l).trans (h.same _ l),
      g.field.trans h.field,g.val.trans h.val,g.res.trans h.res⟩

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem visitRun (sc : Scalars P) (u : Input F P) (lo : 49≤b) (mask : 49≤M)
    (h : x.index 12=b) (l : x.index b=M+i) (r : x.index (b+1)=M+j)
    (q : points M p x i j) :
    ∃ y, Runs sc u visit x y 10 ∧ Untouched x y 12 18 ∧ y.index 12=b+2 ∧
      ((p.mark i=true ∧ p.mark j=false) ∧ hit M i j y ∨
        ¬(p.mark i=true ∧ p.mark j=false) ∧ y.index 17=x.index 17 ∧ y.index 18=x.index 18) := by
  let z := after sc x next
  have e : Runs sc u (block next) x z 6 := straight sc u x _
  have fix : Untouched x z 12 16 := by
    refine ⟨?_,rfl,rfl,rfl⟩
    intro k a
    simp only [z,next,after,act];repeat rw [set_ne _ _ (by omega)]
  have data : z.index 13=M+i ∧ z.index 15=M+j ∧
      z.index 14=(p.mark i).toNat ∧ z.index 16=(p.mark j).toNat ∧ z.index 12=b+2 := by
    simp (disch:=omega) [z,next,after,act,setI,put,h,l,r,q.1,q.2,if_neg (show b ≠ 11 by omega),if_neg (show b ≠ 12 by omega),if_neg (show b ≠ 13 by omega),if_neg (show M+i ≠ 13 by omega),if_neg (show M+j ≠ 15 by omega),if_neg (show M+j ≠ 12 by omega),if_neg (show M+j ≠ 14 by omega),if_neg (show M+j ≠ 13 by omega)]
  obtain ⟨a,f,g,r',c⟩ := data
  by_cases yes : test z (.le 14 16)
  · have neg : ¬(p.mark i=true ∧ p.mark j=false) := by
      rintro ⟨l,r⟩
      rw [test,g,r',l,r] at yes;exact (by decide : ¬true.toNat≤false.toNat) yes
    exact ⟨z,(e.seq (Runs.yes yes (Runs.skip sc u z) (block pick))).mono (by decide),
      ⟨fun _ q=>fix.same _ (by omega),rfl,rfl,rfl⟩,c,.inr ⟨neg,rfl,rfl⟩⟩
  have ok : p.mark i=true ∧ p.mark j=false := by
    rw [test,g,r'] at yes
    cases s : p.mark i <;> cases t : p.mark j <;> simp [s,t] at yes ⊢
  let y := after sc z pick
  refine ⟨y,e.seq (Runs.no yes (straight sc u z pick) skip),⟨?_,rfl,rfl,rfl⟩,c,.inl ⟨ok,a,f⟩⟩
  intro k hk
  simp only [y,pick,after,act];repeat rw [set_ne _ _ (by omega)]
  exact fix.same _ (by omega)

theorem probeRun (sc : Scalars P) (u : Input F P) (lo : 49≤b) (mask : 49≤M)
    (c : x.index 12=b) (endAt : x.index 46=b+2*xs.length)
    (data : arcs x M b xs) (bits : ∀e∈xs,points M p x e.1 e.2)
    (l : p.mark i=true) (r : p.mark j=false)
    (only : ∀e∈xs,p.mark e.1=true → p.mark e.2=false → e=(i,j))
    (live : (i,j)∈xs ∨ hit M i j x) :
    ∃ y, Runs sc u probe x y (12*xs.length+1) ∧ Untouched x y 12 18 ∧ hit M i j y := by
  induction xs generalizing b x with
  | nil =>
    have stop : test x (.le 46 12) := by rw [test,endAt,c];simp
    exact ⟨x,Runs.stop sc u stop visit,Untouched.refl _ _ _,live.resolve_left (by simp)⟩
  | cons a xs ih =>
    obtain ⟨v,w⟩ := a
    rw [List.length_cons] at endAt
    have go : ¬test x (.le 46 12) := by rw [test,endAt,c];omega
    obtain ⟨z,e,f,nextAt,reply⟩ := visitRun sc u lo mask c data.1 data.2.1 (bits _ List.mem_cons_self)
    have pass : (i,j)∈xs ∨ hit M i j z := by
      rcases reply with ⟨h,done⟩|⟨no,t,s⟩
      · have eq : (v,w)=(i,j) := only (v,w) List.mem_cons_self h.1 h.2
        cases eq;exact .inr done
      rcases live with mem|hit
      · exact .inl ((List.mem_cons.mp mem).resolve_left (fun eq=>by cases eq; exact no ⟨l,r⟩))
      exact .inr ⟨t.trans hit.1,s.trans hit.2⟩
    have bm (e : Nat×Nat) (m : e∈xs) : points M p z e.1 e.2 := by
      have a := bits e (List.mem_cons_of_mem _ m)
      exact ⟨(f.same _ (by omega)).trans a.1,(f.same _ (by omega)).trans a.2⟩
    obtain ⟨y,k,rest,last⟩ := ih (b:=b+2) (by omega) nextAt (by rw [f.same _ (by decide),endAt];omega)
      (data.2.2.keep (fun _ _ _=>f.same _ (by omega))) bm
      (fun e m=>only e (List.mem_cons_of_mem _ m)) pass
    exact ⟨y,(Runs.again go e k).mono (by rw [List.length_cons];omega),trans f rest,last⟩

theorem seekRun (sc : Scalars P) (u : Input F P) (lo : 49≤b) (mask : 49≤M)
    (c : x.index 45=b) (endAt : x.index 46=b+2*xs.length)
    (data : arcs x M b xs) (bits : ∀e∈xs,points M p x e.1 e.2) (sel : Selected p i j xs) :
    ∃ y, Runs sc u seek x y (12*xs.length+2) ∧ Untouched x y 12 18 ∧ hit M i j y := by
  let v := setI x 12 (x.index 45)
  have f : Untouched x v 12 18 := ⟨fun _ h=>set_ne _ _ (by omega),rfl,rfl,rfl⟩
  have a (e : Nat×Nat) (m : e∈xs) : points M p v e.1 e.2 :=
    ⟨(f.same _ (by omega)).trans (bits _ m).1,(f.same _ (by omega)).trans (bits _ m).2⟩
  obtain ⟨y,z,q,h⟩ := probeRun sc u lo mask ((set_eq _ _ _).trans c)
    ((f.same _ (by decide)).trans endAt)
    (data.keep (fun _ _ _=>f.same _ (by omega))) a sel.left sel.right sel.only (.inl sel.mem)
  exact ⟨y,((straight sc u x [.mov 12 45]).seq z).mono (by simp;omega),trans f q,h⟩

#print axioms visitRun
#print axioms seekRun
end Seed
end PortTwin

