import WordCPUFork
/-! Price-file frame for unrolled clock code. The proof uses a syntactic
sandbox only as an intermediate theorem; every run obtained below executes
the original, arbitrary enclosing program with exactly the same charge. -/
namespace WordRAM.Native.Scratch
open Lean.Grind Ordinary Probe
variable {F:Type} [Field F] [DecidableEq F] {b f t start : Nat} {H J K:File b}
  {C:Codec F f} {I:InputROM b f} {prog text:List Code} {s s':Machine b f}

def Reserved (a:Bank) (i j k:Ix b) :=
  (a=.label ∨ a=.coeff) ∧ i.val<8 ∧ j.val=0 ∧ k.val=0

structure Clean (H J:File b) : Prop where
  bank:∀ lane a i j k, ¬Reserved a i j k → J.bank lane a i j k=H.bank lane a i j k
  env:∀a,a≠.terms→a≠.blk→a≠.dig→J.env a=H.env a

theorem Clean.same (H:File b) : Clean H H :=
  ⟨fun _ _ _ _ _ _=>rfl,fun _ _ _ _=>rfl⟩

theorem Clean.trans (p:Clean H J) (q:Clean J K) : Clean H K :=
  ⟨fun l a i j k h=>(q.bank l a i j k h).trans (p.bank l a i j k h),
    fun a x y z=>(q.env a x y z).trans (p.env a x y z)⟩

theorem stage_keep (σ:State b f) (h:Mem b) (xs:Args) (size:xs.length≤8)
    (a:Bank) (i j k:Ix b) (far:¬Reserved a i j k) :
    stage σ h xs a i j k=h a i j k:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    have low:xs.length<8:=size
    simp only [stage,place,put]
    split
    next hit=>exact False.elim (far ⟨.inr hit.1,hit.2.1 ▸ low,hit.2.2⟩)
    split
    next hit=>exact False.elim (far ⟨.inl hit.1,hit.2.1 ▸ low,hit.2.2⟩)
    exact ih (Nat.le_of_lt low)

theorem prepared (σ:State b f) (H:File b) (xs:Args) (size:xs.length≤8) :
    Clean H (setup σ H xs):=by
  constructor
  · intro lane a i j k h
    cases lane <;> exact stage_keep _ _ _ size _ _ _ _ h
  intro a x y z; simp [setup,bind,x,y,z]

def mask : Code→Code
  | .ordinary i=>.ordinary i
  | .prepare xs=>if xs.length≤8 then .prepare xs else .ordinary .abort
  | .branch p z n=>.branch p z n
  | _=>.ordinary .abort

def fence (prog:List Code) := prog.map mask

theorem line (prog:List Code) (n:Nat) :
    (fence prog).getD n (.ordinary .abort)=mask (prog.getD n (.ordinary .abort)) := by
  simp only [fence,List.getD,List.getElem?_map]
  cases prog[n]? <;> rfl

theorem within (L:Lines b start text prog) (eq:fence text=text) :
    Lines b start text (fence prog) := by
  refine ⟨L.cap,fun i h=>?_⟩
  rw [line,L.line i h,←line,eq]

theorem aborted {σ:State b f} (h:Do C I σ H (.ordinary .abort) (.step s') t) :
    False:=by
  cases h

theorem exactTick (h:Tick C I (fence prog) s (.step s') t) :
    Tick C I prog s (.step s') t ∧ Clean s.file s'.file:=by
  unfold Tick fetch at h ⊢
  rw [line] at h
  generalize prog.getD s.cpu.pc.val (Code.ordinary ParityCode.Inst.abort)=c at h ⊢
  cases c <;> simp only [mask] at h
  case ordinary op=>
    refine ⟨h,?_⟩
    generalize eq:Out.step s'=o at h
    cases h
    cases a:dispatch C I.data s.cpu op <;> rw [a] at eq <;> cases eq
    exact Clean.same _
  case prepare xs=>
    split at h
    next sz=>
      refine ⟨h,?_⟩
      cases h
      exact prepared _ _ _ sz
    exact False.elim (aborted h)
  case branch=>
    refine ⟨h,?_⟩
    cases h
    exact Clean.same _
  all_goals exact False.elim (aborted h)

theorem replay (h:Run C I (fence prog) s (.step s') t) :
    Run C I prog s (.step s') t ∧ Clean s.file s'.file:=by
  generalize eq:Out.step s'=o at h
  induction h with
  | one step=>
    cases eq
    obtain ⟨real,kept⟩:=exactTick step
    exact ⟨.one real,kept⟩
  | more step tail ih=>
    obtain ⟨rest,kept⟩:=ih eq
    obtain ⟨real,first⟩:=exactTick step
    exact ⟨.more real rest,first.trans kept⟩

#print axioms replay
end WordRAM.Native.Scratch

