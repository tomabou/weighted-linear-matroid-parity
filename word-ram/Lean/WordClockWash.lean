import WordClockStable
namespace WordRAM.Native.Scratch
open Ordinary Probe
variable {F:Type} [Lean.Grind.Field F] [DecidableEq F] {b f t start : Nat} {H J K:File b}
  {C:Codec F f} {I:InputROM b f} {prog text:List Code} {s s':Machine b f}

structure Washed (H J:File b):Prop where
  clean:Clean H {J with env:=H.env}
  env:∀a,a≠.terms→a≠.blk→a≠.dig→a≠.outer→a≠.inner→J.env a=H.env a

theorem Washed.of_clean (h:Clean H J): Washed H J:=
  ⟨⟨h.bank,fun _ _ _ _=>rfl⟩,fun a u v w _ _=>h.env a u v w⟩
theorem Washed.trans (p:Washed H J) (q:Washed J K):Washed H K:=
  ⟨⟨fun l a i j k h=>(q.clean.bank l a i j k h).trans (p.clean.bank l a i j k h),
     fun _ _ _ _=>rfl⟩,
    fun a x y z t n=>(q.env a x y z t n).trans (p.env a x y z t n)⟩

theorem Washed.stateOf {V:Store} {M:Nat→Int} {L R:Nat→Nat} {m r w k n:Nat}
    (c:Washed H J) (h:Virtual.StateOf H V M m r w k L R n) (small:Small b 8):
    Virtual.StateOf J V M m r w k L R n:=by
  have t:=c.clean.stateOf h small
  have br:atReg J.env .blocks r:=by
    unfold atReg;rw [c.env .blocks (by decide) (by decide) (by decide) (by decide) (by decide)];exact h.store.br
  have bw:atReg J.env .width w:=by
    unfold atReg;rw [c.env .width (by decide) (by decide) (by decide) (by decide) (by decide)];exact h.store.bw
  exact ⟨⟨br,bw,t.store.aux,t.store.main,t.store.norm,t.store.size⟩,t.tags,t.aux⟩

def cloak : Code→Code
  | .capture x a => if x=.inner ∨ x=.outer then .capture x a else .ordinary .abort
  | c=>mask c
def curtain (q:List Code):=q.map cloak

theorem curtain_line (prog:List Code) (n:Nat) :
    (curtain prog).getD n (.ordinary .abort)=cloak (prog.getD n (.ordinary .abort)):=by
  simp only [curtain,List.getD,List.getElem?_map]
  cases prog[n]? <;>rfl
theorem cover (L:Lines b start text prog) (eq:curtain text=text) :
    Lines b start text (curtain prog):=by
  refine ⟨L.cap,fun i h=>?_⟩
  rw [curtain_line,L.line i h,←curtain_line,eq]

theorem cleanTick (h:Tick C I (curtain prog) s (.step s') t) :
    Tick C I prog s (.step s') t ∧ Washed s.file s'.file:=by
  unfold Tick fetch at h ⊢
  rw [curtain_line] at h
  generalize prog.getD s.cpu.pc.val (Code.ordinary ParityCode.Inst.abort)=c at h ⊢
  cases c <;>simp only [cloak,mask] at h
  case ordinary op=>
    refine ⟨h,?_⟩
    generalize eq:Out.step s'=o at h
    cases h
    cases a:dispatch C I.data s.cpu op <;>rw [a] at eq <;>cases eq
    exact Washed.of_clean (Clean.same _)
  case prepare xs=>
    split at h
    next sz=>refine ⟨h,?_⟩;cases h;exact Washed.of_clean (prepared _ _ _ sz)
    exact False.elim (aborted h)
  case branch=>
    refine ⟨h,?_⟩;cases h;exact Washed.of_clean (Clean.same _)
  case capture x y=>
    split at h
    next allow=>
      refine ⟨h,?_⟩;cases h
      refine ⟨⟨fun _ _ _ _ _ _=>rfl,fun _ _ _ _=>rfl⟩,?_⟩
      intro r _ _ _ out inn
      rcases allow with rfl|rfl <;>simp [bind,inn,out]
    exact False.elim (aborted h)
  all_goals exact False.elim (aborted h)

theorem expose (h:Run C I (curtain prog) s (.step s') t) :
    Run C I prog s (.step s') t ∧ Washed s.file s'.file:=by
  generalize eq:Out.step s'=o at h
  induction h with
  | one step=>
    cases eq
    obtain ⟨real,kept⟩:=cleanTick step
    exact ⟨.one real,kept⟩
  | more step tail ih=>
    obtain ⟨rest,kept⟩:=ih eq
    obtain ⟨real,first⟩:=cleanTick step
    exact ⟨.more real rest,first.trans kept⟩

#print axioms Washed.stateOf
#print axioms expose
end WordRAM.Native.Scratch
