import WordClockPrimerSize
namespace WordAudit.Clock.Agenda.Primer
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
set_option maxHeartbeats 130000
set_option maxRecDepth 4400
variable {b f pc n D N i j k:Nat} {s t:Slots}
    {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {prog:List Code} {σ τ υ:State b f} {H:File b}
    {up lane:Bool} {a d:Nat}



open Shelf (height span lbuf rbuf mark links cells)
open WordAudit.Foreign.Agenda (seed)
open WordAudit.Clock.Template (plusBy addBy)
variable {g h z m p q:Nat}
set_option linter.unusedSectionVars false

theorem moved (s:Slots) (i j:Nat):
    ∃t,Paint (copy i j) s t 1 ∧ t i=s j ∧ ∀a,a≠i→t a=s a:=by
  exact ⟨write s i (s j),Paint.act s (.mov (.reg i) (.reg j)),by simp [write],fun a h=>by simp [write,h]⟩

theorem tick (s:Slots) (i:Nat):
    ∃t,Paint (inc i) s t 1 ∧ t i=s i+1 ∧ ∀a,a≠i→t a=s a:=by
  exact ⟨write s i (s i+1),Paint.act s (.inc i),by simp [write],fun a h=>by simp [write,h]⟩

theorem zeroed (s:Slots) (i:Nat):
    ∃t,Paint (clear i) s t 1 ∧ t i=0 ∧ ∀a,a≠i→t a=s a:=by
  exact ⟨write s i 0,Paint.act s (.zero i),by simp [write],fun a h=>by simp [write,h]⟩

def dropN (i j k:Nat):=copy 9 k ⋈ₛ clear i ⋈ₛ count i j

theorem diff (s:Slots) (i j k:Nat) (a:i≠9) (b:j≠9) (c:i≠j)
    (q:Nat) (eq:s k+q=s j):
    ∃t,Paint (dropN i j k) s t (4*q+3) ∧ t i=q ∧ ∀v,v≠i→v≠9→t v=s v:=by
  obtain ⟨u,p,e,f⟩:=moved s 9 k
  obtain ⟨v,o,h,r⟩:=zeroed u i
  obtain ⟨t,l,y,_,m⟩:=unary (s:=v) (k:=q) a b c (by
    rw [r _ (Ne.symm a),r _ (Ne.symm c),f _ b,e,eq])
  exact ⟨t,(p.join (o.join l)).le (by omega),by omega,
    fun w d g=>(m _ d g).trans ((r _ d).trans (f _ g))⟩

def decrement (i j:Nat):=clear 9 ⋈ₛ inc 9 ⋈ₛ clear i ⋈ₛ count i j
theorem lesser (s:Slots) (i j:Nat) (a:i≠9) (b:j≠9) (c:i≠j)
    (pos:0<s j):
    ∃t,Paint (decrement i j) s t (4*s j+4) ∧ t i=s j-1 ∧ ∀v,v≠i→v≠9→t v=s v:=by
  obtain ⟨u,p,e,f⟩:=zeroed s 9
  obtain ⟨z,step,d,x⟩:=tick u 9
  obtain ⟨v,o,h,r⟩:=zeroed z i
  obtain ⟨t,l,y,_,m⟩:=unary (s:=v) (k:=s j-1) a b c (by
    rw [r _ (Ne.symm a),r _ (Ne.symm c),x _ b,f _ b,d,e];omega)
  exact ⟨t,(p.join (step.join (o.join l))).le (by omega),by omega,
    fun w d g=>(m _ d g).trans ((r _ d).trans ((x _ g).trans (f _ g)))⟩
#print axioms lesser
end WordAudit.Clock.Agenda.Primer
