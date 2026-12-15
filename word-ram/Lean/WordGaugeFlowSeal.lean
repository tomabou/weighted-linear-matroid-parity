import WordGaugeOutput
namespace WordRAM.Native.Flow
open Ordinary ParityCode Lean.Grind
set_option maxHeartbeats 1700000
set_option maxRecDepth 7600
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] [DecidableEq F] {b f q n t p : Nat}
  {C:Codec F f} {I:InputROM b f} {H:File b} {pr:List Code}
  {x y z:Machine b f} {σ:State b f} {l:Code} {r:Inst}
  {S U:Nat→Prop}


def Masked (p n i:Nat):Prop:=p≤i ∧ i<p+n
structure Piece (b p:Nat) (xs:List Code) (S:Nat→Prop):Prop where
  domain:∀i,S i→Masked p xs.length i
  good:Good b S p xs

def Dry (xs:List Code):Prop:=∀l∈xs,prints l=false

theorem Dry.piece {xs:List Code} (h:Dry xs) (b p:Nat):Piece b p xs (fun _=>False):=by
  refine ⟨fun _ f=>f.elim,?_⟩
  intro i hi m
  rw [List.getD,List.getElem?_eq_getElem hi] at m
  have z:=h _ (List.getElem_mem hi)
  exact False.elim (m.elim id (fun t=>Bool.false_ne_true (z.symm.trans t)))

theorem lands_mono (sub:∀i,S i→U i) (a:lands b S p l):lands b U p l:=by
  cases l with
  | ordinary op=>
    cases op <;> first | exact True.intro | exact sub _ a | exact ⟨sub _ a.1,sub _ a.2⟩
  | branch=>exact ⟨sub _ a.1,sub _ a.2⟩
  | _ => exact sub _ a

variable {xs ys : List Code}
theorem Piece.cat (A:Piece b p xs S) (B:Piece b (p+xs.length) ys U) :
    Piece b p (xs++ys) (fun i=>S i∨U i):=by
  constructor
  · rintro i (s|s)
    · have h:=A.domain i s;unfold Masked at *;rw [List.length_append];omega
    have h:=B.domain i s;unfold Masked at *;rw [List.length_append];omega
  intro i h
  rw [List.length_append] at h
  by_cases e:i<xs.length
  · rw [List.getD,List.getElem?_append_left e]
    intro m
    refine lands_mono (S:=S) (fun _ t=>.inl t) (A.good _ e ?_)
    rcases m with (m|m)|m
    · exact .inl m
    · have z:=B.domain _ m;unfold Masked at z;omega
    exact .inr m
  have he:xs.length≤i:=by omega
  have hi:i-xs.length<ys.length:=by omega
  rw [List.getD,List.getElem?_append_right he,
    show p+i=p+xs.length+(i-xs.length) from by omega]
  intro m
  refine lands_mono (S:=U) (fun _ t=>.inr t) (B.good _ hi ?_)
  rcases m with (m|m)|m
  · have z:=A.domain _ m;unfold Masked at z;omega
  · exact .inl m
  exact .inr m

open WordRAM.FieldCPU.Terminal (emit)
theorem closing (sp:Small b (p+24)):Piece b p (emit p) (Masked p 24):=by
  refine ⟨fun _ m=>m,?_⟩
  intro i hi _
  change i<24 at hi
  have goTo (j:Nat) (hj:j<24):Masked p 24 (idx b (p+j)).val:=by
    rw [idx_eq (sp.down (by omega))]
    unfold Masked;omega
  have cases₀ : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 ∨ i=23:=by omega
  rcases cases₀ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨goTo 1 (by decide), goTo 22 (by decide)⟩
  · exact goTo 2 (by decide)
  · exact goTo 3 (by decide)
  · exact goTo 4 (by decide)
  · exact goTo 5 (by decide)
  · exact goTo 6 (by decide)
  · exact goTo 7 (by decide)
  · exact goTo 8 (by decide)
  · exact goTo 9 (by decide)
  · exact ⟨goTo 10 (by decide), goTo 17 (by decide)⟩
  · exact ⟨goTo 11 (by decide), goTo 13 (by decide)⟩
  · exact goTo 12 (by decide)
  · exact goTo 9 (by decide)
  · exact ⟨goTo 14 (by decide), goTo 15 (by decide)⟩
  · exact goTo 11 (by decide)
  · exact ⟨goTo 16 (by decide), goTo 0 (by decide)⟩
  · exact goTo 19 (by decide)
  · exact ⟨goTo 18 (by decide), goTo 19 (by decide)⟩
  · exact goTo 0 (by decide)
  · exact ⟨goTo 20 (by decide), goTo 23 (by decide)⟩
  · exact goTo 21 (by decide)
  · exact goTo 0 (by decide)
  · exact True.intro
  · exact True.intro

theorem last {a:Adr} (sp:Small b (p+1)):
    Piece b p [.ordinary (.emit a),.ordinary .yes] (fun i=>i=p+1):=by
  constructor
  · rintro i rfl
    exact ⟨Nat.le_add_right ..,Nat.lt_succ_self _⟩
  intro i hi _
  change i<2 at hi
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · exact idx_eq sp
  exact True.intro

theorem bridge (A:Piece b 0 xs S) (B:Piece b (xs.length+1) ys U) (x₀:prints l=false)
    (v:Run C I (xs++[l]++ys) x (.step y) n) (finish:y.cpu.pc.val=xs.length):
    y.cpu.out=x.cpu.out:=by
  have mid:Dry [l]:=by intro a m;rw [List.mem_singleton.mp m];exact x₀
  have a:=A.cat (mid.piece _ _)
  have g:=a.cat (show Piece b (0+(xs++[l]).length) ys U by simpa using B)
  apply output g.good v
  rw [finish]
  rintro ((s|s)|s)
  · exact Nat.lt_irrefl xs.length (by simpa [Masked] using (A.domain _ s).2)
  · contradiction
  have h:=B.domain _ s;unfold Masked at h;omega

#print axioms closing
#print axioms bridge
end WordRAM.Native.Flow
