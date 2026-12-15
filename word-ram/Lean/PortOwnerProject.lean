import PortOwnership
import StencilShearLoop
import StencilEdit
/-! Physical runtime forms of the disjoint-owner laws. A full projection
uses no rank at all, even for repeated targets. An owner can be unlinked
from one side at one rank-unit or from both at two rank-units. Reset
cases are handled by the actual periodic rotation. -/
namespace PortOwnership
open Lean.Grind FiveStore
open FiveStoreBudget (rotate tick tick_spec)
open StencilGraft (op)
open StencilRelink (Buffer Frame)
open StencilShearLoop (Args)
open StencilCode (Runs)
open RollCode (Tape)
open TensorBlocks (Table)
open RollKernel (Recipe)

variable {a b : Rules} {live : Nat → Prop} {name : Nat → Nat}
  {F : Type} [Field F] [DecidableEq F]
  {s z : Store F} {d r w j N D : Nat} {H : List Nat} {col : Bool}
  {x : Tape F} {t : Table} {sh : TensorAVZ.Shape} {q E : Nat}

theorem project (owned : Owned s a) (single : Single a) (free : Free a d)
    (claim : Claims a d H)
    (nz : (if col then eval s r d else eval s d r) ≠ 0)
    (buf : Buffer t s N w D x) (room : N≤64*w*w) (args : Args x N D d r H) :
    ∃ y z, tick w s (op F col d r H)=some (z,0) ∧ Owned z a ∧
      width z=width s ∧ eval z=dense (eval s) (op F col d r H) ∧
      Runs (StencilShearLoop.cmd t col) x y (StencilShearLoop.fee t w H.length) ∧
      Buffer t z N w D y ∧ Frame t N D x y := by
  obtain ⟨z,ok,own,len⟩ := owned.graft single free claim nz
  obtain ⟨y,tk,run,buf',fr⟩ := StencilShearLoop.run buf room args ok
  exact ⟨y,z,tk,own,len,step_exact ok,run,buf',fr⟩

theorem projectNamed (owned : Owned s (Lift live name a)) (single : Single a)
    (free : Free a d) (claim : Claims a d H) (hd : live d) (inH : ∀ i ∈ H, live i)
    (inj : ∀ i k, live i → live k → name i=name k → i=k)
    (nz : (if col then eval s (name r) (name d) else eval s (name d) (name r)) ≠ 0)
    (buf : Buffer t s N w D x) (room : N≤64*w*w)
    (args : Args x N D (name d) (name r) (H.map name)) :
    ∃ y z, tick w s (op F col (name d) (name r) (H.map name))=some (z,0) ∧
      Owned z (Lift live name a) ∧ width z=width s ∧
      eval z=dense (eval s) (op F col (name d) (name r) (H.map name)) ∧
      Runs (StencilShearLoop.cmd t col) x y (StencilShearLoop.fee t w H.length) ∧
      Buffer t z N w D y ∧ Frame t N D x y := by
  simpa only [List.length_map] using project owned (single.lift inj)
    (free.lift hd inj) (claim.lift hd inH) nz buf room args

theorem Owned.rank {u v : Vec F} (h : Owned s a)
    (out : tick w s (.rank u v)=some (z,j)) : Owned z a := by
  rw [tick,step,Option.map_some] at out
  cases out
  exact (show Owned (augment s u v) a from ⟨h.left,h.right⟩).rotate w

theorem Owned.flushed (a : Rules) (out : tick w s .reset=some (z,j)) : Owned z a := by
  rw [tick,step,Option.map_some] at out
  cases out
  exact (show Owned (reset s) a from .initial _).rotate w

def Opposite (s : Store F) (col : Bool) (b : Rules) :=
  if col then Slots s.left b else Slots s.right b

theorem Owned.retired (h : Owned s a) (sub : ∀ i e, a i e → e≠d → b i e)
    (other : Opposite s col b)
    (ok : tick w s (StencilDetach.op F d col)=some (z,j)) : Owned z b := by
  cases col
  · change tick w s (.retireRow d)=_ at ok
    rw [tick,step,Option.map_some] at ok
    cases ok
    exact (h.retireRow sub other).rotate w
  · change tick w s (.retireCol d)=_ at ok
    rw [tick,step,Option.map_some] at ok
    cases ok
    exact (h.retireCol sub other).rotate w

/-- This concrete, computed predicate is enough when shrinking the owner
relation. No promise that a future cleanup will eventually be called. -/
theorem Owned.twice {mid : Store F} {j₁ j₂ : Nat} (h : Owned s a)
    (sub : ∀ i e, a i e → e≠d → b i e)
    (first : tick w s (.retireRow d)=some (mid,j₁))
    (last : tick w mid (.retireCol d)=some (z,j₂)) :
    Owned z b ∧ eval z=eval s ∧ (j₁+j₂)*w+width z≤width s+2 := by
  have l : Owned mid a := h.retired (col:=false) (d:=d) (fun _ _ x _=>x) h.right first
  have small : Slots mid.left b := by
    rw [tick,step,Option.map_some] at first
    have e := congrArg Prod.fst (Option.some.inj first)
    change (FiveStoreBudget.rotate w (FiveStore.retireRow s d)).1 = mid at e
    rw [←e]
    unfold FiveStoreBudget.rotate
    split
    · exact (Owned.initial (a:=b) (eval (FiveStore.retireRow s d))).left
    exact h.left.remove sub
  refine ⟨l.retired (col:=true) (d:=d) sub small last,?_,?_⟩
  · exact (tick_spec last).1.trans (tick_spec first).1
  have p : j₁*w+width mid≤width s+1+0*w := (tick_spec first).2.1
  have q : j₂*w+width z≤width mid+1+0*w := (tick_spec last).2.1
  rw [Nat.add_mul]
  omega

theorem retire (recp : Recipe sh q E) (hu : w≤TensorAVZ.middle sh N)
    (room : N≤64*w*w) (buf : Buffer recp.tab s N w D x)
    (key : x.ix 20=d) (hd : d<N) (h : Owned s a)
    (sub : ∀ i e, a i e → e≠d → b i e) (other : Opposite s col b) :
    ∃ y z j, tick w s (StencilDetach.op F d col)=some (z,j) ∧ Owned z b ∧
      eval z=eval s ∧ j*w+width z≤width s+1 ∧
      Runs (StencilEdit.cmd recp (.retire col)) x y (StencilEdit.fee recp N w j) ∧
      Buffer recp.tab z N w D y ∧ Frame recp.tab N D x y := by
  obtain ⟨y,z,j,tk,run,buf',fr⟩ := StencilEdit.run recp hu room buf (.retire col key hd)
  refine ⟨y,z,j,tk,h.retired sub other tk,?_,?_,run,buf',fr⟩
  · cases col <;> exact (tick_spec tk).1
  have le := (tick_spec tk).2.1
  cases col <;> simpa only [StencilDetach.op,Bool.false_eq_true,↓reduceIte,
    FiveStoreBudget.credit,FiveStoreBudget.force,Nat.zero_mul,Nat.add_zero] using le

#print axioms project
#print axioms projectNamed
#print axioms Owned.twice
#print axioms retire
end PortOwnership

