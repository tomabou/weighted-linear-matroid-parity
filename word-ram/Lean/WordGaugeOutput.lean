import WordFieldPublish
namespace WordRAM.Native.Flow
open Ordinary ParityCode Lean.Grind
set_option maxHeartbeats 1700000
set_option maxRecDepth 7600
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] [DecidableEq F] {b f q n t p : Nat}
  {C:Codec F f} {I:InputROM b f} {H:File b} {pr:List Code}
  {x y z:Machine b f} {σ:State b f} {l:Code} {r:Inst}
  {S U:Nat→Prop}

/-- The only operation that can extend the ordinary output stream. -/
def prints : Code→Bool
  | .ordinary (.emit _) => true
  | _ => false

def lands (b:Nat) (S:Nat→Prop) (pc:Nat) : Code→Prop
  | .ordinary .yes | .ordinary .no | .ordinary .abort => True
  | .ordinary (.jump t) => S (idx b t).val
  | .ordinary (.le _ _ t) | .ordinary (.iszero _ t) | .branch _ _ t =>
      S (idx b (pc+1)).val ∧ S (idx b t).val
  | _ => S (idx b (pc+1)).val

def rule (b:Nat) (S:Nat→Prop) (pc:Nat) (l:Code):Prop:=
  S pc ∨ prints l=true → lands b S pc l

def Frame (S:Nat→Prop) (σ:State b f) (y:Machine b f):Prop:=
  ¬S y.cpu.pc.val → ¬S σ.pc.val ∧ y.cpu.out=σ.out

theorem core (h:rule b S σ.pc.val (.ordinary r))
    (a:lift H (dispatch C I.data σ r)=.step y): Frame S σ y:=by
  cases r <;> simp only [dispatch] at a
  all_goals try split at a
  all_goals first | contradiction | cases a
  all_goals unfold Frame
  all_goals try split
  all_goals
    intro no
    first
    | exact ⟨fun yes=>no (h (.inl yes)),rfl⟩
    | exact ⟨fun yes=>no (h (.inl yes)).1,rfl⟩
    | exact ⟨fun yes=>no (h (.inl yes)).2,rfl⟩
    | exact False.elim (no (h (.inr rfl)))

theorem fired {o:Out b f} (do₀:Do C I σ H l o q)
    (h:rule b S σ.pc.val l) (a:o=.step y) : Frame S σ y:=by
  cases do₀ with
  | core op=>exact core (I:=I) (C:=C) h a
  | branch _ _=>
    simp only [chosen] at a
    cases a;unfold Frame;split
    · exact fun no=>⟨fun yes=>no (h (.inl yes)).2,rfl⟩
    · exact fun no=>⟨fun yes=>no (h (.inl yes)).1,rfl⟩
  | _=> cases a;exact fun no=>⟨fun yes=>no (h (.inl yes)),rfl⟩

def Good (b:Nat) (S:Nat→Prop) (p:Nat) (pr:List Code):Prop:=
  ∀i<pr.length,rule b S (p+i) (pr.getD i (.ordinary .abort))

theorem single (g:Good b S 0 pr) (tick:Tick C I pr x (.step y) n):Frame S x.cpu y:=by
  refine fired tick ?_ rfl
  unfold fetch
  by_cases a:x.cpu.pc.val<pr.length
  · simpa only [Nat.zero_add] using g _ a
  rw [List.getD,List.getElem?_eq_none (Nat.le_of_not_lt a)]
  exact fun _=>True.intro

theorem frameOf (g:Good b S 0 pr) {o:Out b f} (v:Run C I pr x o n) :
    ∀y,o=.step y→Frame S x.cpu y:=by
  induction v with
  | one tick => rintro _ rfl;exact single g tick
  | more op _ ih=>
    intro y eq late
    obtain ⟨mid,ey⟩:=ih y eq late
    obtain ⟨first,ei⟩:=single g op mid
    exact ⟨first,ey.trans ei⟩

theorem output (g:Good b S 0 pr) (v:Run C I pr x (.step y) n)
    (endAt:¬S y.cpu.pc.val) : y.cpu.out=x.cpu.out:=
  (frameOf g v y rfl endAt).2

#print axioms output
end WordRAM.Native.Flow
