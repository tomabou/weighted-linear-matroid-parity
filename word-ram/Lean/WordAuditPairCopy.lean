import WordAuditFacade
namespace WordAudit.Pairs.Build
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open PortEpoch.Physical.Sparse (bitReal doorBits)
open WordAudit.Foreign.Weave (response)
open WordAudit.Foreign.Notify (entry)
open WordOrbit.Address (axes)
open WordRAM WordRAM.Native WordRAM.Native.Low32
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {bill : Bill} {D E : Record}
  {b k d i j l N:Nat} {name:Nat→Nat} {M h:Mem b} {t:WordAudit.Tick F P} {δ:ParityPrice.Lex P}
local notation "Q" => (qtile u x k)

open WordWide (lit)
open WordRAM.Native.Low32.Ingest (bit)
open WordAudit.Nest (Tabs Axis Output shield)
variable {ρ:Env b} {a' y' z':Mem b} {xs:List Nat} {g top p l₀ n q:Nat} {e e₁:Expr} {v:Int}

def copy := Cmd.loop .ti (.reg .width) (.both
  (.store .gram (lit 8) (lit 25) (.reg .ti) (.load .gram (lit 8) (lit 22) (.reg .ti)))
  (.store .gram (lit 8) (lit 26) (.reg .ti) .zero))

structure Same (h a:Mem b):Prop where
  other:∀r,r≠.gram→a r=h r
  block:∀x,Small b x→∀y,Small b y→x≠8 ∨ y<25 ∨ 26<y→∀i,get a .gram x y i=get h .gram x y i

structure Copied (h a:Mem b) (n:Nat):Prop extends Same h a where
  stored:∀i<n,get a .gram 8 25 i=get h .gram 8 22 i
  empty:∀i<n,get a .gram 8 26 i=0

def mirror (h a:Mem b) (n:Nat):=
  put (put a .gram 8 25 n (get h .gram 8 22 n)) .gram 8 26 n 0

theorem Copied.next (r:Copied h a' n) (sn:Small b n) (sm:Small b 66):Copied h (mirror h a' n) (n+1):=by
  have fit:Fits b (get h .gram 8 22 n):=Subtype.property _
  have eq: Fits b 0:=by exact (small_zero (b:=b))
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro l ne
    funext x y z
    simp [mirror,put,ne,show a' l=h l from r.other l ne]
  · intro x sx y sy allow i
    unfold mirror
    rw [Nest.outside _ _ _ x sx y sy (by omega),Nest.outside _ _ _ x sx y sy (by omega)]
    exact r.block _ sx _ sy allow _
  · intro i lt
    unfold mirror
    rw [Nest.outside _ _ _ 8 (sm.down (by decide)) 25 (sm.down (by decide)) (by decide)]
    by_cases e:i=n
    · subst i;exact written (sm.down (by decide)) (sm.down (by decide)) sn fit
    rw [read_put _ _ _ (sm.down (by decide)) (sm.down (by decide))
      (sn.down (by omega)) _ _ _ fit,ite_eq_right (by omega)]
    exact r.stored _ (by omega)
  intro i lt
  unfold mirror
  by_cases e:i=n
  · subst i;exact written (sm.down (by decide)) (sm.down (by decide)) sn eq
  rw [read_put _ _ _ (sm.down (by decide)) (sm.down (by decide))
    (sn.down (by omega)) _ _ _ eq,ite_eq_right (by omega)]
  rw [Nest.outside _ _ _ 8 (sm.down (by decide)) 26 (sm.down (by decide)) (by decide)]
  exact r.empty _ (by omega)

theorem copied (h:Mem b) (c:Const ρ) (width:atReg ρ .width N):
    ∃a q,Exec h ρ copy a q ∧ Copied h a N ∧ q≤4+N*214:=by
  let cmd:=Cmd.both
    (.store .gram (lit 8) (lit 25) (.reg .ti) (.load .gram (lit 8) (lit 22) (.reg .ti)))
    (.store .gram (lit 8) (lit 26) (.reg .ti) .zero)
  have path (n:Nat)(le:n≤N):∃a q,Steps h ρ .ti cmd n a q ∧ Copied h a n ∧ q≤1+n*214:=by
    induction n with
    | zero =>exact ⟨_,_,.start,⟨⟨fun _ _=>rfl,fun _ _ _ _ _ _=>rfl⟩,by simp,by simp⟩,by simp⟩
    | succ i ih =>
      obtain ⟨a,q,run,frame,fee⟩:=ih (by omega)
      have sm:=width.small.down (show i≤N by omega)
      have c':Const (bind ρ .ti i):=⟨c.one,c.neg,c.space⟩
      have slot:atReg (bind ρ .ti i) .ti i:=one_bound sm
      have read:Eval a (bind ρ .ti i) (.load .gram (lit 8) (lit 22) (.reg .ti)) (get h .gram 8 22 i) 64:=by
        rw [←frame.block 8 (c.space.down (by decide)) 22 (c.space.down (by decide)) (by decide) i]
        exact .load (c'.literal _ (by decide)) (c'.literal _ (by decide)) (var_read slot)
      have write:Exec a (bind ρ .ti i) cmd (mirror h a i) (134+73):=
        .both (.store (c'.literal _ (by decide)) (c'.literal _ (by decide)) (var_read slot) read)
          (.store (c'.literal _ (by decide)) (c'.literal _ (by decide)) (var_read slot) zero_read)
      exact ⟨_,_,.step run sm write,frame.next sm c.space,by omega⟩
  obtain ⟨a,q,run,data,price⟩:=path N (Nat.le_refl _)
  exact ⟨_,_,.loop (var_read width) run,data,by omega⟩

#print axioms copied
end WordAudit.Pairs.Build
