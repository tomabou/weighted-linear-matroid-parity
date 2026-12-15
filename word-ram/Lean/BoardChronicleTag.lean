import BoardChronicleBirth
namespace PortChart.Exit.Chronicle
open Lean.Grind ParityCode ParityPrice ParityBud ParityConnectGate ParityPeelPass
  ForestLine.Executable
open Reopen Reopen.Gauge Reopen.Gauge.Heritage
open PortController (grand)
open FiveRoundsLedger (Family Fork below nodes kids)
open PortLedger (Forest Valid Record cuts FamilyDrop)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
variable {F P : Type} [IntModule P] [LE P] {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w v : Books P}
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {h : Harvest F P}
  {k l i j x y a b g : Nat} {L : List Nat} {f : Family} {d : Record} {label : Nat→Nat}
variable [Field F] [DecidableEq F] [DecidableLE P] [DecidableEq P]
  [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {D r t : Nat} {c : Cutout}
open PortPivot ParityLayout
open ForestLine.Executable (Cutout)
local notation "At" => s.desk.s.g.block
local notation "Gate" => s.desk.s.gate
local notation "Span" => c.keys s.desk.s.g.block
local notation "New" => w.folder s.desk c t b
local notation "K" => Desk.spare w.cs

namespace Birth
variable (h₀:Birth sc u s w c t b r)
include h₀
theorem resolved (_p:Placement u w f label) (D:Nat) (m:D∈(Span)) :
    let a:=token s w label D
    (a<grand u ∧ (At) (2*a)=D ∧ s.mark D=none) ∨
    (∃j∈w.cs,label j=a ∧ (At) (bud w j)=D ∧ s.mark D=some (bud w j)) := by
  unfold token
  cases e:s.mark D with
  | none =>
    obtain ⟨n,e'⟩:=h₀.naked m e
    exact .inl ⟨small h₀.even n,e',rfl⟩
  | some d =>
    obtain ⟨j,mj,rfl⟩:=h₀.named _ _ e
    exact .inr ⟨j,mj,congrArg label (h₀.finder _ mj).symm,(h₀.frame.net.marks _ _ e).2.1,rfl⟩

theorem separate (p:Placement u w f label) (D:Nat) (m:D∈(Span)) (E:Nat) (n:E∈(Span))
    (eq:token s w label D=token s w label E) : D=E := by
  have left:=h₀.resolved p D m
  have right:=h₀.resolved p E n
  dsimp only at left right
  rw [eq] at left
  rcases left with ⟨sm,d,_⟩|⟨i,mi,e,d,_⟩ <;> rcases right with ⟨sm',d',_⟩|⟨j,mj,e',d',_⟩
  · exact d.symm.trans d'
  · exact False.elim (Nat.not_lt_of_ge (p.high _ mj) (e'.symm ▸ sm))
  · exact False.elim (Nat.not_lt_of_ge (p.high _ mi) (e.symm ▸ sm'))
  have ij:=p.inj _ mi _ mj (e.trans e'.symm)
  subst i
  exact d.symm.trans d'

theorem noArc (p:Placement u w f label) (m:i∈(Span).map (token s w label))
    (mj:j∈w.cs) : ¬Names u w label j i := by
  obtain ⟨D,d,rfl⟩:=List.mem_map.mp m
  have q:=h₀.resolved p D d
  dsimp only at q
  have net:=h₀.frame.net
  rcases q with ⟨sm,d₀,off⟩|⟨l,ml,e,_,m⟩
  · rintro (plain|⟨a,c,eq⟩)
    · have u:=h₀.frame.ports.unmarked net (d₀.symm ▸ off) mj
      exact Bool.false_ne_true (u.symm.trans plain.1.2)
    exact Nat.not_lt_of_ge (p.high _ c.key) (eq.symm ▸ sm)
  rw [←e]
  rintro (plain|⟨a,c,eq⟩)
  · exact Nat.not_lt_of_ge (p.high _ ml) (small h₀.even plain)
  have al:=p.inj _ c.key _ ml eq
  subst a
  have outside : w.sets j (bud w l)=false := (net.marks _ _ m).2.2 _ mj
  have inside := c.below _ (net.tipData ml).2
  have touch:=net.own j mj l ml
  have ne:=c.ne.symm
  change w.sets j (tip w l)=true at inside
  unfold tip at inside
  unfold bud at outside
  split at inside <;> split at outside <;> grind

theorem onTop : Top (New) (K) := by
  obtain ⟨cs,mask,_⟩:=w.pushNew h₀.stem h₀.fresh
  refine ⟨cs.symm ▸ List.mem_cons_self,?_⟩
  intro j mj below
  rw [cs] at mj
  rcases List.mem_cons.mp mj with hit|m
  · exact hit
  have inn:(New).sets (K) t=true:=by rw [mask];exact decide_eq_true (.inl rfl)
  have old:=below _ inn
  rw [(w.pushOld h₀.stem t b m).2.1] at old
  exact False.elim (h₀.fresh.1 (h₀.frame.net.loc.scope _ m _ old))

theorem enter (p:Placement u w f label) (legal:∀D,(Span)=[D]→s.mark D=none) :
    Insert u w (New) label (K) ((Span).map (token s w label)) := by
  refine ⟨h₀.even,fun m=>Nat.lt_irrefl _ (Desk.spareGt m),
    (w.pushNew h₀.stem h₀.fresh).1,fun _ m=>(w.pushOld h₀.stem t b m).2.1,h₀.onTop,
    fun _=>h₀.exactSlots,fun _ m _ n=>h₀.noArc p m n,fun e=>h₀.live (List.map_eq_nil_iff.mp e),
    nd_map h₀.unique (h₀.separate p),?_⟩
  intro i eq
  obtain ⟨D,keys,rfl⟩:=List.map_eq_singleton_iff.mp eq
  have off:=legal _ keys
  rw [token,off]
  exact small h₀.even (h₀.naked (keys.symm ▸ List.mem_cons_self) off).1
end Birth

#print axioms Birth.enter
end PortChart.Exit.Chronicle
