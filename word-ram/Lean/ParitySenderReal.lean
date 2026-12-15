import ParitySenderPair
import ParityDefect

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Only the source piece of each tree splits a real line. A nonsource
unit contributes a union of whole real lines, including along reversed
pieces. Determine the actual filter in input order from the local facts.
-/
namespace ParitySenderReal
open ParityUnits ParityGuard ParityBR ParityLayout ParityDefect
  ParitySenderTrack ParitySenderPair
variable {V K L P : Type} {g : Frame V K P} {u : Units g L} {G : Graph V}
  {v w x y : V} {as T B : List V} {ls : Pairs V} {e f : V × V}
  {A : Atlas u G}

theorem one {α : Type} {a : α} {l : List α} (n : l.Nodup)
    (m : ∀ i, i ∈ l ↔ i = a) : l = [a] := by
  cases l with
  | nil => exact False.elim (by simpa using (m a).mpr rfl)
  | cons i rest =>
    have h := (m i).mp List.mem_cons_self
    subst i
    cases rest with
    | nil => rfl
    | cons j js =>
      have eq := (m j).mp (List.mem_cons_of_mem _ List.mem_cons_self)
      subst j
      exact False.elim ((List.nodup_cons.mp n).1 List.mem_cons_self)

theorem two {α : Type} {a b : α} {l : List α} (n : l.Nodup) (ne : a ≠ b)
    (m : ∀ i, i ∈ l ↔ i = a ∨ i = b) : l = [a,b] ∨ l = [b,a] := by
  cases l with
  | nil => exact False.elim (by simpa using (m a).mpr (.inl rfl))
  | cons i rest =>
    obtain ⟨ni,nr⟩ := List.nodup_cons.mp n
    simp only [List.mem_cons] at m
    rcases (m i).mp (.inl rfl) with rfl|rfl
    · exact .inl (by rw [one nr (a:=b) (by intro j; have := m j; grind)])
    · exact .inr (by rw [one nr (a:=a) (by intro j; have := m j; grind)])

theorem nd_lines (n : (ParityBud.ends ls).Nodup) : ls.Nodup := by
  induction ls with
  | nil => exact .nil
  | cons e es ih =>
    rcases e with ⟨a,b⟩
    rw [ParityBud.ends] at n
    exact List.nodup_cons.mpr ⟨fun h => (List.nodup_cons.mp n).1 (List.mem_cons_of_mem _
      (ParityTight.ends_iff.mpr ⟨(a,b),h,.inl rfl⟩)),
      ih (List.nodup_cons.mp (List.nodup_cons.mp n).2).2⟩

variable [DecidableEq V]

structure Real (A : Atlas u G) (B : List V) (ls : Pairs V) : Prop where
  nd : ls.Nodup
  owner : ∀ e ∈ ls, g.block e.1 = g.block e.2
  rootLine : ∀ v, g.role v = .plus → u.prev (g.block v) = none →
    ∃ e ∈ ls, single B e = true ∧
      ∀ f ∈ ls, single (A.J v) f = true ↔ f = e
  full : ∀ w v, g.role w = .plus → u.prev (g.block w) = some v →
    ∀ e ∈ ls, e.1 ∈ A.I w ++ A.J w ↔ e.2 ∈ A.I w ++ A.J w

theorem tailFull (h : Way u v as x) (d : Real A B ls) (he : e ∈ ls) :
    e.1 ∈ tail A as ↔ e.2 ∈ tail A as := by
  induction h with
  | last => simp [tail]
  | @next v w ws x sw pr _ ih =>
    rw [tail_step,arm,←List.append_assoc]
    simp only [List.mem_append (s:=A.I w ++ A.J w),d.full _ _ sw pr _ he,ih]

theorem occurs {X : List V} (h : single X e = true) : e.1 ∈ X ∨ e.2 ∈ X := by
  by_cases a : e.1 ∈ X
  · exact .inl a
  · exact .inr (by simpa [ParityDefect.single,a] using h)

theorem place (h : Way u v as x) (d : Real A B ls) (he : e ∈ ls)
    (s : single (A.J v) e = true) : g.block e.1 = g.block v := by
  rcases occurs s with a|a
  · exact ((A.output _ (start h)).2 _ a).1
  · exact (d.owner _ he).trans ((A.output _ (start h)).2 _ a).1

theorem stays (h : Way u v as x) (d : Real A B ls) (he : e ∈ ls) :
    single (arm A v as) e = single (A.J v) e := by
  have both := tailFull h d he
  by_cases ht : e.1 ∈ tail A as
  · have zero : single (A.J v) e = false := by
      cases z : single (A.J v) e with
      | false => rfl
      | true =>
        have lt := deeper A h ht
        rw [place h d he z] at lt; omega
    rw [zero]
    simp [ParityDefect.single,arm,ht,both.mp ht]
  · have no : e.2 ∉ tail A as := fun t => ht (both.mpr t)
    simp [ParityDefect.single,arm,ht,no]

theorem fromOne (sx : g.role x = .plus) (d : Real A B ls) :
    ∃ e ∈ ls, single B e = true ∧ g.block e.1 = root u x ∧
      ∀ f ∈ ls, single (run A x) f = true ↔ f = e := by
  obtain ⟨ol,l⟩ := generated u sx
  obtain ⟨a,ha,used,eq⟩ := d.rootLine _ (start l) ol
  refine ⟨a,ha,used,place l d ha ((eq a ha).mpr rfl),?_⟩
  intro f hf
  rw [run,stays l d hf]
  exact eq f hf

theorem sings (sx : g.role x = .plus) (sy : g.role y = .plus)
    (diff : root u x ≠ root u y) (d : Real A B ls) (he : e ∈ ls) :
    single (path A x y) e = true ↔ single (run A x) e = true ∨ single (run A y) e = true := by
  obtain ⟨ol,l⟩ := generated u sx
  obtain ⟨pr,r⟩ := generated u sy
  have off : (e.1 ∈ run A x ∨ e.2 ∈ run A x) → ¬ (e.1 ∈ run A y ∨ e.2 ∈ run A y) := by
    intro h k
    rcases h with h|h <;> rcases k with k|k <;>
      apply disjoint l r (.stop ol) (.stop pr) diff h k <;>
      first | rfl | exact d.owner _ he | exact (d.owner _ he).symm
  by_cases pos : e.1 ∈ run A x ∨ e.2 ∈ run A x
  · have nn := not_or.mp (off pos)
    simp [ParityDefect.single,path,nn.1,nn.2]
  · have nn := not_or.mp pos
    simp [ParityDefect.single,path,nn.1,nn.2]

theorem ap1 (sx : g.role x = .plus) (sy : g.role y = .plus)
    (diff : root u x ≠ root u y) (d : Real A B ls) : AP1 B (path A x y) ls := by
  obtain ⟨a,ha,sa,ba,fa⟩ := fromOne sx d
  obtain ⟨b,hb,sb,bb,fb⟩ := fromOne sy d
  have ne : a ≠ b := fun h => diff (ba.symm.trans ((congrArg (fun e => g.block e.1) h).trans bb))
  have m : ∀ i, i ∈ ls.filter (single (path A x y)) ↔ i = a ∨ i = b := by
    intro i
    rw [List.mem_filter]
    by_cases hi : i ∈ ls
    · rw [sings sx sy diff d hi,fa i hi,fb i hi]; simp [hi]
    · exact ⟨fun h => False.elim (hi h.1),fun h => by rcases h with rfl|rfl <;> contradiction⟩
  rcases two (d.nd.filter _) ne m with h|h
  · exact ⟨a,b,ne,h,sa,sb⟩
  · exact ⟨b,a,ne.symm,h,sb,sa⟩

theorem project {X Y : List V} (ap : AP1 B X ls)
    (real : ∀ i ∈ ParityBud.ends ls, i ∈ X ↔ i ∈ Y) : AP1 B Y ls := by
  obtain ⟨a,b,ne,fil,sa,sb⟩ := ap
  refine ⟨a,b,ne,?_,sa,sb⟩
  rw [←fil]
  apply List.filter_congr
  intro e he
  simp only [ParityDefect.single,real _ (ParityTight.ends_iff.mpr ⟨e,he,.inl rfl⟩),
    real _ (ParityTight.ends_iff.mpr ⟨e,he,.inr rfl⟩)]

#print axioms one
#print axioms two
#print axioms nd_lines
#print axioms tailFull
#print axioms occurs
#print axioms place
#print axioms stays
#print axioms fromOne
#print axioms sings
#print axioms ap1
#print axioms project
end ParitySenderReal
