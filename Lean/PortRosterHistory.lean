import PortRosterRoles
import RebuildRep
import RebuildRetire
import RebuildDropDual
import BoardTrack
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Project the actual phase history to the *only* events changing
slot membership. Both orientations of a normal fold and the exact
retired bud-tip pair are proved from their actual update equations.
A source fold requires no physical write to the class bank. -/
namespace PortRoster.Roles
open Lean.Grind ParityCode ParityPrice ForestLine.Executable
open BoardCalendar (Log History)
set_option maxHeartbeats 680000
set_option maxRecDepth 5000
variable {F P : Type} {s q z : Log F P} {e : Notice} {xs ys : List Notice}

def row (s : Log F P) := s.desk.shelf.rows
def col (s : Log F P) := s.desk.shelf.cols

inductive Trail : Log F P → Log F P → List Notice → Prop where
  | same {a b : Log F P} (flat : a.flat b)
      (rows : (row b).Perm (row a)) (cols : (col b).Perm (col a)) : Trail a b []
  | one {a b : Log F P} {e : Notice} (flat : a.flat b)
      (ed : Change e (row a) (col a) (row b) (col b)) : Trail a b [e]
  | join {a b c : Log F P} {l r : List Notice} :
      Trail a b l → Trail b c r → Trail a c (l++r)

theorem Trail.flat (h : Trail s q xs) : s.flat q := by
  induction h with
  | same f _ _ => exact f
  | one f _ => exact f
  | join _ _ a b => exact a.trans b

section
variable [Field F]

theorem clip (a : Shelf F) (d : Clip) (fresh : a.Fresh d) :
    (a.applyClip d=a) ∨
      (∃ e, Change e a.rows a.cols (a.applyClip d).rows (a.applyClip d).cols) := by
  rw [Shelf.applyClip]
  cases d.stem with
  | none => exact .inl rfl
  | some p =>
    dsimp only
    split
    · exact .inr ⟨_,.grow (i:=d.tip) (j:=d.bud)
        ⟨List.perm_middle,List.perm_middle,fresh.1,fresh.2.1,fresh.2.2⟩⟩
    exact .inr ⟨_,.grow (i:=d.bud) (j:=d.tip)
      ⟨List.perm_middle,List.perm_middle,fresh.2.1,fresh.1,fresh.2.2.symm⟩⟩
end

open RebuildLive RebuildBorderShape RebuildRep RebuildRetire
variable [Field F] [IntModule P] [LE P] {sc : Scalars P}

omit [IntModule P] [LE P] in
theorem dropRoles {b : RebuildLive.State F (Lex P)} {k : Nat} {m : k∈b.w.keys}
    {key owner : Nat → Nat} (ds : BoardCalendar.Charted s b)
    (ext : Ext (retired b k m) b k)
    (part : (ParityBud.ends b.w.G).Perm (s.desk.shelf.B ++ s.desk.shelf.N)) :
    let old := retired b k m
    let after := s.expand b k m key owner
    Change ⟨false,R old k,C old k⟩ (row s) (col s) (row after) (col after) := by
  intro old after
  obtain ⟨r,c⟩ := RebuildRep.order ext
  have a := ds.dummies.trans r
  have d := ds.extras.trans c
  have fresh := RebuildBorderShape.fresh ext
  have eq : (row after++col after).Perm old.w.panel := RebuildRep.concat (s:=old) part
  apply Change.retire
  exact ⟨(a.append_left s.desk.shelf.B).trans List.perm_middle,
    (d.append_left s.desk.shelf.N).trans List.perm_middle,
    fun h=>fresh.2.1 (eq.mem_iff.mp h),fun h=>fresh.2.2 (eq.mem_iff.mp h),fresh.1⟩

theorem project (h : History sc s q) : ∃ xs, Trail s q xs := by
  induction h with
  | same s => exact ⟨[],.same (.refl s) (List.Perm.refl _) (List.Perm.refl _)⟩
  | thenDo _ _ a b =>
    obtain ⟨l,g⟩ := a
    obtain ⟨r,f⟩ := b
    exact ⟨_,.join g f⟩
  | layout u v r p => exact ⟨[],.same (Log.rebindFlat (u.append v) r p) u v⟩
  | matrix a m k => exact ⟨[],.same (Log.matrix m k) (List.Perm.refl _) (List.Perm.refl _)⟩
  | wake p v e => exact ⟨[],.same (Log.discovery v e) (List.Perm.refl _) (List.Perm.refl _)⟩
  | @reattach a p x y vacant =>
    exact ⟨[],.same (History.flat (History.reattach (sc:=sc) (s:=a) p x y vacant))
      (List.Perm.refl _) (List.Perm.refl _)⟩
  | @contract a c t d v plan fresh nt nd =>
    have flat := History.flat (History.contract (s:=a) v plan fresh nt nd)
    rcases clip a.desk.shelf (a.desk.tag c t d) fresh with eq|⟨e,g⟩
    · have k : (a.fold c t d).desk.shelf=a.desk.shelf := eq
      exact ⟨[],.same flat (by rw [row,row,k]) (by rw [col,col,k])⟩
    exact ⟨[e],.one flat g⟩
  | @fold a c t d v plan fresh nt nd =>
    have flat := Log.fused v plan fresh nt nd
    rcases clip a.desk.shelf (a.desk.tag c t d) fresh with eq|⟨e,g⟩
    · have k : (a.fold c t d).desk.shelf=a.desk.shelf := eq
      exact ⟨[],.same flat (by rw [row,row,k]) (by rw [col,col,k])⟩
    exact ⟨[e],.one flat g⟩
  | turn p x n back rev => exact ⟨[],.same (Log.exposed n back rev) (List.Perm.refl _) (List.Perm.refl _)⟩
  | drop m key owner ds v co latch zero part n back =>
    have br := RebuildRetire.border m v co latch zero
    have a := (Log.shadow (key:=key) (owner:=owner) ds br part (fun i=>(back.names i).mp)).1
    exact ⟨_,.one a (dropRoles (key:=key) (owner:=owner) ds br.toExt part)⟩

#print axioms clip
#print axioms dropRoles
#print axioms project
end PortRoster.Roles
