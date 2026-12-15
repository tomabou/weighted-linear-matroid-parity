import WordGaugeGenerate
namespace WordRAM.Native.Low32.Flat.Balanced
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open Reopen Reopen.Gauge
open PortController (span)
open WordRelative.Source
open Ingest (dir)
open Ordinary
set_option linter.unusedSectionVars false
set_option maxRecDepth 7400
set_option maxHeartbeats 2600000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {w : Books P} {r t i j b n : Nat}
  {c : Cursor sc u} {T : TensorBlocks.Table}
  {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {file : File b} {code : List Code}
open PortController (grand)
open Reopen.Gauge.Word (Shadow Low Fine WordOf center target Bank)
variable {x : Sheet F P} {old h y : Mem b} {p q : Lex P} {α β : Nat→Int}
  {ρ : Env b} {k l m : Nat} {s : Int}

variable {xs : List Nat}
structure Arrangement (ρ : Env b) (w : Books P) (xs : List Nat) (n r : Nat) : Prop
    extends Registers ρ n r (steps w xs+2*w.cs.length) where
  cuts : atReg ρ .tj w.cs.length
  work : atReg ρ .terms xs.length
  room : Small b (r+steps w xs)
  pos : 0<r
  more : Small b (r+steps w xs+2*w.cs.length)

theorem Arrangement.set (reg : Arrangement ρ w xs n r) (sm : Small b t) :
    At (bind ρ .old t) r w.cs.length t :=
  ⟨⟨one_saved reg.one (by decide),one_saved reg.neg (by decide),reg.space⟩,
    one_saved reg.start (by decide),one_saved reg.cuts (by decide),one_bound sm⟩

def processed (h : Mem b) (w : Books P) (dir : Nat→Nat) (r t : Nat) :=
  ∀j<t, LinksAt h w dir r j ∧ RollAt h w r j

theorem stageCuts (ok : Ready sc u x) (data : Index old x.book (axes x) dir r)
    (reg : Arrangement ρ x.book (axes x) n r) (t : Nat) (le : t≤x.book.cs.length) :
    ∃ h q,Steps old ρ .old writeCut t h q ∧ Clean old h ∧ processed h x.book dir r t ∧
      q≤1+(103+30*x.book.cs.length)*t := by
  induction t with
  | zero => exact ⟨old,1,.start,.refl,fun _ m=>False.elim (Nat.not_lt_zero _ m),by omega⟩
  | succ t ih =>
    obtain ⟨h,q,prev,c,p,bnd⟩ := ih (by omega)
    have sm := reg.cuts.small.down (show t≤x.book.cs.length by omega)
    obtain ⟨y,_,run,fr,same,link,pay,fee⟩ := write_cut ok (reg.set sm) (c.data reg.space data)
      reg.pos (reg.room.down (by unfold steps;omega)) le
    refine ⟨y,_,.step prev sm run,c.trans fr,?_,by rw [Nat.mul_succ];omega⟩
    intro j mj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ mj) with prior|rfl
    · exact ⟨same (by omega) (p j prior).1, same (by omega) (p j prior).2⟩
    exact ⟨link,pay⟩

theorem stageLeaves (data : Index old w xs dir r) (reg : Arrangement ρ w xs n r)
    (init : processed old w dir r w.cs.length) (t : Nat) (le : t≤xs.length) :
    ∃ h q,Steps old ρ .old writeAxis t h q ∧ Clean old h ∧ processed h w dir r w.cs.length ∧
      (∀j<t,LeafAt h w xs dir r j) ∧ q≤1+(103+30*w.cs.length)*t := by
  induction t with
  | zero => exact ⟨old,1,.start,.refl,init,fun _ m=>False.elim (Nat.not_lt_zero _ m),by omega⟩
  | succ t ih =>
    obtain ⟨h,q,prev,c,p,cells,bnd⟩ := ih (by omega)
    have sm := reg.work.small.down (show t≤xs.length by omega)
    obtain ⟨y,_,run,fr,same,leaf,fee⟩ := write_leaf (reg.set sm) (c.data reg.space data)
      reg.pos reg.room le
    refine ⟨y,_,.step prev sm run,c.trans fr,?_,?_,by rw [Nat.mul_succ];omega⟩
    · intro j mj
      exact ⟨same (by omega) (p j mj).1,same (by omega) (p j mj).2⟩
    intro j mj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ mj) with prior|rfl
    · exact same (by omega) (cells j prior)
    exact leaf

theorem program (ok : Ready sc u x) (data : Index old x.book (axes x) dir r)
    (reg : Arrangement ρ x.book (axes x) n r) :
    ∃ h q, Exec old ρ schedule h q ∧ Clean old h ∧ Tape h x.book (axes x) dir r ∧
      q≤8+(103+30*x.book.cs.length)*(x.book.cs.length+(axes x).length) := by
  obtain ⟨h,_,run,cl,pre,cap⟩ := stageCuts ok data reg _ (Nat.le_refl _)
  obtain ⟨y,_,ev,keep,parts,rows,fee⟩ := stageLeaves (cl.data reg.space data) reg pre _ (Nat.le_refl _)
  exact ⟨y,_,.both (.loop (var_read reg.cuts) run) (.loop (var_read reg.work) ev),
    cl.trans keep,⟨fun _ m=>(parts _ m).1,fun _ m=>(parts _ m).2,rows⟩,by rw [Nat.mul_add];omega⟩


def invert : Cmd := .store .gram (.reg .labels) fromLeaf .zero rootAt
def Rev (h : Mem b) (w : Books P) (xs : List Nat) (r t : Nat) :=
  ∀j<t,get h .gram 1 (dir (atAxis xs j)) 0=addr w r j

theorem untouched {z : Int} (a : Op h k i j s) (ne : k≠t) :
    Op (put h .gram 1 t 0 z) k i j s := by
  have eq (d : Nat) : get (put h .gram 1 t 0 z) .gram 1 k d=get h .gram 1 k d := by
    simp [get,put,idx_eq a.base,ne]
  exact ⟨a.base,(eq _).trans a.left,(eq _).trans a.right,(eq _).trans a.op,a.pm⟩

theorem inverse (nd : xs.Nodup) (data : Index old w xs dir r) (reg : Arrangement ρ w xs n r)
    (base : Tape old w xs dir r) (t : Nat) (le : t≤xs.length) :
    ∃ h q,Steps old ρ .old invert t h q ∧ Clean old h ∧ Tape h w xs dir r ∧
      Rev h w xs r t ∧ q≤1+24*t := by
  induction t with
  | zero=>exact ⟨_,_,.start,.refl,base,by intro;intro;omega,by omega⟩
  | succ t ih=>
    obtain ⟨h,q,ev,cl,tap,all,fee⟩:=ih (by omega)
    have sm:=reg.work.small.down (show t≤xs.length by omega)
    have a:=reg.set sm
    have d:=cl.data reg.space data
    let p:=dir (atAxis xs t)
    have lt:p<r:=d.dim _ (axis_mem le)
    have index : Eval h (bind ρ .old t) fromLeaf p 8 := by
      unfold p
      rw [←d.ptr t le]
      exact .load a.three (var_read a.idx) zero_read
    have out : Small b (addr w r t):=reg.room.down (by unfold addr steps;omega)
    refine ⟨_,_,.step ev sm (.store (var_read a.one) index zero_read (a.rootAt out)),
      cl.trans (writing _ _ _ _),⟨fun j hj=>untouched (tap.links j hj) (by omega),
      fun j hj=>untouched (tap.roll j hj) (by omega),
      fun j hj=>untouched (tap.leaf j hj) (by omega)⟩,?_,by omega⟩
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with prev|rfl
    · have ne:dir (atAxis xs j)≠p:=by
        unfold p dir atAxis
        rw [List.getElem?_eq_getElem (by omega),List.getElem?_eq_getElem le,Option.getD_some,
          Option.getD_some,ne_eq,Nat.add_right_cancel_iff]
        intro e
        have := congrArg (fun a=>xs.idxOf a) e
        rw [nd.idxOf_getElem,nd.idxOf_getElem] at this
        omega
      have sj:Small b (dir (atAxis xs j)):=reg.room.down (by have:=d.dim _ (axis_mem (show j<xs.length by omega));omega)
      have eq : get (put h .gram 1 p 0 (addr w r t)) .gram 1 (dir (atAxis xs j)) 0=
          get h .gram 1 (dir (atAxis xs j)) 0:=by simp [get,put,idx_eq sj,ne]
      exact eq.trans (all _ prev)
    exact written (reg.space.down (by decide : 1≤66)) (reg.room.down (by omega)) small_zero (nat_fits out)

#print axioms inverse
end WordRAM.Native.Low32.Flat.Balanced
