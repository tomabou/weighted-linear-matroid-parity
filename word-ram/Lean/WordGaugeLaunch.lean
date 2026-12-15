import WordGaugeChamber
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7600
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat→Nat} {g : Birth F P}

namespace Tint
open Ordinary WordRelative.Source WordOrbit.Stamp.Color
variable {f₀ : Nat} {codec : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code} {T : TensorBlocks.Table}
    {G : Book P} {s : Frontline F P}
    {e e₁ e₂ : Expr} {x₁ x₂ z₁ z₂ : Int}

namespace Chamber
open ParityUnits Double Relay
variable {U : Units g.desk.s.g Nat}

theorem preamble (s : Const ρ) (len : atReg ρ .terms N) (v : Double.Valid N g U) (m : tracks h 0 N (block g)) (a : Live h N g.desk.s) :
    ∃r z,Exec h ρ sealCmd z (21+29) ∧ Frame h r 8 0 ∧ Frame r z 8 4 ∧ Links z N g ∧
      Live z N g.desk.s := by
  have ss : Small b 8:=s.space.down (by decide)
  let r:=put h .gram 8 0 N (0:Nat)
  let z:=putKey r 0 N
  have fr : Frame h r 8 0:=Frame.id.put _ _
  have fz : Frame r z 8 4:=Frame.id.put _ _
  have ar:=shiftLive a fr ss
  have tr : tracks z 0 (N+1) (block g) := by
    intro i mi
    rw [fz.gr _ ss _ small_zero (.inr (by decide))]
    unfold r
    rw [read_put _ _ _ ss small_zero (len.small.down (by omega)) _ _ _ (nat_fits small_zero)]
    by_cases eq:i=N
    · have off:i∉g.desk.shelf.axes:=fun q=>by have:=v.scope _ q;omega
      simp [block,eq] at off ⊢;simp [off]
    rw [ite_eq_right (by omega),m i (by omega)]
  obtain ⟨table,save⟩:=ar.toTable.write (k:=0) ss len.small
  have az : Live z N g.desk.s := by
    refine ⟨table,?_,a.room⟩
    intro i mi
    unfold parent z
    rw [save _ (a.room _ mi),ite_eq_right (by omega)];exact ar.valid i mi
  refine ⟨r,z,.both (.store (s.literal _ (by decide)) (s.literal _ (by decide)) (var_read len) .zero)
    (.store (s.literal _ (by decide)) (s.literal _ (by decide)) zero_read (var_read len)),fr,fz,⟨tr,?_⟩,az⟩
  intro i branch
  have vd:=v
  rcases branch with rfl|mi
  · have off:i∉g.desk.shelf.axes:=fun q=>Nat.lt_irrefl _ (vd.scope _ q)
    rw [block,ite_eq_right off,Double.point,ite_eq_left rfl]
    exact WordRAM.written ss (ss.down (by decide)) small_zero len.fit
  have mem:=vd.live _ mi
  rw [block,ite_eq_left mem,Double.point,ite_eq_right (Nat.ne_of_lt (vd.scope _ mem)),
    az.toTable.read (az.room _ mi)]
  exact congrArg Nat.cast (az.valid i mi)


def prepare := Cmd.both sealCmd arms

structure Prepared (old h : Mem b) (N : Nat) (g : Birth F P) : Prop where
  model : Model h N g.desk
  forest : Forest h N g
  links : Links h N g
  live : Live h N g.desk.s
  other : ∀a,a≠.gram→h a=old a
  same : ∀p,Small b p→∀j,Small b j→p≠8 ∨ (j≠0 ∧ j≠2 ∧ j≠4 ∧ j≠5 ∧ j≠6)→∀z,
    get h .gram p j z=get old .gram p j z

theorem setup (v : Double.Valid N g U) (tree : Fork U i j g.fork)
    (p : Live h N g.desk.s) (m : tracks h 0 N (block g)) (data : Model h N g.desk)
    (a : Const ρ) (len : atReg ρ .terms N) (room : Small b (N+1))
    (left : atReg ρ .blocks i) (right : atReg ρ .width j) :
    ∃z,Exec h ρ prepare z (500*N+116) ∧ Prepared h z N g := by
  obtain ⟨s,t,lock,h₀,h₄,start,live⟩:=preamble a len v m p
  obtain ⟨r,z,e,fr,tr,forest⟩:=double a room v start left right tree len
  have ss:Small b 8:=a.space.down (by decide)
  have eq: ∀p,Small b p→∀j,Small b j→p≠8 ∨ (j≠0 ∧ j≠2 ∧ j≠4 ∧ j≠5 ∧ j≠6)→∀w,
      get z .gram p j w=get h .gram p j w := by
    intro l sl d sd ok w
    rw [tr.gr _ sl _ sd (by omega),fr.gr _ sl _ sd (by omega),h₄.gr _ sl _ sd (by omega),
      h₀.gr _ sl _ sd (by omega)]
  have key := fun i=>(tr.gr _ ss 4 (ss.down (by decide)) (by decide) i).trans
    (fr.gr _ ss _ (ss.down (by decide)) (by decide) i)
  have lz : Live z N g.desk.s:=by
    refine ⟨fun k sk=>by rw [key];exact live.toTable k sk,?_,live.room⟩
    intro j sj;unfold Relay.parent Relay.key;rw [key];exact live.valid j sj
  obtain ⟨f,d,y⟩:=data
  have v : Data z N f:=by
    intro l ml
    unfold Accept
    rw [eq _ ss _ (a.space.down (by decide)) (by decide),eq _ ss _ (a.space.down (by decide)) (by decide),
      eq _ ss _ (a.space.down (by decide)) (by decide)]
    exact d l ml
  have cost : 500*N+116=21+29+(bill 5 N+bill 6 N):=by unfold bill Double.price Double.fee;omega
  rw [cost]
  refine ⟨z,.both lock e,⟨_,v,y⟩,forest,tr.links ss (by decide) (fr.links ss (by decide) start),
    lz,?_,eq⟩
  intro l ne
  rw [tr.other l ne,fr.other l ne,h₄.other l ne,h₀.other l ne]

theorem launch (v : Double.Valid N g U) (tree : Fork U i j g.fork)
    (p : Live file.main N g.desk.s) (m : tracks file.main 0 N (block g))
    (data : Model file.main N g.desk)
    (a : Const file.env) (len : atReg file.env .terms N) (room : Small b (N+1))
    (left : atReg file.env .blocks i) (right : atReg file.env .width j)
    (op : Native.fetch prog σ=.execute false prepare)
    (code : Native.fetch prog (Ordinary.next σ)=.compute false .blk gate) :
    ∃z n,Run codec I prog ⟨σ,file⟩ (.step ⟨Ordinary.next (Ordinary.next σ),
      {file with main:=z,env:=bind file.env .blk (bit (armed g))}⟩) n ∧ n≤125+800*N ∧
      Prepared file.main z N g := by
  obtain ⟨z,exec,pass⟩:=setup v tree p m data a len room left right
  obtain ⟨n,r,l⟩:=native (codec:=codec) (I:=I) (file:={file with main:=z}) v tree
    pass.live pass.forest pass.model a len code
  have step:Tick codec I prog ⟨σ,file⟩ (.step ⟨Ordinary.next σ,{file with main:=z}⟩)
      (500*N+116+1):=by unfold Tick;rw [op];exact .execute exec
  exact ⟨z,_,.more step r,by omega,pass⟩

#print axioms launch
end Chamber

end Tint
end WordRAM.Native.Low32.Chrono
