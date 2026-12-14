import PortEpochStripeTrail

namespace PortStrips.Restart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key read
open PortBill (physical)
open TensorBlocks (Table)
open StencilPort (header)
open ForestLine.Executable (Desk Shelf)
open PortLaunch.Records (ptr)
open PortRole (bank)
open PeelArray (Block)
open PortGauge.Form (Raw)
open PortChart.Replay (many manyRun hop Untouched)
open PortController (span)
open PortEpoch.Physical.Reader (shift)
set_option maxHeartbeats 2400000
set_option maxRecDepth 7200
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y z v : Ctrl F P} {t : Table}
  {i j k r N n A B T R g q p X Y V d : Nat} {xs ys zs : List Nat} {a : Desk F P}

def emptyWords := block [.save 39 44,.inc 39,.save 39 44]

theorem emptyWordsRun (sc : Scalars P) (u : Input F P)
    (e : x.index 39=p) (b : x.index 44=q) (lo : 128≤p) :
    ∃ y,Runs sc u emptyWords x y 3 ∧
      y.index p=q ∧ y.index (p+1)=q ∧
      (∀i,i≠39→i≠p→i≠p+1→y.index i=x.index i) ∧
      y.field=x.field ∧ y.value=x.value ∧ y.result=x.result := by
  let x₀:=setI x (x.index 39) (x.index 44)
  let x₁:=setI x₀ 39 (x₀.index 39+1)
  let y:=setI x₁ (x₁.index 39) (x₁.index 44)
  have h:x₁.index 39=p+1:=by
    unfold x₁ x₀
    rw [set_eq,set_ne _ _ (by omega),e]
  have z:x₁.index 44=q:=by
    unfold x₁ x₀
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega),b]
  refine ⟨y,straight sc u x _,?_,?_,?_,rfl,rfl,rfl⟩
  · unfold y;rw [set_ne _ _ (by omega)];unfold x₁ x₀
    rw [set_ne _ _ (by omega),e,set_eq,b]
  · unfold y;rw [h,set_eq,z]
  intro i n l m
  unfold y;rw [set_ne _ _ (by omega)];unfold x₁ x₀
  rw [set_ne _ _ n,set_ne _ _ (by omega)]

theorem beginRun (sc : Scalars P) (b : Setup t u R x) (bound : k<4)
    (h : x.index 39=headAt u.n R k) (q : x.index 44=slab u.n R (k+1)) :
    ∃ y,Runs sc u emptyWords x y 3 ∧ Trail t u R k x y ∧ Full t u R k [] y := by
  have lo:=b.low
  obtain ⟨y,r,e,f,a,l,v,z⟩:=emptyWordsRun sc u h q (by unfold headAt;omega)
  unfold headAt at e f a
  refine ⟨y,r,⟨fun j m i=>a j (by unfold safe at m;omega) (by
    have := (slabBounds (R:=R) b.pos bound)
    have step:=Nat.mul_le_mul_left (3*physical u.n) (show k+1≤4 from bound)
    have := b.pos; unfold base output physical at *;omega) (by
    have := b.pos;unfold base output physical at *;omega),?_,l,v,z⟩,⟨⟨?_,?_,?_,?_⟩,f⟩⟩
  · intro j ys small ne g
    have c:=a (base u.n R+2*j) (by omega) (by omega) (by omega)
    have d:=a (base u.n R+2*j+1) (by omega) (by omega) (by omega)
    refine ⟨⟨c.symm ▸ g.low,d.symm ▸ g.high,by rw [c,d,g.size],?_⟩,d.trans g.right⟩
    rw [c]
    apply g.block.copy
    intro i m _
    have p:=g.low
    have t₁:=(slabBounds (R:=R) b.pos small).1
    exact a i (by omega) (by omega) (by omega)
  · rw [e]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_succ _)) _
  · exact Nat.le_of_eq f
  · rw [e,f];rfl
  trivial

def start (k : Nat) := block [.mov 39 38,.mov 44 38] ;;ₚ many 39 (2*k) ;;ₚ
  many 44 8 ;;ₚ hop 44 1 (3*(k+1)) ;;ₚ emptyWords

theorem startRun (sc : Scalars P) (b : Setup t u R x) (bound : k<4) :
    ∃ y,Runs sc u (start k) x y (15*physical u.n+24) ∧
      Trail t u R k x y ∧ Full t u R k [] y := by
  let x₀:=setI (setI x 39 (x.index 38)) 44 (x.index 38)
  let x₁:=setI x₀ 39 (x₀.index 39+2*k)
  let x₂:=setI x₁ 44 (x₁.index 44+8)
  have q:Quiet x x₂:=by
    refine ⟨?_,rfl,rfl,rfl⟩
    intro i m
    unfold safe at m
    unfold x₂ x₁ x₀
    repeat rw [set_ne _ _ (by omega)]
  have addr:x₂.index 39=headAt u.n R k:=by
    unfold x₂ x₁ x₀ headAt
    rw [set_ne _ _ (by omega),set_eq,set_ne _ _ (by omega),set_eq,b.root]
  have top:x₂.index 44=base u.n R+8:=by
    unfold x₂ x₁ x₀
    rw [set_eq,set_ne _ _ (by omega),set_eq,b.root]
  have n:=(q.same 1 (by decide)).trans b.size
  obtain ⟨v,r,val,field,res,at₄₄,keep⟩:=shift sc u x₂ 44 1 (3*(k+1))
    (by decide) (by decide) (by decide)
  have a:Quiet x v:=q.link ⟨fun _ m=>keep _ (by unfold safe at m;omega) m.1,field,val,res⟩
  have z:Trail t u R k x v:=a.trail b.pos b.floor
  have l:v.index 44=slab u.n R (k+1):=by
    rw [at₄₄,top,n,slab,←Nat.mul_assoc,Nat.mul_comm (physical u.n) 3]
  obtain ⟨y,s,f,g⟩:=beginRun sc (b.next z) bound ((keep _ (by omega) (by omega)).trans addr) l
  have one:Runs sc u (block [.mov 39 38,.mov 44 38]) x x₀ 2:=straight sc u x _
  have two:=manyRun sc u x₀ 39 (2*k)
  have three:=manyRun sc u x₁ 44 8
  refine ⟨_,(one.seq (two.seq (three.seq (r.seq s)))).mono ?_,z.link f,g⟩
  have m:=Nat.mul_le_mul_left (x₂.index 1) (show 3*(k+1)+3≤15 by omega)
  omega

#print axioms startRun
end PortStrips.Restart

