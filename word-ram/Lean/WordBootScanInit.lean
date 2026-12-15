import WordBootMain

/-! Ordinary-index initialization for the physical region scanner. -/
namespace WordBootScanInit
open WordRAM WordRAM.Native WordRAM.Ordinary ParityCode
open WordBootAuxCPU (atPC inst)
open WordBootCursor (write write_read write_other)
open PortController (loc)
open ParityPriceDigits (count)

def code : List Code :=
  [.ordinary (.mov (.reg 6) (.reg 0)),
   .ordinary (.mov (.reg 5) (.reg 4)),
   .ordinary (.mov (.reg 4) (.reg 1)),
   .ordinary (.lit (.reg 1) 0),
   .ordinary (.lit (.reg 2) 0),
   .ordinary (.lit (.reg 3) 0),
   .ordinary (.lit (.reg 11) 0),
   .ordinary (.lit (.reg 12) 1)]

def output (u : Input F P) (σ : State b f) :=
  write (write (write (write (write (write (write (write σ 6 u.m) 5 (count u))
    4 u.g) 1 0) 2 0) 3 0) 11 0) 12 1

variable {b f : Nat} {F P : Type} [Lean.Grind.Field F] [DecidableEq F]
  {C : Codec F f} {I : InputROM b f} {H : File b} {σ : State b f} {u : Input F P}

theorem movAt {pr : List Code} {pc r a v : Nat} (room : Small b pc)
    (entry : pr.getD pc (.ordinary .abort) = .ordinary (.mov (.reg r) (.reg a)))
    (e : labelAt σ (.reg a)=v) :
    Tick C I pr (atPC σ H pc) (.step (atPC (write σ r v) H (pc+1))) 1 := by
  apply inst room entry (R:=.step _)
  unfold dispatch si socket next go write
  simp only [idx_eq room]
  have r : (σ.ix (idx b a)).val = v := e
  rw [r]

theorem run (before after : List Code) (room : Small b (before.length+7)) (regs : Small b 12)
    (hm : labelAt σ (.reg 0)=u.m) (hg : labelAt σ (.reg 1)=u.g)
    (hn : labelAt σ (.reg 4)=count u)
    (rm : Small b u.m) (rg : Small b u.g) (rn : Small b (count u)) :
    Run C I (before++WordBootScanInit.code++after) (atPC σ H before.length)
      (.step (atPC (output u σ) H (before.length+8))) 8 ∧
      WordBootRow.Position u (output u σ) 0 0 0 u.g ∧
      labelAt (output u σ) (.reg 6)=u.m ∧ (output u σ).data=σ.data := by
  let a := write σ 6 u.m
  let c := write a 5 (count u)
  let d := write c 4 u.g
  let e := write d 1 0
  let g := write e 2 0
  let h := write g 3 0
  let i := write h 11 0
  let j := write i 12 1
  have r (x : Nat) (hx : x≤12) := regs.down hx
  have keep (s : State b f) (x y v : Nat) (hx : x≤12) (hy : y≤12) (ne : x≠y) :
      labelAt (write s y v) (.reg x)=labelAt s (.reg x) :=
    write_other s v (r y hy) (r x hx) ne
  have rn' : labelAt a (.reg 4)=count u :=
    (keep σ 4 6 _ (by decide) (by decide) (by decide)).trans hn
  have rg' : labelAt c (.reg 1)=u.g :=
    (keep a 1 5 _ (by decide) (by decide) (by decide)).trans
      ((keep σ 1 6 _ (by decide) (by decide) (by decide)).trans hg)
  have pc (x : Nat) (hx : x<8) : Small b (before.length+x) := room.down (by omega)
  have step (x : Nat) (hx : x<8) :=
    WordBootCell.embedded before WordBootScanInit.code after x hx
  have p0 := movAt (C:=C) (I:=I) (σ:=σ) (H:=H) (r:=6) (a:=0)
    (pc 0 (by decide)) (step 0 (by decide)) hm
  have p1 := movAt (C:=C) (I:=I) (σ:=a) (H:=H) (r:=5) (a:=4)
    (pc 1 (by decide)) (step 1 (by decide)) rn'
  have p2 := movAt (C:=C) (I:=I) (σ:=c) (H:=H) (r:=4) (a:=1)
    (pc 2 (by decide)) (step 2 (by decide)) rg'
  have p3 := WordBootRows.litAt (C:=C) (I:=I) (σ:=d) (H:=H) (r:=1) (z:=0)
    (pc 3 (by decide)) (step 3 (by decide))
  have p4 := WordBootRows.litAt (C:=C) (I:=I) (σ:=e) (H:=H) (r:=2) (z:=0)
    (pc 4 (by decide)) (step 4 (by decide))
  have p5 := WordBootRows.litAt (C:=C) (I:=I) (σ:=g) (H:=H) (r:=3) (z:=0)
    (pc 5 (by decide)) (step 5 (by decide))
  have p6 := WordBootRows.litAt (C:=C) (I:=I) (σ:=h) (H:=H) (r:=11) (z:=0)
    (pc 6 (by decide)) (step 6 (by decide))
  have p7 := WordBootRows.litAt (C:=C) (I:=I) (σ:=i) (H:=H) (r:=12) (z:=1)
    (pc 7 (by decide)) (step 7 (by decide))
  have unchanged (s : State b f) (x y v : Nat) (hx : x≤12) (hy : y≤12) (ne : x≠y) :
      labelAt (write s y v) (.reg x)=labelAt s (.reg x) := keep s x y v hx hy ne
  change _ ∧ WordBootRow.Position u j 0 0 0 u.g ∧ labelAt j (.reg 6)=u.m ∧ _
  refine ⟨.more p0 (.more p1 (.more p2 (.more p3 (.more p4 (.more p5 (.more p6 (.one p7))))))),
    ⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,rfl⟩
  all_goals first
    | exact write_read i 12 (r 1 (by decide))
    | simp only [j,i,h,g,e,d,c,a,loc,Nat.zero_mul,Nat.zero_add]
      repeat first | rw [unchanged _ _ _ _ (by decide) (by decide) (by decide)]
      first
      | exact write_read _ _ small_zero
      | exact write_read _ _ (r 1 (by decide))
      | exact write_read _ _ rg
      | exact write_read _ _ rn
      | exact write_read _ _ rm

#print axioms run
end WordBootScanInit
