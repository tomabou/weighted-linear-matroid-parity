import PortIndexFootprint

/-! Safe read footprints of the live cursor and each saved right
subtree are preserved by the actual left/right descent. The bounds of
the protected tournament gap are independent of the moving allocator. -/
namespace PortIndexSafeLoop
open Lean.Grind PortChart ParityCode ParityMachine
open FiveScanIndex (Tree same depth)
open PortIndexPath (Frame down)
open PortIndexPhysical (Parsed)
open PortIndexFootprint (Safe)
open PortIndexDescend (step move loop left right hit)
set_option maxHeartbeats 2300000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {F P : Type}

inductive Stack (frame : Nat → Prop) (cutoff : Nat) (f ix : Nat → Nat) : List (Frame Nat Nat) → Nat → Prop where
  | nil {q} : cutoff≤q → Stack frame cutoff f ix [] q
  | push {q v s R p} :
    Stack frame cutoff f ix s q → Safe frame cutoff f ix R p →
    100≤v → v<cutoff → frame v → ix v=f v+1 → ix q=v → ix (q+1)=p → Stack frame cutoff f ix (⟨v,R⟩::s) (q+2)

theorem Stack.room {cutoff : Nat} {f ix : Nat → Nat} {s : List (Frame Nat Nat)} {q : Nat}
    (h : Stack frame cutoff f ix s q) : cutoff≤q := by
  induction h <;> omega

theorem Stack.agrees {cutoff : Nat} {f a b : Nat → Nat} {s : List (Frame Nat Nat)} {q : Nat}
    (h : Stack frame cutoff f a s q) (lo : 100≤cutoff)
    (keep : ∀ i, 100≤i → i<q → b i=a i) : Stack frame cutoff f b s q := by
  induction h with
  | nil h => exact .nil h
  | @push q v s R p mem right vL vH vf tag row ptr ih =>
    have hq := mem.room
    refine .push (ih (fun i hi hl => keep i hi (by omega)))
      (right.same (fun i hi hl => keep i hi (by omega))) vL vH vf ?_ ?_ ?_
    · rwa [keep _ vL (by omega)]
    · rwa [keep _ (by omega) (by omega)]
    · rwa [keep _ (by omega) (by omega)]

structure Entered (frame : Nat → Prop) (cutoff k : Nat) (f : Nat → Nat) (t : Tree Nat Nat)
    (s : List (Frame Nat Nat)) (x : Ctrl F P) : Prop where
  hi : 100≤cutoff
  cur : Safe frame cutoff f x.index t (x.index 91)
  trail : Stack frame cutoff f x.index s (x.index 93)
  forbid : x.index 64=k+1
  zero : x.index 65=0
  one : x.index 84=1
  answer : x.index 83=0
  tail : x.index 86=0

structure Finished (foot : Nat → Prop) (cutoff : Nat) (f : Nat → Nat) (incoming : Nat) (ans : PortIndexPath.Result Nat Nat)
    (x y : Ctrl F P) : Prop where
  cursor : y.index 91=0
  result : y.index 83=ans.found.getD 0
  remain : Safe foot cutoff f y.index ans.tail (y.index 86)
  stack : Stack foot cutoff f y.index ans.stack (y.index 93)
  count : y.index 93+2*incoming=x.index 93+2*ans.stack.length
  alloc : y.index 60=x.index 60
  floor : y.index 87=x.index 87
  frame : ∀ i, 100≤i → i<x.index 93 → y.index i=x.index i
  val : y.value=x.value
  field : y.field=x.field
  res : y.result=x.result

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P}

theorem run {cutoff k : Nat} {f : Nat → Nat} {t : Tree Nat Nat}
    {s : List (Frame Nat Nat)} {x : Ctrl F P} (en : Entered frame cutoff k f t s x) :
    ∃ y, Runs sc u loop x y (29*depth t+1) ∧
      Finished frame cutoff f s.length (down f k t s) x y := by
  induction t generalizing x s with
  | nil =>
    have cur : x.index 91=0 := by
      cases hx : x.index 91 with
      | zero => rfl
      | succ q =>
        have a := en.cur
        rw [hx] at a
        cases a
    have term : test x (.le 91 65) := by simp [test,cur,en.zero]
    have tail : Safe frame cutoff f x.index .nil (x.index 86) := en.tail ▸ Safe.nil
    exact ⟨x,Runs.stop sc u term step,⟨cur,en.answer,tail,en.trail,rfl,rfl,rfl,fun _ _ _ => rfl,rfl,rfl,rfl⟩⟩
  | node m l item r il ir =>
    have oldRoom := en.trail.room
    cases t : x.index 91 with
    | zero =>
      have h := en.cur
      rw [t] at h
      cases h with
      | node hi _ _ _ _ _ _ _ _ _ _ => omega
    | succ ptr =>
      have orig := en.cur
      rw [t] at orig
      cases orig with
      | @node _ _ _ _ _ lp rp xh limit low up fi fp f1 f2 f3 tag al ai ar am leftLive rightLive =>
        obtain ⟨a,pa,p⟩ := PortIndexPhysical.inspect (sc:=sc) (u:=u) en.cur.resident en.zero en.forbid
        have lc : a.index 61=lp := by rw [p.left,t,al]
        have rc : a.index 63=rp := by rw [p.right,t,ar]
        have keepLarge (i : Nat) (hi : 100≤i) : a.index i=x.index i := by
          apply p.keep
          simp
          omega
        have old (i : Nat) (h : i∉[61,62,63,88,89,90,92,94]) : a.index i=x.index i := p.keep _ h
        have top : a.index 93=x.index 93 := old 93 (by decide)
        have choose : ¬test x (.le 91 65) := by simp [test,t,en.zero]
        have blank : a.index 65=0 := (old 65 (by decide)).trans en.zero
        have one : a.index 84=1 := (old 84 (by decide)).trans en.one
        have q : a.index 64=k+1 := (old 64 (by decide)).trans en.forbid
        by_cases blocked : same k l=true
        · by_cases sameItem : f item=k
          · have code : a.index 92=1 := by simp [p.branch,blocked,sameItem]
            let b := setI a 91 (a.index 63)
            have hop : Runs sc u move a b 4 := PortIndexDescend.rightRun blank one code
            have preserve (i : Nat) (no : i≠91) : b.index i=a.index i := by simp [b,setI,put,no]
            have keep (i : Nat) (lo : 100≤i) : b.index i=x.index i :=
              (preserve i (by omega)).trans (keepLarge i lo)
            have bp : b.index 91=rp := by simp [b,setI,put,rc]
            have btop : b.index 93=x.index 93 := (preserve 93 (by decide)).trans top
            have tr := en.trail.agrees en.hi (fun i lo _ => keep i lo)
            have stay : Entered frame cutoff k f r s b := ⟨en.hi,bp ▸ rightLive.same (fun i lo _ => keep i lo),
              btop ▸ tr,(preserve _ (by decide)).trans q,(preserve _ (by decide)).trans blank,
              (preserve _ (by decide)).trans one,(preserve _ (by decide)).trans
                ((old _ (by decide)).trans en.answer),(preserve _ (by decide)).trans ((old _ (by decide)).trans en.tail)⟩
            obtain ⟨y,tail,done⟩ := ir stay
            have cmp : depth r ≤ max (depth l) (depth r) := Nat.le_max_right _ _
            refine ⟨y,(Runs.again choose (pa.seq hop) tail).mono ?_,?_⟩
            · change 20+4+2+(29*depth r+1)≤29*(max (depth l) (depth r)+1)+1
              omega
            · simp only [down,blocked,ite_true,sameItem]
              exact ⟨done.cursor,done.result,done.remain,done.stack,by rw [done.count,btop],
                done.alloc.trans ((preserve _ (by decide)).trans (old _ (by decide))),
                done.floor.trans ((preserve _ (by decide)).trans (old _ (by decide))),
                fun i lo hi => (done.frame i lo (by rwa [btop])).trans (keep i lo),
                done.val.trans p.val,done.field.trans p.field,done.res.trans p.res⟩
          · have code : a.index 92=2 := by simp [p.branch,blocked,sameItem]
            let b := after sc a hit
            obtain ⟨hop,done,out,tail,kept,v,f₁,res⟩ :=
              PortIndexDescend.hitRun (sc:=sc) (u:=u) blank one code
            have stopNow : test b (.le 91 65) := by
              have a₀ : b.index 91=0 := done
              have b₀ : b.index 65=0 := (kept _ (by decide) (by decide) (by decide)).trans blank
              simp [test,a₀,b₀]
            have cut (i : Nat) (lo : 100≤i) : b.index i=x.index i :=
              (kept i (by omega) (by omega) (by omega)).trans (keepLarge i lo)
            have btop : b.index 93=x.index 93 := (kept 93 (by decide) (by decide) (by decide)).trans top
            refine ⟨b,(Runs.again choose (pa.seq hop) (Runs.stop sc u stopNow step)).mono ?_,?_⟩
            · change 20+7+2+1≤29*(max (depth l) (depth r)+1)+1
              omega
            · simp only [down,blocked,ite_true,sameItem,ite_false]
              exact ⟨done,out.trans p.item,(tail.trans rc) ▸ rightLive.same (fun i h _ => cut i h),
                btop ▸ en.trail.agrees en.hi (fun i h _ => cut i h),
                by rw [btop],(kept _ (by decide) (by decide) (by decide)).trans (old _ (by decide)),
                (kept _ (by decide) (by decide) (by decide)).trans (old _ (by decide)),
                fun i h _ => cut i h,v.trans p.val,f₁.trans p.field,res.trans p.res⟩
        · have code : a.index 92=0 := by simp [p.branch,blocked]
          obtain ⟨b,hop,j⟩ := PortIndexDescend.leftRun (sc:=sc) (u:=u) blank code
            (by rw [top];have := en.hi;omega)
          have keep (i : Nat) (lo : 100≤i) (hi : i<x.index 93) :
              b.index i=x.index i :=
            (j.keep i (by omega) (by omega) (by omega) (by omega)).trans (keepLarge i lo)
          have imm (i : Nat) (lo : 100≤i) (hi : i<cutoff) :
              b.index i=x.index i := keep i lo (by omega)
          have bg : b.index 91=lp := j.cursor.trans lc
          have bt : b.index 93=x.index 93+2 := j.stack.trans (congrArg (·+2) top)
          have record : b.index (x.index 93)=item := by rw [←top]; exact j.label.trans p.item
          have right : b.index (x.index 93+1)=rp := by rw [←top]; exact j.right.trans rc
          have pushed : Stack frame cutoff f b.index (⟨item,r⟩::s) (x.index 93+2) :=
            .push (en.trail.agrees en.hi keep) (rightLive.same imm) low up fi
              ((imm item low up).trans tag) record right
          have save (i : Nat) (h1 : i≠91) (h2 : i≠93) (h3 : i<100) : b.index i=a.index i :=
            j.keep i h1 h2 (by omega) (by omega)
          have stay : Entered frame cutoff k f l (⟨item,r⟩::s) b := ⟨en.hi,bg ▸ leftLive.same imm,
            bt ▸ pushed,(save _ (by decide) (by decide) (by decide)).trans q,
            (save _ (by decide) (by decide) (by decide)).trans blank,
            (save _ (by decide) (by decide) (by decide)).trans one,
            (save _ (by decide) (by decide) (by decide)).trans ((old _ (by decide)).trans en.answer),
            (save _ (by decide) (by decide) (by decide)).trans ((old _ (by decide)).trans en.tail)⟩
          obtain ⟨y,tail,done⟩ := il stay
          have cmp : depth l≤max (depth l) (depth r) := Nat.le_max_left _ _
          refine ⟨y,(Runs.again choose (pa.seq hop) tail).mono ?_,?_⟩
          · change 20+6+2+(29*depth l+1)≤29*(max (depth l) (depth r)+1)+1
            omega
          · simp only [down,blocked,Bool.false_eq_true,ite_false]
            refine ⟨done.cursor,done.result,done.remain,done.stack,?_,
              done.alloc.trans ((save _ (by decide) (by decide) (by decide)).trans (old _ (by decide))),
              done.floor.trans ((save _ (by decide) (by decide) (by decide)).trans (old _ (by decide))),
              fun i lo hi => (done.frame i lo (by omega)).trans (keep i lo hi),
              done.val.trans (j.val.trans p.val),done.field.trans (j.field.trans p.field),
              done.res.trans (j.res.trans p.res)⟩
            change y.index 93+2*s.length=x.index 93+2*(down f k l (⟨item,r⟩::s)).stack.length
            have c := done.count
            simp only [List.length_cons,Nat.mul_succ,bt] at c
            omega

#print axioms run
end PortIndexSafeLoop
