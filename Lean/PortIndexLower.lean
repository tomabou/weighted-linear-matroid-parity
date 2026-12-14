import PortIndexThreshold

/-! Persistent lower cut through the same physical continuation bank as
extract. A cutoff test uses the endpoint's live signed weight pair. -/
namespace PortIndexLower
open Lean.Grind PortChart ParityCode ParityMachine
open PortIndexPath (Frame Result restore)
open PortIndexLoop (Entered Finished Stack)
open PortIndexPhysical (Resident)
open FiveScanIndex (Tree depth lower)
open ParityPrice (Lex)
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

def down (p : Nat → Bool) : Tree Nat Nat → List (Frame Nat Nat) → Result Nat Nat
  | .nil, s => ⟨none,.nil,s,0⟩
  | .node _ l x r, s =>
    let a := if p x then down p l (⟨x,r⟩::s) else down p r s
    {a with visits := a.visits+1}

theorem model (f : Nat → Nat) (p : Nat → Bool) (t : Tree Nat Nat) (s : List (Frame Nat Nat)) :
    let a := down p t s
    a.found=none ∧ restore f a.tail a.stack=restore f (lower f p t) s ∧
      a.visits≤depth t ∧ a.stack.length≤s.length+a.visits := by
  induction t generalizing s with
  | nil => simp [down,lower,depth]
  | node m l x r il ir =>
    cases b : p x
    · obtain ⟨found,res,dep,size⟩ := ir s
      simp only [down,b,Bool.false_eq_true,ite_false,lower]
      refine ⟨found,res,?_,?_⟩
      · change (down p r s).visits+1≤max (depth l) (depth r)+1
        have := Nat.le_max_right (depth l) (depth r)
        omega
      · change (down p r s).stack.length≤s.length+((down p r s).visits+1)
        omega
    · obtain ⟨found,res,dep,size⟩ := il (⟨x,r⟩::s)
      simp only [down,b,ite_true,lower]
      refine ⟨found,res,?_,?_⟩
      · change (down p l (⟨x,r⟩::s)).visits+1≤max (depth l) (depth r)+1
        have := Nat.le_max_left (depth l) (depth r)
        omega
      · simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using size

def probe : Cmd := block PortIndexLoad.load ;;ₚ PortIndexThreshold.program
def move : Cmd := PortIndexDescend.move
def step : Cmd := probe ;;ₚ move
def loop : Cmd := PortChart.loop (.le 91 65) step
def program : Cmd := loop ;;ₚ PortIndexUnwind.loop

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [Std.IsLinearOrder P] {sc : Scalars P} {u : Input F P} {x y : Ctrl F P}

def predValues (z : Nat → P) (i : Nat) : Bool := decide (¬ (⟨z i,z (i+1)⟩ : Lex P)≤⟨z 8,z 9⟩)

def Pred (x : Ctrl F P) := predValues x.value

theorem predSame (same : y.value=x.value) : Pred y=Pred x :=
  congrArg predValues same

structure Read (x y : Ctrl F P) (i : Nat) : Prop where
  mode : y.index 92=if Pred x i then 0 else 1
  left : y.index 61=x.index (x.index 91)
  item : y.index 62=i
  right : y.index 63=x.index (x.index 91+2)
  keep : ∀ j, j∉[61,62,63,89,92,94] → y.index j=x.index j
  val : y.value=x.value
  field : y.field=x.field
  res : y.result=x.result

theorem read (ptr : 100≤x.index 91) (item : x.index (x.index 91+1)=i) (live : 100≤i) :
    ∃ y, Runs sc u probe x y 16 ∧ Read x y i := by
  let a := after sc x PortIndexLoad.load
  have r : PortIndexLoad.Record x a := PortIndexLoad.loaded ptr (by rwa [item])
  obtain ⟨y,k,c,keep,v,f,s⟩ := PortIndexThreshold.run (sc:=sc) (u:=u) (x:=a)
  have ix : a.index 62=i := r.item.trans item
  refine ⟨y,(straight sc u x PortIndexLoad.load).seq k,
    ⟨?_,(keep _ (by decide) (by decide)).trans r.lc,(keep _ (by decide) (by decide)).trans ix,
      (keep _ (by decide) (by decide)).trans r.rc,?_,v.trans r.values,f.trans r.field,s.trans r.res⟩⟩
  · have eq : PortIndexThreshold.key a=⟨x.value i,x.value (i+1)⟩ := by
      simp [PortIndexThreshold.key,ix,r.values]
    have e : PortIndexThreshold.limit a=PortIndexThreshold.limit x := by
      simp [PortIndexThreshold.limit,r.values]
    rw [c,eq,e]
    by_cases h : (⟨x.value i,x.value (i+1)⟩ : Lex P)≤⟨x.value 8,x.value 9⟩ <;>
      simp [Pred,predValues,PortIndexThreshold.limit,h]
  · intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false,_root_.not_or] at hj
    exact (keep j (by grind only) (by grind only)).trans
      (r.keep j (by grind only) (by grind only) (by grind only) (by grind only) (by grind only))


theorem walk {cutoff k : Nat} {f : Nat → Nat} {t : Tree Nat Nat}
    {s : List (Frame Nat Nat)} (en : Entered cutoff k f t s x) :
    ∃ y, Runs sc u loop x y (24*depth t+1) ∧
      Finished cutoff f s.length (down (Pred x) t s) x y := by
  induction t generalizing x s with
  | nil =>
    have cur : x.index 91=0 := by
      cases h : x.index 91 with
      | zero => rfl
      | succ q =>
        have a := en.cur
        rw [h] at a
        cases a
    have term : test x (.le 91 65) := by simp [test,cur,en.zero]
    have tail : Resident cutoff f x.index .nil (x.index 86) := en.tail ▸ Resident.nil
    exact ⟨x,Runs.stop sc u term step,⟨cur,en.answer,tail,en.trail,rfl,rfl,rfl,
      fun _ _ _ => rfl,rfl,rfl,rfl⟩⟩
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
      | @node _ _ _ _ _ lp rp xh limit low up tag al ai ar am leftLive rightLive =>
        obtain ⟨a,pa,p⟩ := read (sc:=sc) (u:=u) (by rwa [t]) (by rwa [t]) low
        have lc : a.index 61=lp := by rw [p.left,t,al]
        have rc : a.index 63=rp := by rw [p.right,t,ar]
        have keepLarge (i : Nat) (hi : 100≤i) : a.index i=x.index i := by
          apply p.keep
          simp; omega
        have old (i : Nat) (h : i∉[61,62,63,89,92,94]) : a.index i=x.index i := p.keep _ h
        have top : a.index 93=x.index 93 := old 93 (by decide)
        have choose : ¬test x (.le 91 65) := by simp [test,t,en.zero]
        have blank : a.index 65=0 := (old 65 (by decide)).trans en.zero
        have one : a.index 84=1 := (old 84 (by decide)).trans en.one
        have q : a.index 64=k+1 := (old 64 (by decide)).trans en.forbid
        cases positive : Pred x item with
        | false =>
          have code : a.index 92=1 := by simp [p.mode,positive]
          let b := setI a 91 (a.index 63)
          have hop : Runs sc u move a b 4 := PortIndexDescend.rightRun blank one code
          have preserve (i : Nat) (no : i≠91) : b.index i=a.index i := by simp [b,setI,put,no]
          have keep (i : Nat) (lo : 100≤i) : b.index i=x.index i :=
            (preserve i (by omega)).trans (keepLarge i lo)
          have bp : b.index 91=rp := by simp [b,setI,put,rc]
          have btop : b.index 93=x.index 93 := (preserve 93 (by decide)).trans top
          have tr := en.trail.agrees en.hi (fun i lo _ => keep i lo)
          have stay : Entered cutoff k f r s b := ⟨en.hi,bp ▸ rightLive.transport (fun i lo _ => keep i lo),
            btop ▸ tr,(preserve _ (by decide)).trans q,(preserve _ (by decide)).trans blank,
            (preserve _ (by decide)).trans one,(preserve _ (by decide)).trans
              ((old _ (by decide)).trans en.answer),(preserve _ (by decide)).trans ((old _ (by decide)).trans en.tail)⟩
          obtain ⟨y,tail,done⟩ := ir stay
          have bvalues : b.value=x.value := p.val
          rw [predSame bvalues] at done
          have cmp : depth r ≤ max (depth l) (depth r) := Nat.le_max_right _ _
          refine ⟨y,(Runs.again choose (pa.seq hop) tail).mono ?_,?_⟩
          · change 16+4+2+(24*depth r+1)≤24*(max (depth l) (depth r)+1)+1
            omega
          · simp only [down,positive,Bool.false_eq_true,ite_false]
            exact ⟨done.cursor,done.result,done.remain,done.stack,by rw [done.count,btop],
              done.alloc.trans ((preserve _ (by decide)).trans (old _ (by decide))),
              done.floor.trans ((preserve _ (by decide)).trans (old _ (by decide))),
              fun i lo hi => (done.frame i lo (by rwa [btop])).trans (keep i lo),
              done.val.trans p.val,done.field.trans p.field,done.res.trans p.res⟩
        | true =>
          have code : a.index 92=0 := by simp [p.mode,positive]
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
          have pushed : Stack cutoff f b.index (⟨item,r⟩::s) (x.index 93+2) :=
            .push (en.trail.agrees en.hi keep) (rightLive.transport imm) low up
              ((imm item low up).trans tag) record right
          have save (i : Nat) (h1 : i≠91) (h2 : i≠93) (h3 : i<100) : b.index i=a.index i :=
            j.keep i h1 h2 (by omega) (by omega)
          have stay : Entered cutoff k f l (⟨item,r⟩::s) b := ⟨en.hi,bg ▸ leftLive.transport imm,
            bt ▸ pushed,(save _ (by decide) (by decide) (by decide)).trans q,
            (save _ (by decide) (by decide) (by decide)).trans blank,
            (save _ (by decide) (by decide) (by decide)).trans one,
            (save _ (by decide) (by decide) (by decide)).trans ((old _ (by decide)).trans en.answer),
            (save _ (by decide) (by decide) (by decide)).trans ((old _ (by decide)).trans en.tail)⟩
          obtain ⟨y,tail,done⟩ := il stay
          rw [predSame (j.val.trans p.val)] at done
          have cmp : depth l≤max (depth l) (depth r) := Nat.le_max_left _ _
          refine ⟨y,(Runs.again choose (pa.seq hop) tail).mono ?_,?_⟩
          · change 16+6+2+(24*depth l+1)≤24*(max (depth l) (depth r)+1)+1
            omega
          · simp only [down,positive,ite_true]
            refine ⟨done.cursor,done.result,done.remain,done.stack,?_,
              done.alloc.trans ((save _ (by decide) (by decide) (by decide)).trans (old _ (by decide))),
              done.floor.trans ((save _ (by decide) (by decide) (by decide)).trans (old _ (by decide))),
              fun i lo hi => (done.frame i lo (by omega)).trans (keep i lo hi),
              done.val.trans (j.val.trans p.val),done.field.trans (j.field.trans p.field),
              done.res.trans (j.res.trans p.res)⟩
            change y.index 93+2*s.length=x.index 93+2*(down (Pred x) l (⟨item,r⟩::s)).stack.length
            have c := done.count
            simp only [List.length_cons,Nat.mul_succ,bt] at c
            omega

theorem run {t : Tree Nat Nat} {cutoff k : Nat} {f : Nat → Nat}
    (en : Entered cutoff k f t [] x)
    (allocator : x.index 60=cutoff) (top : x.index 93=x.index 87)
    (room : cutoff+4*depth t≤x.index 87) :
    ∃ y, Runs sc u program x y (75*depth t+2) ∧
      (∃ shift≤4*depth t, y.index 60=cutoff+shift ∧
        Resident (cutoff+shift) f y.index (lower f (Pred x) t) (y.index 86)) ∧
      y.index 93=x.index 87 ∧
      (∀ i, 100≤i → i<cutoff → y.index i=x.index i) ∧
      y.value=x.value ∧ y.field=x.field ∧ y.result=x.result := by
  let ans := down (Pred x) t []
  obtain ⟨a,p,ar⟩ := walk (sc:=sc) (u:=u) en
  obtain ⟨_,output,v,stack⟩ := model f (Pred x) t []
  have keepLen : ans.stack.length≤depth t := by
    change (down (Pred x) t []).stack.length≤depth t
    simp only [List.length_nil,Nat.zero_add] at stack
    exact Nat.le_trans stack v
  have root : a.index 60=cutoff := ar.alloc.trans allocator
  have base : a.index 87=x.index 87 := ar.floor
  have q : a.index 93=x.index 87+2*ans.stack.length := by
    have := ar.count
    simp only [List.length_nil,Nat.mul_zero,Nat.add_zero] at this
    rw [this,top]
  obtain ⟨y,segment,tail,done,dst,res,frame,v₂,f₂,r₂⟩ := PortIndexUnwind.run (sc:=sc) (u:=u)
    en.hi (by omega : cutoff+4*ans.stack.length≤x.index 87) root base q ar.stack ar.remain
  refine ⟨y,(p.seq segment).mono (by omega),?_,done,?_,
    v₂.trans ar.val,f₂.trans ar.field,r₂.trans ar.res⟩
  · refine ⟨4*ans.stack.length,by omega,dst,?_⟩
    have eq : restore f ans.tail ans.stack=lower f (Pred x) t := by
      simpa [ans,PortIndexPath.restore] using output
    rw [←eq]
    exact tail
  · intro i hi lo
    exact (frame i hi (.inl lo)).trans (ar.frame i hi (by have := en.trail.room;omega))

#print axioms run
#print axioms read
#print axioms model
end PortIndexLower
