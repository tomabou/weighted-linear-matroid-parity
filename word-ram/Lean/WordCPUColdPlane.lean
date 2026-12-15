import WordGaugeOutputBoot
import WordWideTable

/-! A compile-time check for a Gram row that is disjoint from the actual
cold prelude. Linear register expressions are recognized even when the
register does not yet contain its usual constant. -/
namespace WordRAM.Native.ColdPlane
open Lean.Grind WordRAM Ordinary ParityCode
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

def lin : Expr→Option (Reg×Nat)
  | .zero => some (.labels,0)
  | .reg r => some (r,1)
  | .add x y =>
    match lin x,lin y with
    | some (r,k),some (s,l) =>
      if k=0 then some (s,l)
      else if l=0 then some (r,k)
      else if r=s then some (r,k+l) else none
    | _,_=>none
  | _ => none

variable {b f : Nat} {F : Type} [Lean.Grind.Field F] [DecidableEq F]
  {h v : Mem b} {ρ : Env b} {x : Expr} {e : Cmd} {j n : Nat} {z : Int}

theorem lin_correct (a : Eval h ρ x z n) {r : Reg} {k : Nat} (ok : lin x=some (r,k)) :
    z=(k:Int)*(ρ r).val := by
  induction x generalizing z n r k with
  | zero =>
    have i : (.labels,0)= (r,k) := Option.some.inj ok
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj i
    cases a; simp
  | reg s =>
    have i : (s,1)= (r,k) := Option.some.inj ok
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj i
    cases a; simp
  | add x y ix iy =>
    cases hx:lin x with
    | none => simp [lin,hx] at ok
    | some p =>
      cases hy:lin y with
      | none => simp [lin,hx,hy] at ok
      | some q =>
        rcases p with ⟨p,i⟩
        rcases q with ⟨q,j⟩
        cases a with
        | add ax ay _ =>
          rw [ix ax hx,iy ay hy]
          simp only [lin,hx,hy] at ok
          split at ok
          next h =>
            obtain ⟨rfl,rfl⟩:=Prod.mk.inj (Option.some.inj ok)
            simp [h]
          split at ok
          next h =>
            obtain ⟨rfl,rfl⟩:=Prod.mk.inj (Option.some.inj ok)
            simp [h]
          split at ok
          next e =>
            obtain ⟨rfl,rfl⟩:=Prod.mk.inj (Option.some.inj ok)
            rw [e,Int.natCast_add,Int.add_mul]
          next => contradiction
  | load | mul | quot | test | fold => contradiction

def excludes (target : Nat) (a : Expr) : Bool :=
  match lin a with
  | none=>false
  | some (_,k)=>decide (¬k∣target)

def disjoint (a d : Expr) : Bool :=
  excludes 8 a || excludes 4 d ||
    match lin a,lin d with
    | some (r,p),some (s,q)=>decide (r=s ∧ 8*q≠4*p)
    | _,_=>false

theorem excludes_at (a : excludes k x=true) (run : Eval h ρ x k n) : False := by
  cases e:lin x with
  | none => simp [excludes,e] at a
  | some p =>
    rcases p with ⟨r,d⟩
    have bad:=lin_correct run e
    have nat : d∣k := Int.ofNat_dvd.mp ⟨_,bad⟩
    simp [excludes,e,nat] at a

theorem disjoint_at {x y : Expr} (u : disjoint x y=true) (a : Eval h ρ x 8 n) (d : Eval h ρ y 4 j) :
    False := by
  rcases Bool.or_eq_true_iff.mp u with h|both
  · rcases Bool.or_eq_true_iff.mp h with h|h
    · exact excludes_at h a
    exact excludes_at h d
  cases ex:lin x with
  | none => simp [disjoint,ex] at both
  | some r =>
    cases ey:lin y with
    | none => simp [disjoint,ex,ey] at both
    | some s =>
      rcases r with ⟨p,i⟩
      rcases s with ⟨q,j⟩
      have ⟨eq,ne⟩ : p=q ∧ 8*j≠4*i := by simpa [ex,ey] using both
      have v:=lin_correct a ex
      have w:=lin_correct d ey
      rw [eq] at v
      apply ne
      have eq : (8:Int)*j=4*i := by
        conv_lhs => rw [v]
        conv_rhs => rw [w]
        ac_rfl
      omega

def cmd : Cmd→Bool
  | .store a x y _ _ => decide (a≠.gram) || disjoint x y
  | .both x y=>cmd x && cmd y
  | .loop _ _ x=>cmd x

def instruction : Code→Bool
  | .execute false c=>cmd c
  | _=>true

def Frame (h v : Mem b) := ∀i,get v .gram 8 4 i=get h .gram 8 4 i

theorem frame_exec (d : Exec h ρ e v n) (safe : cmd e=true) (room : Small b 8) : Frame h v := by
  have pr :=  @Exec.rec b
    (fun h _ e v _ _=>cmd e=true→Frame h v)
    (fun h _ _ e _ v _ _=>cmd e=true→Frame h v)
    (by
      intro h ρ a x y t z i j k p q r s val ex ey et ez hcmd l
      simp only [cmd,Bool.or_eq_true,decide_eq_true_eq] at hcmd
      have absent : ¬(Bank.gram=a ∧ (8:Nat)=i ∧ (4:Nat)=j) := by
        rintro ⟨rfl,rfl,rfl⟩
        rcases hcmd with h|h
        · exact h rfl
        exact disjoint_at h ex ey
      have bad : ¬(Bank.gram=a ∧ (8:Nat)=i ∧ (4:Nat)=j ∧ (idx b l).val=k) :=
        fun h=>absent ⟨h.1,h.2.1,h.2.2.1⟩
      simp [get,WordRAM.put,idx_eq room,idx_eq (room.down (by decide : 4≤8)),bad])
    (by
      intro h ρ c d u v p q ec ed ih₁ ih₂ both i
      have l:=Bool.and_eq_true_iff.mp both
      exact (ih₂ l.2 i).trans (ih₁ l.1 i))
    (by intro h ρ en body i k p q v cnt go ih good;exact ih good)
    (by intro h ρ i e good j;rfl)
    (by intro h ρ i e k p q u v prior hk run ih₁ ih₂ good j;exact (ih₂ good j).trans (ih₁ good j))
  exact pr d safe

variable {C : Codec F f} {I : InputROM b f} {σ : State b f} {H : File b}
  {s t : Machine b f} {op : Code} {prog : List Code}

theorem step (p : Do C I σ H op (.step s) n) (safe : instruction op=true) (room : Small b 8) :
    Frame H.main s.file.main := by
  generalize e : Out.step s = o at p
  cases p with
  | core op =>
    unfold lift at e
    split at e <;> cases e
    exact fun _=>rfl
  | capture | lit | weight | compute =>
    cases e
    exact fun _=>rfl
  | execute run =>
    cases e
    rename_i lane c mem q
    cases lane
    · exact frame_exec run safe room
    exact fun _=>rfl
  | prepare b v =>
    cases e
    exact fun i=>stage_data _ _ _ (.inl rfl) 8 4 i
  | branch =>
    cases e
    exact fun _=>rfl

theorem run_frame (a : Run C I prog s (.step t) n)
    (safe : prog.all instruction=true) (room : Small b 8) : Frame s.file.main t.file.main := by
  have opcode (x : Machine b f) : instruction (fetch prog x.cpu)=true := by
    unfold fetch List.getD
    cases e:prog[x.cpu.pc.val]? with
    | none => rfl
    | some c =>
      have p: c∈prog:=List.mem_of_getElem? e
      exact List.all_eq_true.mp safe _ p
  generalize e : Out.step t = o at a
  induction a with
  | one p =>
    cases e
    exact step p (opcode _) room
  | more p q ih =>
    have h:=step p (opcode _) room
    exact fun i=>(ih e i).trans (h i)

theorem coldTable (a : Run C I prog (cold C I) (.step t) n)
    (safe : prog.all instruction=true) (room : Small b 8) :
    Low32.Chrono.Relay.Table t.file.main := by
  intro i hi
  rw [run_frame a safe room i]
  change 0≤(word b 0).val
  rw [decode fits_zero]

theorem tick_append (a : Tick C I prog s (.step t) n) (back : List Code) :
    Tick C I (prog++back) s (.step t) n := by
  have pc : s.cpu.pc.val<prog.length := by
    by_contra! h
    have fetchBad : fetch prog s.cpu=.ordinary .abort := by
      simp [fetch,List.getD,List.getElem?_eq_none h]
    unfold Tick at a
    rw [fetchBad] at a
    cases a
  have op : fetch (prog++back) s.cpu=fetch prog s.cpu := by
    simp only [fetch,List.getD,List.getElem?_append_left pc]
  unfold Tick
  rw [op]
  exact a

theorem run_append (a : Run C I prog s (.step t) n) (back : List Code) :
    Run C I (prog++back) s (.step t) n := by
  generalize eq : Out.step t = o at a
  induction a with
  | one p => cases eq;exact .one (tick_append p back)
  | more p _ ih => exact .more (tick_append p back) (ih eq)

#print axioms run_append
#print axioms run_frame
#print axioms coldTable
#print axioms frame_exec
end WordRAM.Native.ColdPlane
