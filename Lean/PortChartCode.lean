import PortChartFormula

/-! Relocatable blocks of original ParityCode instructions, interpreted directly as live machine segments for all prefixes and suffixes. No new operation is added to the target language. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P} {i j k l r c a b : Nat}


structure Cmd where
  size : Nat
  emit : Nat → Program
  length : ∀ pc, (emit pc).length = size

def skip : Cmd := ⟨0,fun _ => [],fun _ => rfl⟩
def one (a : Inst) : Cmd := ⟨1,fun _ => [a],fun _ => rfl⟩

def seq (l r : Cmd) : Cmd where
  size := l.size+r.size
  emit p := l.emit p ++ r.emit (p+l.size)
  length p := by rw [List.length_append,l.length,r.length]

infixr:62 " ;;ₚ " => seq

inductive Check where
  | le (a b : Nat)
  | cost (a b : Adr)
  | zero (a : Adr)

def Check.op : Check → Nat → Inst
  | .le a b, z => .le (.reg a) (.reg b) z
  | .cost a b, z => .leW a b z
  | .zero a, z => .iszero a z

def test (x : Ctrl F P) : Check → Prop
  | .le a b => x.index a ≤ x.index b
  | .cost a b => x.value (a.atReg x.index) ≤ x.value (b.atReg x.index)
  | .zero a => x.field (a.atReg x.index) = 0

instance (x : Ctrl F P) (d : Check) : Decidable (test x d) := by
  cases d <;> unfold test <;> infer_instance

def fork (d : Check) (yes no : Cmd) : Cmd where
  size := 1+no.size+1+yes.size
  emit p := [d.op (p+1+no.size+1)] ++ no.emit (p+1) ++
    [.jump (p+(1+no.size+1+yes.size))] ++ yes.emit (p+1+no.size+1)
  length p := by simp only [List.length_append,List.length_cons,List.length_nil,no.length,yes.length]

def loop (d : Check) (body : Cmd) : Cmd where
  size := 1+body.size+1
  emit p := [d.op (p+(1+body.size+1))] ++ body.emit (p+1) ++ [.jump p]
  length p := by simp only [List.length_append,List.length_cons,List.length_nil,body.length]

def Runs (sc : Scalars P) (u : Input F P) (c : Cmd) (x y : Ctrl F P) (t : Nat) : Prop :=
  ∀ front back : Program, ∃ n ≤ t,
    Segment (code (front ++ c.emit front.length ++ back) sc u)
      (jump x front.length) (jump y (front.length+c.size)) n

variable {d : Check} {t t' : Nat} {l r : Cmd}

theorem Runs.mono (h : Runs sc u l x y t) (b : t ≤ t') : Runs sc u l x y t' := by
  intro front back
  obtain ⟨n,hn,s⟩ := h front back
  exact ⟨n,Nat.le_trans hn b,s⟩

theorem Runs.skip (sc : Scalars P) (u : Input F P) (x : Ctrl F P) : Runs sc u PortChart.skip x x 0 :=
  fun _ _ => ⟨0,Nat.le_refl _,.stay _⟩

theorem Runs.seq (h : Runs sc u l x y t) (g : Runs sc u r y z t') :
    Runs sc u (l ;;ₚ r) x z (t+t') := by
  intro front back
  obtain ⟨n,b,p⟩ := h front (r.emit (front.length+l.size) ++ back)
  obtain ⟨m,c,q⟩ := g (front ++ l.emit front.length) back
  simp only [List.length_append,l.length,List.append_assoc,Nat.add_assoc] at p q
  simp only [PortChart.seq,List.append_assoc]
  exact ⟨_,by omega,join p q⟩

theorem takeOp (sc : Scalars P) (u : Input F P) (x : Ctrl F P) (front back : Program) (a : Inst) :
    code (front++a::back) sc u (jump x front.length) = decode sc u (jump x front.length) a := by
  rw [code]
  change decode sc u _ ((front++a::back).getD front.length .abort) = _
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self];rfl

theorem Runs.op (a : Inst) (h : ∀ pc, decode sc u (jump x pc) a = .step (jump y (pc+1))) :
    Runs sc u (one a) x y 1 := by
  intro front back
  simp only [one,List.append_assoc,List.cons_append,List.nil_append]
  exact ⟨1,Nat.le_refl _,.go ((takeOp sc u x _ _ _).trans (h _)) (.stay _)⟩

theorem jumpTo (sc : Scalars P) (u : Input F P) (x : Ctrl F P) (front back : Program) (pc : Nat) :
    code (front ++ Inst.jump pc :: back) sc u (jump x front.length) = .step (jump x pc) := by
  rw [takeOp];rfl

theorem branchT (sc : Scalars P) (u : Input F P) (h : test x d) (front back : Program) (pc : Nat) :
    code (front ++ d.op pc :: back) sc u (jump x front.length) = .step (jump x pc) := by
  rw [takeOp]
  cases d with
  | le a b =>
    change Op.step (if x.index a ≤ x.index b then jump x pc else jump x (front.length+1)) = _
    rw [ite_eq_left (show x.index a ≤ x.index b from h)]
  | cost a b =>
    change Op.step (if x.value (a.atReg x.index) ≤ x.value (b.atReg x.index) then jump x pc else jump x (front.length+1)) = _
    rw [ite_eq_left (show x.value (a.atReg x.index) ≤ x.value (b.atReg x.index) from h)]
  | zero a =>
    change Op.step (if x.field (a.atReg x.index)=0 then jump x pc else jump x (front.length+1)) = _
    rw [ite_eq_left (show x.field (a.atReg x.index)=0 from h)]

theorem branchF (sc : Scalars P) (u : Input F P) (h : ¬test x d) (front back : Program) (pc : Nat) :
    code (front ++ d.op pc :: back) sc u (jump x front.length) = .step (jump x (front.length+1)) := by
  rw [takeOp]
  cases d with
  | le a b =>
    change Op.step (if x.index a ≤ x.index b then jump x pc else jump x (front.length+1)) = _
    rw [ite_eq_right (show ¬ (x.index a ≤ x.index b) from h)]
  | cost a b =>
    change Op.step (if x.value (a.atReg x.index) ≤ x.value (b.atReg x.index) then jump x pc else jump x (front.length+1)) = _
    rw [ite_eq_right (show ¬ (x.value (a.atReg x.index) ≤ x.value (b.atReg x.index)) from h)]
  | zero a =>
    change Op.step (if x.field (a.atReg x.index)=0 then jump x pc else jump x (front.length+1)) = _
    rw [ite_eq_right (show ¬ (x.field (a.atReg x.index)=0) from h)]

theorem Runs.yes (h : test x d) (g : Runs sc u l x y t) (r : Cmd) :
    Runs sc u (fork d l r) x y (t+1) := by
  intro a b
  let st := a.length+1+r.size+1
  let en := a.length+(1+r.size+1+l.size)
  let fr := a ++ [d.op st] ++ r.emit (a.length+1) ++ [Inst.jump en]
  obtain ⟨n,hn,p⟩ := g fr b
  have e := branchT sc u h a (r.emit (a.length+1) ++ Inst.jump en :: (l.emit st ++ b)) st
  simp only [fr,List.length_append,List.length_cons,List.length_nil,r.length,List.append_assoc,
    List.cons_append,List.nil_append,st,en,fork,Nat.zero_add,Nat.add_comm,Nat.add_left_comm] at p e ⊢
  exact ⟨_,by omega,.go e p⟩

theorem Runs.no (h : ¬test x d) (g : Runs sc u r x y t) (l : Cmd) :
    Runs sc u (fork d l r) x y (t+2) := by
  intro a b
  let st := a.length+1+r.size+1
  let en := a.length+(1+r.size+1+l.size)
  let fr := a ++ [d.op st]
  obtain ⟨n,hn,p⟩ := g fr (Inst.jump en :: (l.emit st ++ b))
  have e := branchF sc u h a (r.emit (a.length+1) ++ Inst.jump en :: (l.emit st ++ b)) st
  have j := jumpTo sc u y (fr ++ r.emit (a.length+1)) (l.emit st ++ b) en
  simp only [fr,List.length_append,List.length_cons,List.length_nil,r.length,List.append_assoc,
    List.cons_append,List.nil_append,st,en,fork,Nat.zero_add,Nat.add_comm,Nat.add_left_comm] at p e j ⊢
  exact ⟨_,by omega,.go e (join p (.go j (.stay _)))⟩

theorem Runs.stop (sc : Scalars P) (u : Input F P) (h : test x d) (l : Cmd) :
    Runs sc u (loop d l) x x 1 := by
  intro a b
  simp only [loop,List.append_assoc,List.cons_append,List.nil_append]
  exact ⟨1,Nat.le_refl _,.go (branchT sc u h a _ _) (.stay _)⟩

theorem Runs.again (h : ¬test x d) (g : Runs sc u l x y t) (k : Runs sc u (loop d l) y z t') :
    Runs sc u (loop d l) x z (t+2+t') := by
  intro a b
  let st := a.length+(1+l.size+1)
  let fr := a ++ [d.op st]
  have e := branchF sc u h a (l.emit (a.length+1) ++ Inst.jump a.length :: b) st
  obtain ⟨n,hn,p⟩ := g fr (Inst.jump a.length :: b)
  have j := jumpTo sc u y (fr ++ l.emit (a.length+1)) b a.length
  obtain ⟨m,hm,q⟩ := k a b
  simp only [fr,List.length_append,List.length_cons,List.length_nil,l.length,List.append_assoc,
    List.cons_append,List.nil_append,st,loop,Nat.zero_add,Nat.add_comm,Nat.add_left_comm] at p e j q ⊢
  exact ⟨_,by omega,.go e (join p (.go j q))⟩

end PortChart

