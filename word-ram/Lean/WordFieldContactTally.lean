import WordFieldContactFlagBank
import WordGaugeClass

/-! Per-cut orientation counts on the actual old contact flags.
Only two scratch words are written; the old membership and cut planes
are never changed by this program. -/
namespace WordRAM.FieldCPU.ContactSeed.Tally
open WordRAM Native
open WordRAM.Native.Low32 (Const)
open WordWide (lit)
open FlagBank (bit Signed)
set_option maxHeartbeats 1000000
set_option maxRecDepth 9500

def total (S : Nat→Bool) (L : List Nat) : Nat → Nat
  | 0 => 0
  | i+1 => total S L i+ (if i∈L ∧ S i=true then 1 else 0)

theorem totalBound (S : Nat→Bool) (L : List Nat) (n : Nat) : total S L n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih => unfold total;split <;> omega

def cutBit := Expr.load .gram (lit 7) (.reg .ti) (.add (.reg .inner) (.reg .labels))
def pathBit (col : Bool) := Expr.load .gram (lit 31) (if col then .reg .labels else .zero) (.reg .inner)
def tallyRow (col : Bool) := if col then 5 else 4
def sumBit (col : Bool) := Expr.load .gram (lit 31) (lit (tallyRow col)) .zero
def setSum (col : Bool) (v : Expr) := Cmd.store .gram (lit 31) (lit (tallyRow col)) .zero v
def reset := Cmd.both (setSum false .zero) (setSum true .zero)
def addSum (col : Bool) := setSum col (.add (sumBit col) (.mul cutBit (pathBit col)))
def visit := Cmd.both (addSum false) (addSum true)
def cmd := Cmd.both reset (.loop .inner (.reg .terms) visit)

def Keeps (h g : Mem b) : Prop :=
  ∀ a (x y z : Ix b), (a ≠ .gram ∨ x.val ≠ 31 ∨ (y.val ≠ 4 ∧ y.val ≠ 5) ∨ z.val ≠ 0) →
    g a x y z=h a x y z

theorem Keeps.refl (h : Mem b) : Keeps h h := fun _ _ _ _ _=>rfl
theorem Keeps.trans {h g z : Mem b} (a : Keeps h g) (c : Keeps g z) : Keeps h z :=
  fun j x y t n=>(c j x y t n).trans (a j x y t n)

theorem putKeeps (h : Mem b) (col : Bool) (v : Int) : Keeps h (put h .gram 31 (tallyRow col) 0 v) := by
  intro j x y z p
  cases col <;> simp only [tallyRow,Bool.false_eq_true,ite_false,ite_true] <;> unfold put
  all_goals rw [ite_eq_right (by grind)]

theorem Keeps.get {h g : Mem b} (p : Keeps h g) {a : Bank} {x y z : Nat}
    (sx : Small b x) (sy : Small b y) (sz : Small b z)
    (sep : a≠.gram ∨ x≠31 ∨ (y≠4 ∧ y≠5) ∨ z≠0) :
    WordRAM.get g a x y z=WordRAM.get h a x y z := by
  apply congrArg (fun z : Word b=>z.val) (p _ _ _ _ _)
  rwa [idx_eq sx,idx_eq sy,idx_eq sz]

theorem bitMul (S : Nat→Bool) (L : List Nat) (i : Nat) :
    bit (S i)*bit (decide (i∈L))=(if i∈L ∧ S i=true then (1:Int) else 0) := by
  by_cases m:i∈L <;> cases s:S i <;> simp [bit,m]

variable {b N i k : Nat} {H h g : Mem b} {ρ : Env b} {S : Nat→Bool} {L R : List Nat}

theorem writeOne (cfg : Const ρ) (len : atReg ρ .terms N) (key : atReg ρ .ti k)
    (pos : atReg ρ .inner i) (lt : i<N) (col : Bool)
    (cut : get h .gram 7 k (i+1)=bit (S i))
    (path : get h .gram 31 (if col then 1 else 0) i=bit (decide (i∈L)))
    (acc : get h .gram 31 (tallyRow col) 0 = total S L i) :
    ∃ g,Exec h ρ (addSum col) g (if col then 240 else 236) ∧ Keeps h g ∧
      get g .gram 31 (tallyRow col) 0=total S L (i+1) ∧
      get g .gram 31 (tallyRow (!col)) 0=get h .gram 31 (tallyRow (!col)) 0 := by
  let v:=(total S L (i+1):Int)
  let g:=put h .gram 31 (tallyRow col) 0 v
  have f : Fits b v := nat_fits (len.small.down ((totalBound S L (i+1)).trans (by omega)))
  have gnow : get g .gram 31 (tallyRow col) 0=v := by
    rw [show g=put h .gram 31 (tallyRow col) 0 v from rfl,
      read_put _ _ _ (cfg.space.down (by decide)) (cfg.space.down (by cases col <;> decide)) small_zero _ _ _ f]
    simp
  have gother : get g .gram 31 (tallyRow (!col)) 0=get h .gram 31 (tallyRow (!col)) 0 := by
    rw [show g=put h .gram 31 (tallyRow col) 0 v from rfl,
      read_put _ _ _ (cfg.space.down (by decide)) (cfg.space.down (by cases col <;> decide)) small_zero _ _ _ f]
    cases col <;> rfl
  have indir := Eval.add (var_read (h:=h) pos) (var_read cfg.one)
    (show Fits b ((i:Int)+1) from by
      have q := nat_fits (len.small.down (show i+1≤N by omega));exact_mod_cast q)
  have ec := Eval.load (a:=.gram) (cfg.literal (h:=h) 7 (by decide)) (var_read key) indir
  rw [cut] at ec
  have keep : Keeps h g := putKeeps _ _ _
  refine ⟨g,?_,keep,gnow,gother⟩
  cases col
  · have ep := Eval.load (a:=.gram) (cfg.literal (h:=h) 31 (by decide)) zero_read (var_read pos)
    change get h .gram 31 0 i=_ at path
    rw [path] at ep
    have ea := Eval.load (a:=.gram) (cfg.literal (h:=h) 31 (by decide)) (cfg.literal 4 (by decide)) zero_read
    change get h .gram 31 4 0=_ at acc
    rw [acc] at ea
    have z : (total S L i:Int)+bit (S i)*bit (decide (i∈L)) = v := by
      rw [bitMul]
      change (total S L i:Int)+(if i∈L ∧ S i=true then (1:Int) else 0)=
        ((total S L i+(if i∈L ∧ S i=true then 1 else 0):Nat):Int)
      rw [Int.natCast_add]
      split <;> rfl
    have prod : Fits b (bit (S i)*bit (decide (i∈L))) := cfg.fits (by rw [bitMul];split <;> omega)
    have add := Eval.add ea (Eval.mul ec ep prod) (z.symm ▸ f)
    rw [z] at add
    exact .store (cfg.literal 31 (by decide)) (cfg.literal 4 (by decide)) zero_read add
  · have ep := Eval.load (a:=.gram) (cfg.literal (h:=h) 31 (by decide)) (var_read cfg.one) (var_read pos)
    change get h .gram 31 1 i=_ at path
    rw [path] at ep
    have ea := Eval.load (a:=.gram) (cfg.literal (h:=h) 31 (by decide)) (cfg.literal 5 (by decide)) zero_read
    change get h .gram 31 5 0=_ at acc
    rw [acc] at ea
    have z : (total S L i:Int)+bit (S i)*bit (decide (i∈L)) = v := by
      rw [bitMul]
      change (total S L i:Int)+(if i∈L ∧ S i=true then (1:Int) else 0)=
        ((total S L i+(if i∈L ∧ S i=true then 1 else 0):Nat):Int)
      rw [Int.natCast_add]
      split <;> rfl
    have prod : Fits b (bit (S i)*bit (decide (i∈L))) := cfg.fits (by rw [bitMul];split <;> omega)
    have add := Eval.add ea (Eval.mul ec ep prod) (z.symm ▸ f)
    rw [z] at add
    exact .store (cfg.literal 31 (by decide)) (cfg.literal 5 (by decide)) zero_read add

theorem counts (S : Nat→Bool) (L : List Nat) (n : Nat)
    (nd : L.Nodup) (cap : ∀j∈L,j<n) : total S L n=(L.filter S).length := by
  have interval (j : Nat) :
      total S L j=((List.range j).filter (fun i=>decide (i∈L ∧ S i=true))).length := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [total,List.range_succ,List.filter_append,List.length_append,ih]
      by_cases a:j∈L ∧ S j=true <;> simp [a]
  rw [interval]
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup ((List.nodup_range).filter _) (nd.filter _)).mpr
  intro j
  simp only [List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨fun e=>e.2,fun e=>⟨cap _ e.1,e⟩⟩

theorem initRun (cfg : Const ρ) :
    ∃ g,Exec h ρ reset g 152 ∧ Keeps h g ∧
      get g .gram 31 4 0=0 ∧ get g .gram 31 5 0=0 := by
  let a := put h .gram 31 4 0 0
  let z := put a .gram 31 5 0 0
  have a' : Exec h ρ (setSum false .zero) a 75 :=
    .store (cfg.literal 31 (by decide)) (cfg.literal 4 (by decide)) zero_read zero_read
  have z' : Exec a ρ (setSum true .zero) z 77 :=
    .store (cfg.literal 31 (by decide)) (cfg.literal 5 (by decide)) zero_read zero_read
  have x := cfg.space.down (show 31≤66 by decide)
  have y₄ := cfg.space.down (show 4≤66 by decide)
  have y₅ := cfg.space.down (show 5≤66 by decide)
  have zz : Fits b 0 := cfg.fits (by decide)
  refine ⟨z,?_,(putKeeps h false 0).trans (putKeeps a true 0),?_,?_⟩
  · exact .both a' z'
  · unfold z a
    rw [read_put _ _ _ x y₄ small_zero _ _ _ zz,
      ite_eq_right (by decide),read_put _ _ _ x y₄ small_zero _ _ _ zz,ite_eq_left (by decide)]
  · unfold z
    rw [read_put _ _ _ x y₅ small_zero _ _ _ zz,ite_eq_left (by decide)]

theorem tally (cfg : Const ρ) (len : atReg ρ .terms N) (key : atReg ρ .ti k)
    (zones : ∀j<N, get h .gram 7 k (j+1)=bit (S j)) (sides : ∀j<N,Signed h L R j) :
    ∃ g, Exec h ρ cmd g (156+N*479) ∧ Keeps h g ∧
      get g .gram 31 4 0=total S L N ∧ get g .gram 31 5 0=total S R N := by
  obtain ⟨g,resetRun,resetKeep,rx,ry⟩:=initRun (h:=h) cfg
  have xs := cfg.space.down (show 31≤66 by decide)
  have ys := cfg.space.down (show 1≤66 by decide)
  obtain ⟨f,visitRun,kept,tx,ty⟩:=GaugeClass.loop (c:=476) (i:=.inner) (body:=visit)
    (h:=g) len
    (fun i f=>Keeps h f ∧ get f .gram 31 4 0=(total S L i:Int) ∧ get f .gram 31 5 0=(total S R i:Int))
    ⟨resetKeep,rx,ry⟩ (by
     rintro j hj q ⟨fr,accL,accR⟩
     have sj:=len.small.down (show j≤N by omega)
     have sk:=len.small.down hj
     have one:atReg (bind ρ .inner j) .inner j := one_bound sj
     have c₁:Const (bind ρ .inner j):=⟨cfg.one,cfg.neg,cfg.space⟩
     have tag:atReg (bind ρ .inner j) .ti k := key
     have dim:atReg (bind ρ .inner j) .terms N := len
     have zone : get q .gram 7 k (j+1)=bit (S j) :=
       (fr.get (cfg.space.down (by decide)) key.small sk (.inr (.inl (by decide)))).trans (zones _ hj)
     have row : get q .gram 31 0 j=bit (decide (j∈L)) :=
       (fr.get xs small_zero sj (.inr (.inr (.inl (by decide))))).trans (sides _ hj).1
     have col : get q .gram 31 1 j=bit (decide (j∈R)) :=
       (fr.get xs ys sj (.inr (.inr (.inl (by decide))))).trans (sides _ hj).2
     obtain ⟨a,e,ka,doneL,oldR⟩:=writeOne c₁ dim tag one hj false zone row accL
     have zone' := (ka.get (cfg.space.down (show 7≤66 by decide)) key.small sk (.inr (.inl (by decide)))).trans zone
     have col' : get a .gram 31 1 j=bit (decide (j∈R)) := (ka.get xs ys sj (.inr (.inr (.inl (by decide))))).trans col
     obtain ⟨z,d,kz,doneR,remain⟩:=writeOne c₁ dim tag one hj true zone' col' (oldR.trans accR)
     exact ⟨z,.both e d,fr.trans (ka.trans kz),remain.trans doneL,doneR⟩)
  refine ⟨f,?_,kept,tx,ty⟩
  rw [show 156+N*479=152+(4+N*(476+3)) by omega]
  exact .both resetRun visitRun

#print axioms tally
#print axioms counts
#print axioms writeOne
end WordRAM.FieldCPU.ContactSeed.Tally
