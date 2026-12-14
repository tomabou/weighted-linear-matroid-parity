import PortZeroLoad

/-! Physical ordered lookup to a unique sender height. A miss excludes
*all* senders of that height in the chosen bank, including keys skipped
by the path down the immutable tree. -/
namespace PortZero
open Lean.Grind ParityCode ParityMachine
open PortChart hiding key read
open PortChart.PriceBank (regs ptrs lex read)
open ParityPrice (Lex)
open FiveScanIndex (Tree items depth)
open PortIndexPhysical (Resident)
open PortDeadlineMerge (key)
open PortIndexThreshold (limit)
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
variable {F P : Type} {x y z : Ctrl F P} {i j k n m r : Nat}
  {t l q : Tree Nat Nat} {b : Nat→Nat}

def Exact (f : Nat→Lex P) (bound : Lex P) (t : Tree Nat Nat) (r : Nat) :=
  (r=0 ∧ ∀ i∈items t, f i≠bound) ∨ (100≤r ∧ r∈items t ∧ f r=bound)

variable [IntModule P] [LE P] [Std.IsLinearOrder P] {f : Nat→Lex P} {bound : Lex P}
    {tag : Option Nat}

def Ordered (f : Nat→Lex P) (t : Tree Nat Nat) :=
  (items t).Pairwise (fun i j=>f i≤f j)

omit [IntModule P] in
theorem Exact.left (h : Exact f bound l r) (sorted : Ordered f (.node tag l i q))
    (gt : ¬ f i≤bound) : Exact f bound (.node tag l i q) r := by
  rcases h with ⟨eq,miss⟩|⟨lo,p,e⟩
  · refine .inl ⟨eq,?_⟩
    intro j a key
    rcases List.mem_append.mp a with mem|mem
    · exact miss j mem key
    rcases List.mem_cons.mp mem with eq|p
    · rw [eq] at key
      exact gt (by rw [key]; exact Std.le_refl _)
    have later := (List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1 j p
    exact gt (by rw [←key];exact later)
  exact .inr ⟨lo,List.mem_append_left _ p,e⟩

omit [IntModule P] in
theorem Exact.right (h : Exact f bound q r) (sorted : Ordered f (.node tag l i q))
    (lt : ¬bound≤f i) : Exact f bound (.node tag l i q) r := by
  rcases h with ⟨eq,miss⟩|⟨lo,p,e⟩
  · refine .inl ⟨eq,?_⟩
    intro j a key
    rcases List.mem_append.mp a with mem|mem
    · have before := (List.pairwise_append.mp sorted).2.2 j mem i List.mem_cons_self
      exact lt (by rw [←key];exact before)
    rcases List.mem_cons.mp mem with eq|p
    · rw [eq] at key
      exact lt (by rw [key]; exact Std.le_refl _)
    exact miss j p key
  exact .inr ⟨lo,List.mem_append_right _ (List.mem_cons_of_mem _ p),e⟩

variable [Field F] [DecidableEq F] [DecidableLE P] {sc : Scalars P} {u : Input F P}

theorem seek (tree : Resident n b x.index t r) (pos : x.index 91=r)
    (zero : x.index 90=0) (init : x.index 92=0)
    (target : limit x=bound) (auth : ∀ i∈items t,key x i=f i)
    (sorted : Ordered f t) :
    ∃ y, Runs sc u search x y (25*depth t+1) ∧
      Frame x y ∧ Exact f bound t (y.index 92) := by
  induction t generalizing x r with
  | nil =>
    cases tree
    have stop : test x (.le 91 90) := by simp [test,pos]
    exact ⟨x,Runs.stop sc u stop body,.refl _,.inl ⟨init,fun _ m=>False.elim (List.not_mem_nil m)⟩⟩
  | node tag l i q il ir =>
    cases tree with
    | @node _ _ _ _ _ lp rp lo _ hi _ _ al ai ar _ left right =>
      obtain ⟨a,c,g,sel⟩ := one (sc:=sc) (u:=u) (i:=i) (x:=x)
        (by rwa [pos]) (by rwa [pos]) hi init
      have loopOn : ¬test x (.le 91 90) := by rw [test,pos,zero];omega
      have size : depth (.node tag l i q) = max (depth l) (depth q)+1 := rfl
      have ay : ∀ j∈items (.node tag l i q),key a j=f j := by
        intro j p
        have e : key a j=key x j := by unfold key;rw [g.val]
        rw [e];exact auth j p
      have price : limit a=bound := by unfold limit at *;rw [g.val];exact target
      have stay := g.test.trans zero
      rw [pos,al,ar,target,auth i (List.mem_append_right _ List.mem_cons_self)] at sel
      by_cases low : f i≤bound
      · by_cases high : bound≤f i
        · simp only [choice,low,high,↓reduceIte,Prod.mk.injEq] at sel
          have stop : test a (.le 91 90) := by rw [test,sel.1];exact Nat.zero_le _
          refine ⟨a,(Runs.again loopOn c (Runs.stop sc u stop body)).mono ?_,g,?_⟩
          · rw [size];omega
          rw [sel.2]
          exact .inr ⟨hi,List.mem_append_right _ List.mem_cons_self,Std.le_antisymm low high⟩
        simp only [choice,low,high,↓reduceIte,Prod.mk.injEq] at sel
        obtain ⟨z,h,fz,ok⟩ := ir (g.stable right) sel.1 stay sel.2 price
          (fun j p=>ay j (List.mem_append_right _ (List.mem_cons_of_mem _ p)))
          (List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).2
        exact ⟨z,(Runs.again loopOn c h).mono (by rw [size];omega),g.trans fz,ok.right sorted high⟩
      simp only [choice,low,↓reduceIte,Prod.mk.injEq] at sel
      obtain ⟨z,h,fz,ok⟩ := il (g.stable left) sel.1 stay sel.2 price
        (fun j p=>ay j (List.mem_append_left _ p)) (List.pairwise_append.mp sorted).1
      exact ⟨z,(Runs.again loopOn c h).mono (by rw [size];omega),g.trans fz,ok.left sorted low⟩

#print axioms seek
end PortZero
