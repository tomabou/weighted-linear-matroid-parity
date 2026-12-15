import WordGaugeBoot
namespace WordRAM.Native.Pane.Boot
open Ordinary Probe ParityCode Lean.Grind ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span nonbasis)
open WordRelative.Source WordOrbit.Packed WordOrbit.Address
open RollCode (Tape)
open PortBill (physical)
open PortPivot PortEvent SinglePortStart
open ParityPriceDigits (count)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7400
variable {F P : Type} [Field F] [DecidableEq F]
  {u : Input F P} {x y : Sheet F P} {T : TensorBlocks.Table}
  {b D N n t i j z k p m l h c a q r : Nat} {d : Bid} {X Y Z : Tape F}
  {S : FiveStore.Store F}

open StencilCode
open RollCode (setI)
variable {xs ys : Entries} {v e o w : Nat}

variable {f : Nat→Nat}
theorem fitsAt.tail (h : fitsAt N j ((i,v)::xs)) : fitsAt N (j+1) xs := by
  have l:=h.1
  rw [List.length_cons] at l
  exact ⟨by omega,fun p m=>h.2 _ (List.mem_cons_of_mem _ m)⟩

theorem fill_same (ft : fitsAt N j xs)
    (good : ∀k,j≤k→k<N→∀p∈xs,q≠address D N p.1 ∧ q≠address D N p.1+1 ∧ q≠Pane.order D N k) :
    fill D N f j xs q=f q := by
  induction xs generalizing f j with
  | nil=>rfl
  | cons p xs ih=>
    obtain ⟨i,v⟩:=p
    have l:=ft.1;rw [List.length_cons] at l
    obtain ⟨a,b,c⟩:=good j (by omega) (by omega) _ (List.mem_cons_self ..)
    rw [fill,ih ft.tail (fun k h t p m=>good k (by omega) t p (List.mem_cons_of_mem _ m))]
    change q≠address D N i at a
    change q≠address D N i+1 at b
    simp [putAt,a,b,c]

theorem fill_pres (ft : fitsAt N j xs) (lt : i<N) :
    fill D N f j xs (Pane.key D N i)=f (Pane.key D N i) ∧
    fill D N f j xs (address D N i+2)=f (address D N i+2) := by
  constructor <;> apply fill_same ft <;> intro k h t p m <;> have := ft.2 p m <;>
    simp only [Pane.key,address,Pane.order] <;> omega

theorem fill_addr (ft : fitsAt N j xs) (nd : (xs.map Prod.fst).Nodup) (mem : (i,v)∈xs) :
    fill D N f j xs (address D N i)=i/2 ∧ fill D N f j xs (address D N i+1)=v := by
  induction xs generalizing j f with
  | nil=>contradiction
  | cons p xs ih=>
    obtain ⟨k,o⟩:=p
    rw [List.map_cons,List.nodup_cons] at nd
    rw [fill]
    rcases List.mem_cons.mp mem with r|r
    · cases r
      have li:=ft.2 _ (List.mem_cons_self ..)
      change i<N at li
      have eq (v' : Nat) (le : v'≤1) :
          fill D N (putAt D N j i v f) (j+1) xs (address D N i+v')=
            putAt D N j i v f (address D N i+v') := by
        apply fill_same ft.tail
        intro a l h q m
        have b:=ft.tail.2 q m
        have ne : i≠q.1 := fun e=>nd.1 (List.mem_map.mpr ⟨q,m,e.symm⟩)
        unfold address Pane.order;omega
      rw [eq 1 (by decide)]
      have e:=eq 0 (by decide)
      simp only [Nat.add_zero] at e
      rw [e];simp [putAt]
    exact ih ft.tail nd.2 r

theorem fill_tab (ft : fitsAt N j xs) (atK : (xs.map Prod.fst)[k]?=some i) :
    fill D N f j xs (Pane.order D N (j+k))=address D N i := by
  induction xs generalizing j f k with
  | nil=>simp at atK
  | cons p xs ih=>
    obtain ⟨a,v⟩:=p
    rw [List.map_cons] at atK
    rw [fill]
    cases k with
    | zero=>
      cases Option.some.inj atK
      have e:=ft.2 _ (List.mem_cons_self ..)
      change a<N at e
      rw [fill_same ft.tail]
      · unfold putAt Pane.order address;grind
      intro k l h p m
      have :=ft.tail.2 p m
      unfold Pane.order address;omega
    | succ k=>
      rw [show j+(k+1)=j+1+k by omega]
      exact ih ft.tail atK

#print axioms fill_addr
#print axioms fill_tab
end WordRAM.Native.Pane.Boot
