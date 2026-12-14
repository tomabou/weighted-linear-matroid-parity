import PortLaneMode

/-! One persistent word encodes the two independent lane bits:
deadline speed and whether the sender is the matrix row. The hot
matrix query can read its direction without scanning the roster. -/
namespace PortLaneTag
open Lean.Grind PortChart ParityCode ParityMachine
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

def word (direct row : Bool) := direct.toNat + 2*row.toNat
def rowTest : Check := .le 85 88
def init : List Atom := [.lit 88 1,.lit 89 0]
def lower : List Atom := [.dec 85,.dec 85,.lit 89 1]
def decodeMode : Cmd := block init ;;ₚ fork rowTest skip (block lower)
def program (lane : Nat) : Cmd := block (PortLaneMode.load lane) ;;ₚ decodeMode

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {x : Ctrl F P}

theorem mode (direct row : Bool) (tag : x.index 85=word direct row) :
    ∃ y, Runs sc u decodeMode x y 7 ∧
      y.index 85=direct.toNat ∧ y.index 89=row.toNat ∧
      (∀ i, i∉[85,88,89] → y.index i=x.index i) ∧
      y.value=x.value ∧ y.field=x.field ∧ y.result=x.result := by
  let a := after sc x init
  have h : Runs sc u (block init) x a 2 := straight _ _ _ _
  have u85 : a.index 85=word direct row := tag
  have u88 : a.index 88=1 := rfl
  have stay i (m : i∉[85,88,89]) : a.index i=x.index i := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,_root_.not_or] at m
    simp [a,init,after,act,setI,put,m.2.1,m.2.2]
  cases row with
  | false =>
    have e : test a rowTest := by cases direct <;> simp [test,rowTest,u85,u88,word]
    refine ⟨a,(h.seq (Runs.yes e (Runs.skip _ _ _) (block lower))).mono (by decide),?_,rfl,stay,rfl,rfl,rfl⟩
    simpa [word] using u85
  | true =>
    let b := after sc a lower
    have e : ¬test a rowTest := by cases direct <;> simp [test,rowTest,u85,u88,word]
    refine ⟨b,h.seq (Runs.no e (straight sc u a lower) skip),?_,rfl,?_,rfl,rfl,rfl⟩
    · cases direct <;> simp [b,lower,after,act,setI,put,u85,word]
    · intro i hi
      have m := hi
      simp only [List.mem_cons,List.not_mem_nil,or_false,_root_.not_or] at hi
      rw [←stay i m]
      simp [b,lower,after,act,setI,put,hi.1,hi.2.2]

theorem run {lane : Nat} (direct row : Bool) (loc : 100≤lane) (ptr : 100≤x.index lane)
    (tag : x.index (x.index lane+5)=word direct row) :
    ∃ y, Runs sc u (program lane) x y 15 ∧
      y.index 85=direct.toNat ∧ y.index 89=row.toNat ∧
      (∀ i, i∉[85,88,89,94] → y.index i=x.index i) ∧
      y.value=x.value ∧ y.field=x.field ∧ y.result=x.result := by
  let a := after sc x (PortLaneMode.load lane)
  obtain ⟨t,frame,av,af,ar⟩ := PortLaneMode.static (sc:=sc) (x:=x) loc ptr
  have s : Runs sc u (block (PortLaneMode.load lane)) x a 8 := straight _ _ _ _
  obtain ⟨y,r,d,f,keep,yv,yf,yr⟩ := mode (sc:=sc) (u:=u) (x:=a) direct row (t.trans tag)
  refine ⟨y,s.seq r,d,f,?_,yv.trans av,yf.trans af,yr.trans ar⟩
  intro i m
  simp only [List.mem_cons,List.not_mem_nil,or_false,_root_.not_or] at m
  exact (keep i (by simp [m.1,m.2.1,m.2.2.1])).trans (frame i m.1 m.2.2.2)

#print axioms run
end PortLaneTag
