import WordFieldContactRegion

/-! The reused *numeric* controller ignores its old scalar value
array. Build the price-only part of legacy Resident as proof data,
without executing writes or positing a signed-price oracle. -/
namespace WordRAM.FieldCPU.ContactSeed
open Lean.Grind WordRAM Ordinary ParityCode
open PortGauge.Trim
open PortChart (setV)
open PortBill (physical)
open StencilPort (header)
open PortChart.Exit (rack)
set_option maxRecDepth 8900
set_option maxHeartbeats 620000
set_option linter.unusedSectionVars false

variable {F P : Type} {x y : Ctrl F P} {p : Nat→ParityPrice.Lex P} {B : Nat}

def assign (x : Ctrl F P) (p : Nat→ParityPrice.Lex P) (B : Nat) : List Nat→Ctrl F P
  | []=>x
  | k::ks=>setV (setV (assign x p (B+7) ks) B (p k).main) (B+1) (p k).aux

theorem locals (keys : List Nat) :
    (assign x p B keys).pc=x.pc ∧ (assign x p B keys).index=x.index ∧
    (assign x p B keys).field=x.field ∧ (assign x p B keys).result=x.result := by
  induction keys generalizing B with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons k ks ih => exact ih (B:=B+7)

theorem chargesOf (h : charges x p B ks)
    (same : ∀i,B≤i→i<B+7*ks.length→y.value i=x.value i) :
    charges y p B ks := by
  induction ks generalizing B with
  | nil=>trivial
  | cons k ks ih=>
    refine ⟨?_,ih h.2 (by intro i lo hi;exact same i (by omega) (by simp only [List.length_cons];omega))⟩
    unfold PortGauge.Deck.value
    rw [same B (by omega) (by simp only [List.length_cons];omega),
      same (B+1) (by omega) (by simp only [List.length_cons];omega)]
    exact h.1

theorem assigned (keys : List Nat) : charges (assign x p B keys) p B keys := by
  induction keys generalizing B with
  | nil=>trivial
  | cons k ks ih=>
    refine ⟨?_,chargesOf (ih (B:=B+7)) ?_⟩
    · unfold assign PortGauge.Deck.value setV
      simp [ParityMachine.put]
    intro i lo _
    change (if i=B+1 then (p k).aux else if i=B then (p k).main else (assign x p (B+7) ks).value i)=_
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]

theorem lowerProofData (C : Codec F f) (x : Ctrl F P) (keys : List Nat) :
    lower b C (assign x p B keys)=lower b C x := by
  obtain ⟨pc,ix,field,out⟩:=locals (x:=x) (p:=p) (B:=B) keys
  unfold lower
  rw [pc,ix,field,out]

variable [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] [LT P] [DecidableEq P]
  {u : Input F P} {t : TensorBlocks.Table} {b : ForestLine.Executable.Proposal F (ParityPrice.Lex P)}
  {z : Region}

/-- All fields of Resident that are present in the ordinary index
memory. The remaining property (legacy scalar charges) is proof-only. -/
structure PhysicalResident (t : TensorBlocks.Table) (u : Input F P)
    (b : ForestLine.Executable.Proposal F (ParityPrice.Lex P)) (z : Region) (x : Ctrl F P) : Prop where
  place : Placement t u b z
  room : z.A≤x.index (header t+1)
  ctrl : Words x (PortGauge.Reroll.control t u.n) z
  old : x.index (PortGauge.Reroll.control t u.n+15)=z.old
  raw : PortGauge.Form.Raw x z.X (rack b).axes
  prior : PortGauge.Polish.list (physical u.n) z.M z.A x z.B b.oldGates
  copies : PortTwin.cards (physical u.n) z.M z.A x (b.tags b.matching) b.matching z.J b.newGates
  addr : ptrs x (physical u.n) z.B z.R (b.old++b.new)

theorem PhysicalResident.plug (a : PhysicalResident t u b z x) :
    Resident t u b z (assign x b.p z.B (b.old++b.new)) := by
  let Y:=assign x b.p z.B (b.old++b.new)
  have idx : Y.index=x.index := (locals _).2.1
  have old (J : Nat) (ps : List (ParityPeelPass.Gate Nat)) (q : PortGauge.Polish.list (physical u.n) z.M z.A x J ps) :
      PortGauge.Polish.list (physical u.n) z.M z.A Y J ps := by
    induction ps generalizing J with
    | nil=>trivial
    | cons g gs ih =>
      obtain ⟨card,tail⟩:=q
      refine ⟨?_,ih _ tail⟩
      rcases card with ⟨a,b,c,d,e,f,g,h,i,j,k⟩
      exact ⟨a,b,by rw [idx];exact c,by rw [idx];exact d,by rw [idx];exact e,by rw [idx];exact f,
        by rw [idx];exact g,by rw [idx];exact h,by rw [idx];exact i,j,k⟩
  have copies (J : Nat) (ps : List (ParityPeelPass.Gate Nat))
      (q : PortTwin.cards (physical u.n) z.M z.A x (b.tags b.matching) b.matching J ps) :
      PortTwin.cards (physical u.n) z.M z.A Y (b.tags b.matching) b.matching J ps := by
    induction ps generalizing J with
    | nil=>trivial
    | cons g gs ih =>
      obtain ⟨card,tail⟩:=q
      refine ⟨?_,ih _ tail⟩
      rcases card with ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o⟩
      exact ⟨a,b,by rw [idx];exact c,by rw [idx];exact d,by rw [idx];exact e,by rw [idx];exact f,
        by rw [idx];exact g,by rw [idx];exact h,by rw [idx];exact i,by rw [idx];exact j,by rw [idx];exact k,l,m,n,o⟩
  exact ⟨a.place,by rw [idx];exact a.room,held a.ctrl (fun _ _ _=>congrFun idx _),
    by rw [idx];exact a.old,rawMove a.raw (fun _ _ _=>congrFun idx _),old _ _ a.prior,
    copies _ _ a.copies,a.addr.move (fun _ _ _=>congrFun idx _),assigned _⟩

#print axioms assigned
#print axioms lowerProofData
#print axioms PhysicalResident.plug
end WordRAM.FieldCPU.ContactSeed
