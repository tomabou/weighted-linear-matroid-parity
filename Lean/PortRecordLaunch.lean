import PortRecordEncoded

/-! Four physically realized, tie-stable receiver indexes for the
actual first charged sample, including a compact *unsorted* sender
subsequence in its original order. All control and setup work, even
the role and ordered-array construction, is charged explicitly. -/
namespace PortRecordStart
open Lean.Grind ParityCode ParityMachine PortChart
open PortLaunch.Records (base)
open PortRoster (Loaded)
open PortRecordBank (Trees Actual start)
open TensorBlocks (Table)
open FiveScan (Task)
open ParityPrice (Lex)
open PortScanTariff (packet)

variable {F P : Type} {x y z : Ctrl F P} {t : Table} {p R n : Nat}
  {v : Task Nat Nat (Lex P) F}

def cmd (t : Table) := sortInput t ;;ₚ PortRecordBank.batch

theorem tariff (t : Table) (h : 0<n) :
    3314*n+71+12*(64*n)*packet t n≤13*(64*n)*packet t n := by
  have low := Nat.mul_le_mul_left (64*n) (show 68≤packet t n by unfold packet;omega)
  rw [Nat.mul_assoc 12,Nat.mul_assoc 13]
  omega

variable [LE P] [DecidableLE P]

structure Banks (z : Ctrl F P) (n R p : Nat) (v : Task Nat Nat (Lex P) F)
    (trees : Trees) : Prop where
  pointer : z.index 23=p
  high : z.index 97=R+24*(64*n)
  send : Issued z R v
  words : Payload z p R v
  bank : ∀ r s, Actual z n (start R n r s) p v r s (trees r s)

variable [Field F] [DecidableEq F] [IntModule P] [DecidableEq P] [LT P]
  [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {D : Job F P} {L : Labels}

theorem run (h : Loaded t D L x) (b : Reload t D x y) :
    ∃ z, ∃ trees : Trees,
      Runs D.sc D.u (cmd t) y z (13*D.N*packet t D.u.n) ∧
      Exterior t D.u (y.index 97) y z ∧
      Banks z D.u.n (y.index 97) (base t D) h.toSorted.sample.shot.task trees ∧
      z.index 27=output t D.u ∧ z.index 30≤roles t D.u := by
  obtain ⟨w,c,a,d,origin,last,_⟩ := inputs h b
  have info := payload h b a
  have same (i : Nat) (m : i<10 ∨ (21<i ∧ i<27) ∨ 37<i) (l : i<103) :
      w.index i=y.index i := a.keep i m (.inl (Nat.lt_of_lt_of_le l b.scope.2.2))
  have eq := same 97 (by decide) (by decide)
  have ptr := (same 23 (by decide) (by decide)).trans b.basePtr
  obtain ⟨z,trees,r,e,k,l⟩ :=
    PortRecordBank.batchFor (sc:=D.sc) (u:=D.u) t h.toSorted.sample.shot.task
      d.pr d.pc d.ir d.ic
      (by rw [ptr];exact info.block) (by rw [ptr];exact info.height)
  have issued := d.issued e.toFixed
  rw [eq] at issued e k l
  rw [ptr] at l
  refine ⟨z,trees,(c.seq r).mono (tariff t D.positive),a.combine e,
    ⟨(e.keep _ (.inl (by decide))).trans ptr,k,issued,info.next e.toFixed,l⟩,
    (e.keep _ (.inl (by decide))).trans origin,?_⟩
  rw [e.keep _ (.inl (by decide))]
  exact last

#print axioms tariff
#print axioms run

end PortRecordStart
