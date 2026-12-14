import PortScanCursor
import PortScanSort

/-! Concrete scan tariffs. One deadline repair, one latest-store read,
one successor score, one lane rewrite, and up to 38 glue instructions
are paid together. The 2W initial heads are paid separately from the
actual popped candidates. Unused initial slots are charged too. -/
namespace PortScanLane
open Lean.Grind PortScanTariff
open PortBill (physical)
open PortScanSort (levels padded)
open PortIndexPhysical (Resident)
open PortIndexLoop (Entered)
open FiveScanIndex (Tree Good Index depth extract items)
open TensorBlocks (Table)
open PortChart (Runs Cmd)
open ParityPrice (Lex)
open ParityCode

variable {n W d k cutoff : Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000

def update (d : Nat) := 28*d+4
def cut (d : Nat) := 157*d+14
def issue (t : Table) (n d h : Nat) :=
  (80*d+16) + 12 + readFee t n + update h + 38
def clear (h : Nat) := 4*(2*2^h-1)+1
def table (h : Nat) := 40*(2^h-1)+19
def build (W : Nat) := 174*W+7

theorem cutPaid (t : Table) (hn : 0<n) (hw : W≤physical n)
    (hd : d≤FiveIndexCost.depth W) : cut d≤6*packet t n := by
  have := PortScanCursor.high hn hw
  unfold cut packet
  omega

theorem issuePaid (t : Table) (hn : 0<n) (hw : W≤physical n)
    (hd : d≤FiveIndexCost.depth W) {h : Nat} (hh : h≤PortDeadlineBudget.height W) :
    issue t n d h ≤ 4*packet t n := by
  have := PortScanCursor.packetized t hn hw hd hh
  unfold issue update
  omega

theorem height (h : W≤physical n) : levels W≤FiveIndexCost.depth (physical n) := by
  have := FiveIndexCost.monotone (Nat.le_trans h
    (show physical n≤2*physical n by omega))
  unfold levels FiveIndexCost.depth
  omega

theorem levelsTwo (hn : 0<n) : levels (2*physical n)≤PortDeadlineBudget.height (physical n) := by
  have h : 2≤physical n := by unfold physical;omega
  exact Nat.succ_le_succ (FiveIndexCost.monotone (Nat.mul_le_mul_right _ h))

theorem buildPaid (t : Table) (hn : 0<n) (hw : W≤physical n) :
    build W≤3*physical n*packet t n := by
  have big := Nat.mul_le_mul_left (3*physical n) (show 64≤packet t n by unfold packet;omega)
  have pos : 0<physical n := Nat.mul_pos (by decide) hn
  unfold build
  omega

theorem tablePaid (t : Table) (hn : 0<n) (hd : d≤levels (2*physical n)) :
    table d+clear d≤4*physical n*packet t n := by
  have pos : 0<physical n := Nat.mul_pos (by decide) hn
  have q := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2) hd)
    (padded (N:=2*physical n) (by omega)).2.1
  have big := Nat.mul_le_mul_left (4*physical n) (show 64≤packet t n by unfold packet;omega)
  unfold table clear
  omega

/-- A full endpoint bank: clear deadline tree and descriptors, insert
all W leaves (up to 64 instructions beyond each physical repair),
extract the entire sorted stream, then build the actual persistent index. -/
def bank (N : Nat) :=
  let h := levels N
  table h + clear h + N*(update h+64) + ((28*h+17)*N+3) + build N

theorem bankPaid (t : Table) (hn : 0<n) : bank (physical n)≤10*physical n*packet t n := by
  have pos : 0<physical n := Nat.mul_pos (by decide) hn
  have b := buildPaid t hn (Nat.le_refl _)
  have d := tablePaid t hn (show levels (physical n)≤levels (2*physical n)
    from Nat.succ_le_succ (FiveIndexCost.monotone (by omega)))
  have k := (padded pos).2.2
  have u : update (levels (physical n))+64≤packet t n := by unfold update packet;omega
  have p : 28*levels (physical n)+17≤packet t n := by unfold packet;omega
  have extra : 3≤physical n*packet t n :=
    Nat.le_trans (by unfold packet;omega : 3≤packet t n) (Nat.le_mul_of_pos_left _ pos)
  have m := Nat.mul_le_mul_left (physical n) u
  have a := Nat.mul_le_mul_right (physical n) p
  rw [Nat.mul_comm (packet t n)] at a
  rw [Nat.mul_assoc 3] at b
  rw [Nat.mul_assoc 4] at d
  unfold bank
  dsimp only
  rw [Nat.mul_assoc 10]
  omega

/-- Distinguishes initial heads, capped cuts, popped candidates and
descriptor construction. The final term reserves linear setup costs. -/
def bill (t : Table) (n lanes pops : Nat) :=
  let N := physical n
  let d := levels (2*N)
  let f := issue t n (levels N) d
  4*bank N + (table d+clear d) + lanes*(cut (levels N)+f) + pops*f +
    16*N*packet t n

theorem billPaid (t : Table) (hn : 0<n) {lanes : Nat} (h : lanes≤2*physical n) (q : Nat) :
    bill t n lanes q ≤ 80*(physical n+q)*packet t n := by
  have b := bankPaid t hn
  have d := tablePaid t hn (Nat.le_refl _)
  have e := height (Nat.le_refl (physical n))
  have c := cutPaid t hn (Nat.le_refl _) e
  have i := issuePaid t hn (Nat.le_refl _) e (levelsTwo hn)
  have l := Nat.mul_le_mul h (Nat.add_le_add c i)
  have p := Nat.mul_le_mul_left q i
  simp only [Nat.mul_assoc,Nat.mul_add] at b d l p
  rw [Nat.mul_left_comm (physical n) 6,Nat.mul_left_comm (physical n) 4] at l
  rw [Nat.mul_left_comm q 4] at p
  unfold bill
  dsimp only
  simp only [Nat.mul_assoc,Nat.mul_add,Nat.add_mul]
  omega

#print axioms cutPaid
#print axioms issuePaid
#print axioms buildPaid
#print axioms tablePaid
#print axioms bankPaid
#print axioms billPaid
end PortScanLane
