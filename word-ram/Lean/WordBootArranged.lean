import WordBootPrimeAt
import WordAuditMixed
import WordBootSealRoster

/-! Absolute instruction image for the cold price/field machinery, the
archived dimensions, the resident release template, and the reusable
release/edit library. The library continuation still must implement the
search and renewals. -/
namespace WordBootArranged
open WordRAM WordRAM.FieldCPU WordRAM.FieldCPU.Portal.Loop
open WordRAM.Native (Code)
open WordRAM.Native.Probe (Lines)
open WordRAM.FieldCPU.Joined (Exits)
open TensorBlocks (Table)
open RollKernel (Recipe)
open WordBootSealLink (ret)
open WordAudit.Foreign.Weave (beginAt)

set_option maxRecDepth 9000
set_option maxHeartbeats 1150000

def first (T : Table) := ret T+1
def base (T : Table) := WordBootSealRoster.code T []
def prelude (T : Table) := base T++WordBootPrimeAt.text T (first T)

theorem base_length (T : Table) : (base T).length=first T := by
  simp only [base,WordBootSealRoster.split,List.append_nil,List.length_append,
    WordBootSealRoster.prefix_length,List.length_cons,List.length_nil,first]

theorem prelude_length (T : Table) : (prelude T).length=WordBootPrimeAt.next T (first T) := by
  simp only [prelude,List.length_append,base_length,WordBootPrimeAt.text,WordBootPrimeAt.next,
    WordAudit.Foreign.Weave.span]

def program {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) (o : Exits) (go stop : Nat) (back : List Code) :=
  arranged a (prelude a.tab) o go stop back

theorem prefix_arranged {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) (o : Exits)
    (go stop : Nat) (back : List Code) : prelude a.tab <+: program a o go stop back := by
  unfold program arranged fullProgram stationed WordRAM.FieldCPU.Portal.Loop.program
    WordRAM.FieldCPU.executable WordRAM.FieldCPU.library anchor links board
  simp only [List.append_assoc]
  exact List.prefix_append _ _

def remains {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) (o : Exits) (go stop : Nat) (back : List Code) :=
  (program a o go stop back).drop (prelude a.tab).length

theorem install {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) (o : Exits) (go stop : Nat) (back : List Code) :
    program a o go stop back = WordBootSealRoster.code a.tab
      (WordBootPrimeAt.text a.tab (first a.tab)++remains a o go stop back) := by
  obtain ⟨suffix,e⟩ := prefix_arranged a o go stop back
  have r : remains a o go stop back=suffix := by unfold remains; rw [←e,List.drop_left]
  rw [←e,r,WordBootSealRoster.split,prelude,base,WordBootSealRoster.split]
  simp only [List.append_nil,List.append_assoc]

theorem load_line {k b : Nat} (a : Recipe .rect (2*k) (4*k+1)) (o : Exits) (go stop : Nat) (back : List Code)
    (room : Small b (WordBootPrimeAt.next a.tab (first a.tab))) :
    Lines b (first a.tab) (WordBootPrimeAt.text a.tab (first a.tab)) (program a o go stop back) := by
  obtain ⟨suffix,e⟩ := prefix_arranged a o go stop back
  rw [←e,prelude]
  exact WordBootPrimeAt.placed a.tab (base a.tab) suffix (base_length _) room

theorem board_line {k b : Nat} (a : Recipe .rect (2*k) (4*k+1)) (o : Exits) (go stop : Nat) (back : List Code)
    (room : Small b ((links a.tab (board a.tab (prelude a.tab) go)).length+144))
    (endAt : Small b stop) :
    Lines b (WordBootPrimeAt.next a.tab (first a.tab))
      (beginAt a.tab (WordBootPrimeAt.next a.tab (first a.tab)) go) (program a o go stop back) := by
  have h := (coherent (a:=a) (o:=o) (front:=prelude a.tab) (resume:=go) (back:=back) room endAt).1
  rw [prelude_length] at h
  exact h

#print axioms install
#print axioms board_line
end WordBootArranged
