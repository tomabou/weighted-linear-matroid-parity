import WordBootPrimeAt
import WordAuditMarshal
import WordBootArranged

/-! Absolute instruction image for the cold price/field machinery, the
archived dimensions, the resident release template, and the reusable
release/edit library. The library continuation still must implement the
search and renewals. -/
namespace WordBootComputed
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

abbrev first := WordBootArranged.first
abbrev base := WordBootArranged.base
abbrev prelude := WordBootArranged.prelude

open WordBootArranged (base_length prelude_length)

def program {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) (o : Exits) (go stop : Nat) (back : List Code) :=
  computed a (prelude a.tab) o go stop back

theorem prefix_computed {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) (o : Exits)
    (go stop : Nat) (back : List Code) : prelude a.tab <+: program a o go stop back := by
  unfold program computed fullProgram stationed WordRAM.FieldCPU.Portal.Loop.program
    WordRAM.FieldCPU.executable WordRAM.FieldCPU.library anchor signals board
  simp only [List.append_assoc]
  exact List.prefix_append _ _

def remains {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) (o : Exits) (go stop : Nat) (back : List Code) :=
  (program a o go stop back).drop (prelude a.tab).length

theorem install {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) (o : Exits) (go stop : Nat) (back : List Code) :
    program a o go stop back = WordBootSealRoster.code a.tab
      (WordBootPrimeAt.text a.tab (first a.tab)++remains a o go stop back) := by
  obtain ⟨suffix,e⟩ := prefix_computed a o go stop back
  have r : remains a o go stop back=suffix := by unfold remains; rw [←e,List.drop_left]
  rw [←e,r]
  simp only [prelude,WordBootArranged.prelude,WordBootArranged.base,WordBootSealRoster.split,List.append_nil,List.append_assoc]

theorem load_line {k b : Nat} (a : Recipe .rect (2*k) (4*k+1)) (o : Exits) (go stop : Nat) (back : List Code)
    (room : Small b (WordBootPrimeAt.next a.tab (first a.tab))) :
    Lines b (first a.tab) (WordBootPrimeAt.text a.tab (first a.tab)) (program a o go stop back) := by
  obtain ⟨suffix,e⟩ := prefix_computed a o go stop back
  rw [←e,prelude,WordBootArranged.prelude]
  exact WordBootPrimeAt.placed a.tab (base a.tab) suffix (base_length _) room

theorem board_line {k b : Nat} (a : Recipe .rect (2*k) (4*k+1)) (o : Exits) (go stop : Nat) (back : List Code)
    (room : Small b ((signals a.tab (board a.tab (prelude a.tab) go)).length+144))
    (endAt : Small b stop) :
    Lines b (WordBootPrimeAt.next a.tab (first a.tab))
      (beginAt a.tab (WordBootPrimeAt.next a.tab (first a.tab)) go) (program a o go stop back) := by
  have h := (marshal (a:=a) (o:=o) (front:=prelude a.tab) (resume:=go) (back:=back) room endAt).1
  rw [prelude_length] at h
  exact h

#print axioms install
#print axioms board_line
end WordBootComputed
