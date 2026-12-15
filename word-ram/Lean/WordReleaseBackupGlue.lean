import WordReleaseLinkedImage
import WordAuditBindBackup

namespace WordAudit.Schur
open Lean.Grind WordRAM Ordinary Native ParityCode FieldCPU
open WordBootAuxCPU (atPC)
open WordRAM.Native.Low32.Chrono.Relay.Wing (Began)
open TensorBlocks (Table)
open ParityRectRun (jump)
open WordAudit.Anchor.Stripe (Backed restoreRows)
set_option maxHeartbeats 1200000
set_option maxRecDepth 11000

variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F]
  {b f m R L K n N r j v0:Nat} {C:Codec F f} {I:InputROM b f}
  {V:WordRAM.Store} {M:Nat→Int} {J H:File b}

def signedRestore : Code := .execute true restoreRows

theorem restoreLinked (front tail:List Code) (t:Table) (v:Ctrl F P)
    (aux:J.aux=H.aux) (began:Began J.env N r j v0 R L)
    (main:∀l<m,get J.main .digit 0 l 0=M l)
    (back:Backed H.aux V M m R L K n)
    (room:Small b ((scratchFirst front t).length+1)) :
    let p:=(scratchFirst front t).length
    ∃Z,Run C I (linked front tail t signedRestore) (state C J (jump v p))
      (.step (state C Z (jump v (p+1)))) (26+85*n) ∧
      Z.main=J.main ∧ Z.env=J.env ∧ TripleTable Z V M m R L K := by
  intro p
  have site:Probe.Lines b p [signedRestore] (linked front tail t signedRestore) := by
    refine ⟨room,?_⟩
    intro i hi
    have z : i=0 := by simpa only [List.length_singleton,Nat.lt_one_iff] using hi
    subst i
    exact linkedRestore front tail t signedRestore
  have backed : Backed J.aux V M m R L K n := by rw [aux]; exact back
  obtain ⟨Z,run,bank,env,tab⟩:=WordAudit.Anchor.Stripe.restore
    (C:=C) (I:=I) (σ:=lower b C (jump v p)) site began.toConst began.blocks began.width main backed
  exact ⟨Z,run,bank,env,tab⟩

#print axioms restoreLinked
end WordAudit.Schur
