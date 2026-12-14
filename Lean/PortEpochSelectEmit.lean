import PortEpochSelectSetDown

namespace PortEpoch.Later.Selection
open ParityCode
open PortChart (Cmd addr)
variable {full : Program} {cmd : Cmd} {pc resume : Nat}

/-- Turn the actual fixed suffix into the exact command runner site. -/
theorem SetDown.installed (h : SetDown (fun p => cmd.emit p ++ [Inst.jump resume]) full pc) :
    ∃ pre, pc=addr pre ∧ PortReplayAt.Installed full cmd pre resume := by
  obtain ⟨pre,rest,atPC,layout⟩ := h
  refine ⟨pre,atPC,rest,?_⟩
  simpa only [PortReplayAt.place,List.append_assoc,atPC] using layout

#print axioms SetDown.installed
end PortEpoch.Later.Selection

