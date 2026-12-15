import WordClockRawDisplay
namespace WordAudit.Clock.Raw
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
set_option maxHeartbeats 2400000
set_option maxRecDepth 4400
variable {b f pc n D N i j k:Nat} {s t:Slots}
    {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {prog:List Code} {σ τ υ:State b f} {H:File b}
    {up lane:Bool} {a d:Nat}


variable {xs:List Nat} {mark addr value:Nat→Nat} {p q low cap key:Nat} {packed:Bool}
set_option linter.unusedSimpArgs false

open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordClockMin (task role)
open FieldCPU
open Pane (address)
open Native.Alarm (ReadyClock)
open Native.Low32.Deck (flag)
open WordAudit.Clock.Agenda (Card)
open StencilPort (header)
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Vacant)
set_option linter.unusedSectionVars false
variable {P:Type} [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x : Sheet F P} {shift:Nat} {name:Nat→Nat}
  {tab:TensorBlocks.Table}


theorem serve (L:Lines b pc (emit (script (header tab)) pc) prog)
    (ok:ReadyClock sc u x) (card:Card σ D N shift x name)
    (vac:Vacant σ x name D N) (loc:header tab≤D) (base:index σ (header tab+5)+N=D) (num:index σ 1=N)
    (zero:index σ 2=0) (ptr:index σ 20=shift+N) (pos:0<N)
    (hi:Small b (D+90*N)) (here:σ.pc.val=pc)
    (bound:Capped (index σ) n) (sm:Small b (n+price N)):
    ∃τ j,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) j ∧ j≤price N ∧
      τ.pc.val=pc+width (script (header tab)) ∧ Display σ τ D N shift x name:=by
  obtain ⟨s,c,d,f⟩:=counted ok card vac base num zero ptr pos
  have low:34<header tab:=by unfold header RollRowRoute.fence RollRowRoute.bank;omega
  have reg:Small b (peak (script (header tab))):=hi.down (Nat.le_trans (extent _ low)
    (by omega))
  obtain ⟨τ,j,ev,pay,w,r,data,o⟩:=realize (C:=C) (I:=I) (H:=H) c L reg here bound sm
  have size (lane:Bool):(targets x lane).length≤N:=Nat.le_trans (List.length_filter_le _ _) card.size
  obtain ⟨a,e,h,g,k,q,p,t⟩:=d
  rw [ordered] at e h g k
  have placed (l:Bool):Loaded (index τ) (line D N l) true (fun i=>address D N (name i)) 
      (fun i=>shift+name i) (shift+2*N) (targets x l):=by
    have z:Loaded s (line D N l) true (fun i=>address D N (name i))
        (fun i=>shift+name i) (shift+2*N) (targets x l):=by
      cases l;exact k;exact g
    apply z.move
    intro i _ lt
    simp only [upto,stride,ite_true] at lt
    have:=size l;unfold line at lt;split at lt <;>exact r i (hi.down (by omega))
  have raw:Loaded (index τ) (D+80*N) false (fun i=>address D N (name i))
      (fun i=>shift+name i) (shift+2*N) (targets x true):=by
    apply h.move
    intro i _ lt
    simp [upto,stride] at lt
    have:=size true;exact r i (hi.down (by omega))
  have:=card.low
  refine ⟨τ,j,ev,pay,w,(r _ (hi.down (by omega))).trans a,(r _ (hi.down (by omega))).trans e,
    ?_,?_,?_,?_,(r _ (hi.down (by omega))).trans q,(r _ (hi.down (by omega))).trans p,
    (r _ (hi.down (by omega))).trans t,fun i si e g=>(r _ si).trans (f i e g),data,o⟩
  · intro j i m;simpa [At,stride] using raw.rows _ _ m
  · simpa [upto,stride] using raw.stop
  · intro r j i m;exact (placed r).rows _ _ m
  intro l;exact (placed l).stop
#print axioms serve
end WordAudit.Clock.Raw
