import WordGaugeScalarSettings
namespace WordRAM.Native.Low32.Flat.Main
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open Reopen Reopen.Gauge
open PortController (span grand)
open WordRelative.Source
open Ingest (dir)
open WordWide (lit)
open WordSize (mainAxis)
open Ordinary
set_option linter.unusedSectionVars false
set_option maxRecDepth 6400
set_option maxHeartbeats 2000000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {w : Books P} {r t i j b n m k B K A D : Nat}
  {c : Cursor sc u} {T : TensorBlocks.Table}
  {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {file : File b} {code : List Code}
  {x : Sheet F P} {old h y z : Mem b} {ρ : Env b} {X Y : ParityPrice.Lex P} {s : Int}

open WordSize (maxPrice)
open WordGlobalWidth (bits reserve)

variable {d W cold : Nat}

open WordBootGate (captureAt ownEnv captured save)
open WordBootWeightInit (litAt)
open WordBootWeightAbs (compAt)
open WordBootAuxCPU (atPC)
open Probe (index)
variable {header : Nat}

theorem added {x y:Expr} {p q:Nat} (v:Eval h ρ x i p) (w:Eval h ρ y j q)
    (e:i+j=k) (fit:Small b k) : Eval h ρ (.add x y) k (p+q+1):=by
  subst k
  have sz:=nat_fits fit
  rw [Int.natCast_add] at sz ⊢
  exact .add v w sz

theorem halved {g:Nat} (cfg:Const ρ) (length:atReg ρ .terms t)
    (width:atReg ρ .width g) (eq:t=2*(g+k)) :
    Eval h ρ (.add (.quot (.reg .terms) (.add (.reg .labels) (.reg .labels)))
      (.mul (.reg .scale) (.reg .width))) k 9 := by
  have s:=length.small
  have n:=cfg.one
  have lo:=width.small
  have l : Eval h ρ (.quot (.reg .terms) (.add (.reg .labels) (.reg .labels))) (g+k:Nat) 5:=
    .quot (var_read length) (.add (var_read n) (var_read n) (cfg.fits (by decide)))
      (by decide) (by omega) (nat_fits (s.down (by omega)))
  have r : Eval h ρ (.mul (.reg .scale) (.reg .width)) (-1*(g:Int)) 3 :=
    .mul (var_read cfg.neg) (var_read width) (lo.down (by omega))
  have val : ((g+k:Nat):Int)+ -1*(g:Int)=k:=by omega
  have small:=nat_fits (s.down (show k≤t by omega))
  have step:=Eval.add l r (by rw [val];exact small)
  rwa [val] at step

theorem setRegisters {g:Nat} (front tail:List Code) (pc:Small b (front.length+5))
    (cfg:Primed file.env n (axes x).length g K m)
    (eq:(axes x).length=2*(g+x.book.cs.length))
    (fit:Small b (PortBill.physical n + 1 + count x + g + 1))
    (safe:slots x*B≤K) (room:Small b (2*K)) :
    ∃ H, Run C I (front++finish++tail) (atPC σ file front.length)
      (.step (atPC σ H (front.length+6))) 42 ∧
      Config H.env x B (PortBill.physical n+1) g K ∧ atReg H.env .inner (g+1:Nat) ∧
      atReg H.env .hit m ∧ H.main=file.main ∧ H.aux=file.aux := by
  let J:=save file .outer (PortBill.physical n + 1:Nat)
  let L:=save J .inner (g+1:Nat)
  let G:=save L .tj x.book.cs.length
  let U:=save G .seen (total x)
  let E:=save U .blk (PortBill.physical n+1+steps x.book (axes x):Nat)
  let H:=save E .ti (count x)
  have ok (j:Nat) (hj:j<6) := pc.down (show front.length+j≤front.length+5 by omega)
  have ent (j:Nat) (hj:j<6) := WordBootCell.embedded front finish tail j hj
  have sz (i:Nat) (q:i≤PortBill.physical n+1+count x+g+1):=fit.down q
  have sr:=sz (PortBill.physical n+1) (by omega)
  have sg:=sz (g+1) (by omega)
  have st:=sz (total x) (by unfold total count steps;omega)
  have ss:=sz (steps x.book (axes x)) (by unfold count;omega)
  have scs:=sz (2*x.book.cs.length) (by unfold count;omega)
  have sb:=sz (PortBill.physical n+1+steps x.book (axes x)) (by unfold count;omega)
  have si:=sz (count x) (by omega)
  have one:atReg file.env .labels ((1:Nat):Int):=cfg.one
  have t0:=compAt (C:=C) (I:=I) (σ:=σ) (H:=file) (r:=.outer)
    (ok 0 (by decide)) (ent 0 (by decide))
    (added (var_read cfg.number) (var_read one) rfl sr) (nat_fits sr)
  have t1:=compAt (C:=C) (I:=I) (σ:=σ) (H:=J) (r:=.inner)
    (ok 1 (by decide)) (ent 1 (by decide))
    (added (ρ:=J.env) (var_read cfg.width) (var_read one) rfl sg) (nat_fits sg)
  have t2:=compAt (C:=C) (I:=I) (σ:=σ) (H:=L) (r:=.tj)
    (ok 2 (by decide)) (ent 2 (by decide))
    (halved (ρ:=L.env) ⟨cfg.one,cfg.neg,cfg.space⟩ cfg.axis cfg.width eq) (nat_fits (scs.down (show x.book.cs.length≤2*x.book.cs.length by omega)))
  have sj:atReg G.env .tj x.book.cs.length:=ownEnv L .tj (nat_fits (scs.down (show x.book.cs.length≤2*x.book.cs.length by omega)))
  have t3:=compAt (C:=C) (I:=I) (σ:=σ) (H:=G) (r:=.seen)
    (ok 3 (by decide)) (ent 3 (by decide))
    (added (ρ:=G.env) (var_read cfg.axis) (var_read sj) rfl st) (nat_fits st)
  have sm:atReg U.env .seen (total x):=ownEnv G .seen (nat_fits st)
  have so:atReg U.env .outer (PortBill.physical n+1:Nat):=ownEnv file .outer (nat_fits sr)
  have ssj:atReg U.env .tj x.book.cs.length:=sj
  have v:=added (h:=file.main) (var_read sm) (var_read ssj) (by unfold total steps;omega) ss
  have t4:=compAt (C:=C) (I:=I) (σ:=σ) (H:=U) (r:=.blk)
    (ok 4 (by decide)) (ent 4 (by decide))
    (added (var_read so) v rfl sb) (nat_fits sb)
  have sm:atReg E.env .seen (total x) := sm
  have ssj:atReg E.env .tj x.book.cs.length := ssj
  have v₂:=added (ρ:=E.env) (h:=file.main) (var_read sm) (var_read ssj) (by unfold total steps;omega) ss
  have t5:=compAt (C:=C) (I:=I) (σ:=σ) (H:=E) (r:=.ti)
    (ok 5 (by decide)) (ent 5 (by decide))
    (added v₂ (added (ρ:=E.env) (var_read ssj) (var_read ssj) (by omega) scs) rfl si) (nat_fits si)
  exact ⟨H,.more t0 (.more t1 (.more t2 (.more t3 (.more t4 (.one t5))))),
    ⟨⟨⟨cfg.one,cfg.neg,cfg.space⟩,so,room.down (by omega)⟩,
      cfg.axis,ownEnv E .ti (nat_fits si),sj,sm,cfg.width,
      ownEnv U .blk (nat_fits sb),cfg.height,safe,room,fit.down (by omega)⟩,
    ownEnv J .inner (nat_fits sg),cfg.hit,rfl,rfl⟩

#print axioms setRegisters
end WordRAM.Native.Low32.Flat.Main
