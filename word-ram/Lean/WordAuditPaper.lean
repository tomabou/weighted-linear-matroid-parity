import WordAuditEtch
namespace WordAudit.Foreign.Weave
open WordRAM WordRAM.Native WordRAM.Ordinary
open Merge (Loaded)
open Agenda (agenda job seed)
open Bisect (tree)
open Probe (index set set_index setpc nextpc set_ok Lines)
open ParityCode Lean.Grind
set_option maxHeartbeats 1900000
set_option maxRecDepth 5700
variable {b f g a c e n h d p q t k i j m r u v w z X Y Z:Nat}
variable {xs ys zs:List Nat}

variable {s t' u':Slots} {c' d':Plot} {o:Atom} {pc:Nat}
variable {F:Type} [Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {σ:State b f} {H:File b} {prog:List Code} 

def view (σ:State b f) (s:Slots) (pc:Nat):State b f:=
  {σ with pc:=idx b pc, ix:=fun i=>idx b (s i.val)}

theorem pc_val (ok:Small b pc) : (view σ s pc).pc.val=pc:=idx_eq ok

theorem stepped (ok:Small b pc) : next (view σ s pc)=view σ s (pc+1):=by
  rw [next,pc_val ok];rfl

theorem index_at (is:Small b i) (v:Small b (s i)) :
    index (view σ s pc) i=s i := by
  simp [index,view,idx_eq is,idx_eq v]

theorem pointer {d:Adr} (ok:Small b (bound d)) (size:Capped s a) (sm:Small b a) :
    (socket (view σ s pc) d).val=port s d := by
  cases d with
  | reg=>exact idx_eq ok
  | ptr i=>exact index_at ok (sm.down (size _))

theorem fetch_at {d:Adr} (ok:Small b (bound d)) (size:Capped s a) (sm:Small b a) :
    labelAt (view σ s pc) d=s (port s d) := by
  change (idx b (s (socket (view σ s pc) d).val)).val=_
  rw [pointer ok size sm,idx_eq (sm.down (size _))]

theorem store_at {d:Adr} (ok:Small b (bound d)) (size:Capped s a) (sm:Small b a)
    (cap:Small b pc) : si (view σ s pc) d v=view σ (write s (port s d) v) (pc+1) := by
  have h:ParityMachine.put (view σ s pc).ix (socket (view σ s pc) d) (idx b v)=
      (view σ (write s (port s d) v) (pc+1)).ix:=by
    funext i
    have eq:i=socket (view σ s pc) d ↔ i.val=port s d:=by rw [Fin.ext_iff,pointer ok size sm]
    simp only [ParityMachine.put,eq]
    change (if i.val=port s d then idx b v else idx b (s i.val))=idx b (write s (port s d) v i.val)
    unfold write
    split <;>rfl
  rw [si,h,stepped cap]
  rfl

theorem perform (ok:Small b (limit o)) (size:Capped s a) (sm:Small b a)
    (cap:Small b pc) : dispatch C I.data (view σ s pc) (instr o)=
      .step (view σ (action s o) (pc+1)) := by
  cases o with
  | zero i=>
    exact congrArg Next.step (store_at (d:=.reg i) ok size sm cap)
  | mov i j=>
    have lo:Small b (bound i):=ok.down (Nat.le_max_left _ _)
    have hi:Small b (bound j):=ok.down (Nat.le_max_right _ _)
    change Next.step (si _ i (labelAt (view σ s pc) j))=_
    rw [fetch_at hi size sm,store_at lo size sm cap]
    rfl
  | inc i=>
    change Next.step (si _ (.reg i) (index (view σ s pc) i+1))=_
    change Small b i at ok
    rw [index_at ok (sm.down (size _)),store_at (d:=.reg i) ok size sm cap]
    rfl
  | dec i=>
    change Next.step (si _ (.reg i) (index (view σ s pc) i-1))=_
    change Small b i at ok
    rw [index_at ok (sm.down (size _)),store_at (d:=.reg i) ok size sm cap]
    rfl

abbrev Printed (C:Codec F f) (I:InputROM b f) (H:File b) (prog:List Code) (σ:State b f)
    (s t:Slots) (pc dst fee:Nat):=
  Run C I prog ⟨view σ s pc,H⟩ (.step ⟨view σ t dst,H⟩) fee

theorem move (L:Lines b pc [.ordinary (.jump v)] prog) :
    Printed C I H prog σ s s pc v 1:=by
  exact .one (L.issue (i:=0) (show 0<1 by decide) (pc_val (L.cap.down (by omega)))
    (op:=.jump v) rfl rfl)

theorem select (L:Lines b pc [.ordinary (.le (.reg i) (.reg j) v)] prog)
    (ok:Small b (max i j)) (size:Capped s a) (sm:Small b a) :
    Printed C I H prog σ s s pc (if s i≤s j then v else pc+1) 1:=by
  have room:Small b pc:=L.cap.down (by omega)
  refine .one (L.issue (i:=0) (show 0<1 by decide) (pc_val room)
    (op:=.le (.reg i) (.reg j) v) rfl ?_)
  change Next.step (if index (view σ s pc) i≤index (view σ s pc) j then _ else _)=_
  rw [index_at (ok.down (Nat.le_max_left _ _)) (sm.down (size _)),
      index_at (ok.down (Nat.le_max_right _ _)) (sm.down (size _)),stepped room]
  split <;>rfl

theorem Draw.compile (ev:Draw c' s t' k)
    (L:Lines b pc (emit c' pc) prog) (ports:Small b (peak c'))
    (size:Capped s a) (sm:Small b (a+k)) :
    Printed C I H prog σ s t' pc (pc+width c') k:=by
  induction ev generalizing a pc with
  | op s o=>
    change Lines _ _ [_] _ at L
    have room:Small b pc:=L.cap.down (by omega)
    exact .one (L.issue (i:=0) (show 0<1 by decide) (pc_val room)
      (op:=instr o) rfl (perform ports size (sm.down (by omega)) room))
  | @join s t u c d j k le _ il ir=>
    rw [emit] at L
    obtain ⟨a₀,a₁⟩:=Notify.segments L
    rw [span] at a₁
    rw [peak] at ports
    rw [width,←Nat.add_assoc]
    exact (il a₀ (ports.down (Nat.le_max_left _ _)) size (sm.down (by omega))).append
      (ir a₁ (ports.down (Nat.le_max_right _ _)) (le.boundary size) (sm.down (by omega)))
  | @done s c i j stop=>
    rw [emit] at L
    rw [peak] at ports
    have run:=select (C:=C) (I:=I) (σ:=σ) (H:=H) (Notify.segments L).1
      (ports.down (by omega)) size (sm.down (by omega))
    rw [ite_eq_left stop] at run
    exact run
  | @more s t u c i j l k go run _ il ir=>
    have ll:=L
    rw [emit] at ll
    obtain ⟨a₀,rest⟩:=Notify.segments ll
    obtain ⟨a₁,a₂⟩:=Notify.segments rest
    rw [span] at a₂
    have pick:=select (C:=C) (I:=I) (σ:=σ) (H:=H) a₀
      (ports.down (by rw [peak];omega)) size (sm.down (by omega))
    rw [ite_eq_right (by omega)] at pick
    exact ((pick.append (il a₁ (ports.down (by rw [peak];omega)) size
      (sm.down (by omega)))).append (move a₂)).append
      (ir L ports (run.boundary size) (sm.down (by omega)))
  | @yes s t c d i j l ok _ ih=>
    rw [emit] at L
    obtain ⟨a₀,rest⟩:=Notify.segments L
    obtain ⟨_,rest'⟩:=Notify.segments rest
    obtain ⟨_,a₂⟩:=Notify.segments rest'
    change Lines _ (pc+1+(emit d (pc+1)).length+1) _ _ at a₂
    rw [span,Nat.add_assoc pc 1,Nat.add_assoc pc _ 1] at a₂
    rw [peak] at ports
    have pick:=select (C:=C) (I:=I) (σ:=σ) (H:=H) a₀
      (ports.down (by omega)) size (sm.down (by omega))
    rw [ite_eq_left ok] at pick
    rw [width,←Nat.add_assoc pc]
    exact pick.append (ih a₂ (ports.down (by omega)) size (sm.down (by omega)))
  | @no s t c d i j l ok _ ih=>
    rw [emit] at L
    obtain ⟨a₀,rest⟩:=Notify.segments L
    obtain ⟨a₁,rest'⟩:=Notify.segments rest
    obtain ⟨a₂,_⟩:=Notify.segments rest'
    rw [span] at a₂
    rw [peak] at ports
    have pick:=select (C:=C) (I:=I) (σ:=σ) (H:=H) a₀
      (ports.down (by omega)) size (sm.down (by omega))
    rw [ite_eq_right (by omega)] at pick
    exact (pick.append (ih a₁ (ports.down (by omega)) size (sm.down (by omega)))).append (move a₂)

theorem reset (atPc:σ.pc.val=pc) : view σ (index σ) pc=σ:=by
  have hpc:idx b pc=σ.pc:=Fin.ext (by rw [←atPc];exact idx_eq σ.pc.isLt)
  have eq:(fun i:Ix b=>idx b (index σ i.val))=σ.ix:=by
    funext i
    have key:idx b i.val=i:=Fin.ext (idx_eq i.isLt)
    unfold index
    rw [key]
    exact Fin.ext (idx_eq (σ.ix i).isLt)
  unfold view
  rw [hpc,eq]

theorem realize (ev:Paint c' (index σ) t' k)
    (L:Lines b pc (emit c' pc) prog) (ports:Small b (peak c'))
    (start:σ.pc.val=pc) (size:Capped (index σ) a) (sm:Small b (a+k)) :
    ∃τ cost,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) cost ∧ cost≤k ∧
      τ.pc.val=pc+width c' ∧ (∀i,Small b i→index τ i=t' i) ∧ τ.data=σ.data ∧ τ.out=σ.out:=by
  obtain ⟨j,run,le⟩:=ev
  have e:=run.compile (σ:=σ) (C:=C) (I:=I) (H:=H) L ports size (sm.down (by omega))
  unfold Printed at e
  rw [reset start] at e
  have cap:=L.cap
  rw [span] at cap
  exact ⟨_,j,e,le,pc_val cap,fun i si=>index_at si (sm.down (Nat.le_trans (run.boundary size i)
    (by omega))),rfl,rfl⟩

#print axioms realize
#print axioms Draw.compile
#print axioms perform
#print axioms select
end WordAudit.Foreign.Weave
