import WordAuditSweepPath
namespace WordAudit.Sweep.Forest
open Lean.Grind ParityCode ParityPrice ParityMachine ParityRectRun
open ForestLine.Executable PortChart.Exit
open WordRAM WordRAM.Native WordRAM.Native.Low32 WordRAM.Ordinary
open Chrono.Tint (Reads load)
open RollCode (Tape pack)
open WordRAM.FieldCPU (state)
open WordRAM.FieldCPU.DonorScan.Deck (Site)
open WordBootGate (save)
open WordAudit.Pairs.Build (at8)
open WordAudit.Schur (field)
open WordWide (lit)
open Ingest (bit inc)
open Sweeper (Visit Pass lane)
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f N D B n pc r i j k m d:Nat} {X:Tape F} {ctrl:Ctrl F P} {H J:File b} {e:Expr}
  {h u₀:Mem b} {ρ:Env b}
  {C:Codec F f} {I:InputROM b f} {prog:List Native.Code}
  {u:Input F P} {sc:Scalars P} {s:Frontline F P} {w:Books P}
  {name:Nat→Nat} {xs ys zs path seen:List Nat}

structure Patch (u h:Mem b):Prop where
  gr:∀x,Small b x→∀y,Small b y→(x≠8∨y<30∨33<y)→∀z,get h .gram x y z=get u .gram x y z
  other:∀a,a≠.gram→h a=u a

theorem Patch.refl (h:Mem b):Patch h h:=⟨fun _ _ _ _ _ _=>rfl,fun _ _=>rfl⟩

def insert (h:Mem b) (d i v:Nat):=WordRAM.put h .gram 8 d i v

theorem Patch.keep (a:Patch u₀ h) (p:30≤d) (l:d≤33) (i v:Nat):
    Patch u₀ (insert h d i v):=by
  have f:Chrono.Frame h (insert h d i v) 8 d:=Chrono.Frame.id.put _ _
  refine ⟨?_,fun j ne=>(f.other _ ne).trans (a.other _ ne)⟩
  intro x sx y sy ne k
  exact (f.gr x sx y sy (by omega) k).trans (a.gr _ sx _ sy ne k)

theorem Patch.eq (a:Patch u₀ h) (c:Small b 66) (d:Nat) (m:d<30) (i:Nat):
    get h .gram 8 d i=get u₀ .gram 8 d i:=
  a.gr 8 (c.down (by decide)) d (c.down (by omega)) (by omega) i

theorem Patch.retain (p:Patch u₀ h) (c:Small b 66) (a:Installed u₀ N s name):
    Installed h N s name:=by
  have key:Chrono.Relay.parent h=Chrono.Relay.parent u₀:=by
    funext k;unfold Chrono.Relay.parent Chrono.Relay.key
    rw [p.eq c 4 (by decide)]
  refine ⟨⟨?_,?_,a.live.room⟩,?_,?_,?_,a.size,?_,?_⟩
  · intro k m;rw [p.eq c 4 (by decide)];exact a.live.toTable k m
  · rw [key];exact a.live.valid
  · intro i m
    unfold Chrono.Tint.Entry.view
    rw [p.eq c 19 (by decide)];exact a.wired i m
  · intro i m;rw [p.eq c 18 (by decide)];exact a.keys i m
  · intro i m;rw [p.eq c 15 (by decide)];exact a.plus i m
  · intro i m;rw [p.eq c 0 (by decide)];exact a.block i m
  intro i mi
  exact ⟨(p.eq c 12 (by decide) _).trans (a.view i mi).inv,
    (p.eq c 13 (by decide) _).trans (a.view i mi).fwd,
    (p.eq c 14 (by decide) _).trans (a.view i mi).row⟩

def Stack (h:Mem b):List Nat→Prop
  | []=>True
  | i::xs=>get h .gram 8 33 xs.length=i ∧ Stack h xs

structure Done (u₀ h:Mem b) (N:Nat) (xs:List Nat):Prop where
  patch:Patch u₀ h
  seen:∀i<N,get h .gram 8 32 i=bit (decide (i∈xs))
  row:∀k i:Nat,xs[k]?=some i→get h .gram 8 30 k=i

theorem Stack.keep (p:Stack h xs) (c:Small b 66) (n:d≠33) (i v:Nat):Stack (insert h d i v) xs:=by
  have f:Chrono.Frame h (insert h d i v) 8 d:=Chrono.Frame.id.put _ _
  induction xs with
  | nil=>trivial
  | cons k xs ih=>
    rw [Stack] at p ⊢
    rw [f.gr 8 (c.down (by decide)) 33 (c.down (by decide)) (by omega)]
    exact ⟨p.1,ih p.2⟩

theorem Stack.write {v:Nat} (p:Stack h xs) (c:Small b 66) (mi:Small b i) (mv:Small b v)
    (le:xs.length≤i):Stack (insert h 33 i v) xs:=by
  induction xs with
  | nil=>trivial
  | cons j xs ih=>
    rw [List.length_cons] at le
    rw [Stack] at p ⊢
    have sm:=mi.down (show xs.length≤i by omega)
    refine ⟨?_,ih p.2 (by omega)⟩
    unfold insert
    rw [read_put _ _ _ (c.down (by decide)) (c.down (by decide)) sm _ _ _ (nat_fits mv),
      ite_eq_right (by omega)];exact p.1

theorem push (a:Done u₀ h N xs) (p:Stack h path) (c:Small b 66) (mi:Small b i)
    (mp:Small b path.length):
    Done u₀ (insert h 33 path.length i) N xs ∧ Stack (insert h 33 path.length i) (i::path):=by
  have f:Chrono.Frame h (insert h 33 path.length i) 8 33:=Chrono.Frame.id.put _ _
  refine ⟨⟨a.patch.keep (by decide) (by decide) _ _,?_,?_⟩,?_,p.write c mp mi (Nat.le_refl _)⟩
  · intro j m;rw [f.gr 8 (c.down (by decide)) 32 (c.down (by decide)) (by decide),a.seen j m]
  · intro j k m;rw [f.gr 8 (c.down (by decide)) 30 (c.down (by decide)) (by decide),a.row j k m]
  unfold insert
  rw [read_put _ _ _ (c.down (by decide)) (c.down (by decide)) mp _ _ _ (nat_fits mi),
    ite_eq_left (by simp)]

#print axioms Patch.retain
#print axioms push
end WordAudit.Sweep.Forest
