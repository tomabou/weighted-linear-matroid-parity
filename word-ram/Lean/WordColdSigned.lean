import WordColdStock
import WordFieldSeedRestart
import WordGiftSnapshot
import WordGaugeClone
import WordGiftWatermark
import WordColdRows
import WordColdPad
import WordHighRooted
import WordTurnAccount
import WordRollStrip










namespace WordRAM.Native.Birth.Cold
open Ordinary ParityCode PortController WordBootWeightSpec WordGram
open WordSize Low32.Seed
open PortChart (Job)
open PortChart.Exit PortChart.Exit.RoundState.Rotor
open Lean.Grind
open Low32.Salary.Gather (desc)
open Stitch (putAt before Resident)
open WordRAM.Native.Dynamic (Exact Feed Same)
open WordWide (lit)
open WordRelative WordRelative.Signed WordRelative.Source
open WordPairMachine WordForest25 ForestLine.Executable WordRadixTrace WordTags
open Alarm (Ground Label)
open WordBootAuxCPU (atPC)
open WordOrbit.Address (axes)
open ParityPriceDigits (count)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7500

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x : Ctrl F P} {L : Nat→Int}
  {J : Job F P} {b f r w m i j n K s k l : Nat}
  {H D : File b} {M : Nat→Int} {V : Store} {v : Coord→Int} {z y : Int} {e d : Expr}


variable {C:Codec F f} {I:InputROM b f} {σ:State b f} {T:TensorBlocks.Table}
  {A:Sheet F P} {limit W base p N:Nat} {R:Nat→Nat} {Y:File b}


open WordAudit (blockWidth blockCount)
open Repack.Strip (blank)
open Consult.Roster (Slot)
open FieldCPU.Gift.Restore (highWidth highRows)
open Consult.Track.Flow.Grow (digits)
open Centers (Intact)


open Centers (Control Archived)
open Bias.Pay.Cycle (Rooted Fixed assignedAt)
open PortBill (physical)
open Reentry (ReadyFile)

open Bias.Account
open Low32.Chrono (Present)
open Low32.Chrono.Tint.Marker (Stored)
open Low32.Salary.Roster.Journal (Placed)
open Consult.Track.Flow (Flags)
open Consult.Track.Flow.Grow (Standing preserveFlags)
open Consult.Track.Flow.Fuse.Counter (Numbers)
open Bias.Pay.Cycle (ArchiveFrame donor labelAtRow)
open Consult.Cross (Light)
open WordOrbit.Raw (plus)

variable {top:Nat}

def program (pc:Nat) := build pc++Seeds.block (pc+68)
theorem lengthProgram (pc:Nat):(program pc).length=116:=by
  rw [program,List.length_append,sizeBuild]
  rfl

theorem Keep.follow (fr:Keep H.main D.main) (sm:Small b 66) (kept:Seeds.Kept D Y):Keep H.main Y.main:=by
  refine ⟨?_,?_⟩
  · intro i si j sj h
    exact (kept _ (sm.down (by decide)) _ si _ sj (by omega)).trans (fr.rows _ si _ sj h)
  intro p sp ne i j
  have q:=kept _ sp (idx b i).val (idx b i).isLt _ (idx b j).isLt (.inl ne)
  refine Eq.trans ?_ (fr.matrix _ sp ne i j)
  unfold get at q
  rwa [show idx b (idx b i).val=idx b i from Fin.ext (idx_eq (idx b i).isLt),
       show idx b (idx b j).val=idx b j from Fin.ext (idx_eq (idx b j).isLt)] at q

theorem bounded (en:Enabled T sc u A):total u+2*(plus A).length≤46*grand u+2:=by
  obtain ⟨ok,_,_,_,_,act⟩:=en.reached.authorized
  have dim : (axes A).length≤6*grand u:=(ok.state.bounded act).2
  have len:(plus A).length≤(axes A).length:=List.length_filter_le _ _
  have eq:=totalColumns u en.even
  have pos:1≤grand u:=by have:=en.big;unfold grand;omega
  have ⟨_,le,_,sq⟩:=WordAudit.blockDims pos
  have ss:=le_trans (Nat.mul_le_mul_right _ le) sq
  unfold total row start shift
  omega

structure Goods (T:TensorBlocks.Table) (sc:Scalars P) (u:Input F P)
    (a:Sheet F P) (H D:File b) (V:Store) (M:Nat→Int) (m K top:Nat):Prop where
  cfg:ReadyFile D m
  live:Standing D sc u a V M m (row u)
  root:Rooted T sc u a V M m D
  bank:Light D sc u a V M m (highRows u) (highWidth u) K (donor D.main (row u)) (labelAtRow D.main 0)
  flags:Flags D.main (physical u.n) a.line.desk
  mark:Stored D.main a.line
  nums:Numbers D.main a top
  lim:m≤46*grand u+2
  frame:Keep H.main D.main

theorem Keep.flags (fr:Keep H.main D.main) (sm:Small b 66) (flag:Flags H.main N A.line.desk):
    Flags D.main N A.line.desk:=
  preserveFlags flag (fun k _ _=>fr.matrix _ (sm.down (by decide)) (by decide) k)

theorem Keep.placed (fr:Keep H.main D.main) (sm:Small b 66) (ord:Placed H.main A):
    Placed D.main A:=by
  have k:=fr.matrix 14 (sm.down (by decide)) (by decide)
  have s:=fr.matrix 5 (sm.down (by decide)) (by decide)
  exact ⟨fun j mj=>(k _ _).trans (ord.left _ mj),fun j mj=>(k _ _).trans (ord.right _ mj),
      fun j mj=>(k _ _).trans (ord.keys _ mj),(s _ _).trans ord.count⟩
#print axioms Keep.follow
#print axioms bounded
end WordRAM.Native.Birth.Cold












namespace WordRAM.Native.Birth.Cold
open Ordinary ParityCode PortController WordBootWeightSpec WordGram
open WordSize Low32.Seed
open PortChart (Job)
open PortChart.Exit PortChart.Exit.RoundState.Rotor
open Lean.Grind
open Low32.Salary.Gather (desc)
open Stitch (putAt before Resident)
open WordRAM.Native.Dynamic (Exact Feed Same)
open WordWide (lit)
open WordRelative WordRelative.Signed WordRelative.Source
open WordPairMachine WordForest25 ForestLine.Executable WordRadixTrace WordTags
open Alarm (Ground Label)
open WordBootAuxCPU (atPC)
open WordOrbit.Address (axes)
open ParityPriceDigits (count)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7500

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x : Ctrl F P} {L : Nat→Int}
  {J : Job F P} {b f r w m i j n K s k l : Nat}
  {H D : File b} {M : Nat→Int} {V : Store} {v : Coord→Int} {z y : Int} {e d : Expr}


variable {C:Codec F f} {I:InputROM b f} {σ:State b f} {T:TensorBlocks.Table}
  {A:Sheet F P} {limit W base p N:Nat} {R:Nat→Nat} {Y:File b}


open WordAudit (blockWidth blockCount)
open Repack.Strip (blank)
open Consult.Roster (Slot)
open FieldCPU.Gift.Restore (highWidth highRows)
open Consult.Track.Flow.Grow (digits)
open Centers (Intact)


open Centers (Control Archived)
open Bias.Pay.Cycle (Rooted Fixed assignedAt)
open PortBill (physical)
open Reentry (ReadyFile)

open Bias.Account
open Low32.Chrono (Present)
open Low32.Chrono.Tint.Marker (Stored)
open Low32.Salary.Roster.Journal (Placed)
open Consult.Track.Flow (Flags)
open Consult.Track.Flow.Grow (Standing preserveFlags)
open Consult.Track.Flow.Fuse.Counter (Numbers)
open Bias.Pay.Cycle (ArchiveFrame donor labelAtRow)
open Consult.Cross (Light)
open WordOrbit.Raw (plus)

variable {top:Nat}
def price (u:Input F P):=4000000*(grand u*highWidth u)
def spent (u:Input F P) (A:Sheet F P) := overhead u+14+170*physical u.n+(plus A).length*price u

theorem signed (ok:Good T sc u (boot T sc u)) (en:Enabled T sc u (seed ok).x)
    (orig:First ok L limit H) (dir:Directory H.main u (seed ok).x)
    (input:weightsOK u sc L) (le:limit≤K) {B:Nat} (caps:∀j,(Launch.ext u L j).natAbs≤B)
    (bound:2*B≤K) (safe:Linear.RoomFor b 6 1 K (highWidth u) 1 1)
    (room:Seeds.Room b (highWidth u) K (highRows u) (2000*grand u+10) (price u))
    (ints:WordSize.Axis.Integers sc u W) (max:2*maxPrice u W≤K)
    (num:Probe.index σ 19=physical u.n) (wide:Small b 66) (size:Small b (physical u.n+1))
    (flag:Flags H.main (physical u.n) (seed ok).x.line.desk)
    (mark:Stored H.main (seed ok).x.line)
    (act:Present H.main (physical u.n) (axes (seed ok).x))
    (ord:Placed H.main (seed ok).x) (nums:Numbers H.main (seed ok).x top)
    (front tail:List Code) (pc:Small b (front.length+115)):
    ∃D z V M m,Run C I (front++program front.length++tail) (atPC σ H front.length)
       (.step (atPC σ D (front.length+116))) z ∧ z≤spent u (seed ok).x ∧
       Goods T sc u (seed ok).x H D V M m K top:=by
  let p:=front++build front.length
  have eq:p.length=front.length+68:=by rw [List.length_append,sizeBuild]
  have len:=bounded en
  obtain ⟨D,z,V,M,r₀,c₀,tb,ready,fr,rows,root,dirs,pin⟩:=buildAt (C:=C) (I:=I) (σ:=σ)
    ok en orig dir input le caps bound safe room.full (room.cap.down (by omega)) num wide size
    front (Seeds.block p.length++tail) (pc.down (by omega))
  have flags:=fr.flags (A:=(seed ok).x) wide flag
  have presence:Present D.main (physical u.n) (axes (seed ok).x):=by
    intro i hi
    rw [fr.matrix 8 (wide.down (by decide)) (by decide)]
    exact act i hi
  have source:=offer ok dirs pin rows (Seeds.tag presence flags.role)
  obtain ⟨E,d,V',M',r₁,c₁,ready',tab,log,data,kept⟩:=Seeds.loadFrom (C:=C) (I:=I)
    p tail (pc.down (by omega)) en ints (Virtual.Feed.validDigits u) max num room ready tb source
    (fun _ h=>nomatch h) (by omega)
  have f:=fr.follow wide kept
  let m:=total u+2*(plus (seed ok).x).length
  have l:total u≤m:=Nat.le_add_right _ _
  have fresh:=root.move (ArchiveFrame.kept kept wide) data l
  have e:get E.main .gram 13 0 1=row u:=
    (kept _ (wide.down (by decide)) _ (wide.down (by decide)) _ (wide.down (by decide))
      (.inr (.inl rfl))).trans pin
  have live:=fresh.standing en log (rows.keep data l).focus e
  have index:=Low32.Chrono.seedIndex ok E.main (physical u.n)
  rw [eq] at r₀ r₁
  simp only [program,p,List.append_assoc] at r₀ r₁ ⊢
  refine ⟨_,_,_,_,m,r₀.append r₁,by unfold spent;omega,ready',live,fresh,
    Light.ofLedger tab live (f.placed wide ord) index,f.flags (A:=(seed ok).x) wide flag,
    fun i hi=>(f.matrix 8 (wide.down (by decide)) (by decide) _ _).trans (mark i hi),?_,len,f⟩
  exact ⟨(f.rows 0 (wide.down (by decide)) 6 (wide.down (by decide)) (by decide)).trans nums.topAt,
    (f.rows 0 (wide.down (by decide)) 7 (wide.down (by decide)) (by decide)).trans nums.basis,
    (f.rows 0 (wide.down (by decide)) 8 (wide.down (by decide)) (by decide)).trans nums.reals⟩
#print axioms signed
end WordRAM.Native.Birth.Cold
