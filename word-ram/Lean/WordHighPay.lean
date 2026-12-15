import WordHighFetch
namespace WordRAM.Native
open Ordinary WordGram ParityCode ParityPrice Lean.Grind WordPairMachine
  WordForest25 ForestLine.Executable WordRelative WordRelative.Signed
open PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordOrbit WordRelative.Source WordRadixTrace WordTags 
open PortController (grand)
set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {T : TensorBlocks.Table} {a : Sheet F P}
  {b f m r w W : Nat} {H : File b} {σ : State b f}
  {C : Codec F f} {I : InputROM b f} {code : List Code}
  {V : Store} {M : Nat → Int} {dec : Coord→Option Nat}
  {h : Enabled T sc u a} {x : a.line.desk.s.Sender}
  {o y : Nat→Int} {i j k : Nat}



namespace Bias.Pay
open Alarm (bias halfTag Label Ground)
open Stitch (putAt before Resident)
open Linear (Rule RoomFor)
open WordClockMin (hgt role)
open WordSize (mainAxis maxPrice)
open WordBootAuxCPU (atPC)
open WordOrbit.Address (axes)
open Low32.Salary (parent)
open Reopen (tip)
variable {K n d : Nat} {D : File b}
  {post' : Sheet F P} {ok : Ready sc u a} {G E:PortLedger.Record} {bill:Bill}


open WordRelative.Signed (rawSource)
open Low32.Salary (amount cent formula)
variable {a₁:Sheet F P}



open Low32 (Const)
open Low32.Chrono (tracks)
open Low32.Chrono.Tint (number Reads load)
open Low32.Chrono.Relay (Live)
open Low32.Chrono.Tint.Photo (Archive shows)
open Low32.Ingest (bit dir)
open Account.Rise (see cursor seeRead prior readSame shown)
open WordWide (lit)
variable {N : Nat} {ρ:Env b} {h₀:Mem b}

open Low32.Chrono.Tint (iteE andE notE)
open Low32.Chrono (Present)
open Low32.Chrono.Tint.Photo (Taken)
open Raw.Affine (boss)
open Account.Rise (waiting same)
variable {final:Bool} {old now:Sheet F P}

open WordBootGate (save ownEnv)
open WordBootWeightAbs (compAt)
open Low32.Chrono.Tint.Station (access)
open Low32.Chrono.Double (read)

variable {V':Store} {M':Nat→Int} {J:File b} {l:Nat} {A:Nat→Nat}

theorem Case.basis (tr:Case sc u final old now):
    now.line.desk.shelf.B=old.line.desk.shelf.B:=by
  cases tr with
  | close _ => rfl
  | next q =>exact q.basis

def install: List Code:=[.compute false .outer transfer,.compute false .inner mutateSign]
def payment:=install++reprice
theorem sizePayment:payment.length=21:=rfl

structure Pool (H:File b) (sc:Scalars P) (u:Input F P) (old now:Sheet F P)
    (V:Store) (M:Nat→Int) (dec:Coord→Option Nat) (m N l:Nat) (A:Nat→Nat):Prop where
  photo:Taken H.main old N
  map:Current H.main N now
  live:Live H.main N now.line.desk.s
  sender:∀i,role old i=.plus→Label sc (Ground u) V M dec m (A i) (Raw.offset old i)
  origin:Focused sc u now V M dec m l
  sig:∀i,role old i=.plus→get H.main .gram 13 (i+1) 1=A i
  pin:get H.main .gram 13 0 1=l

theorem paymentAt (tr:Case sc u final old now) (en:Enabled T sc u old) (en':Enabled T sc u now)
    (wt:WordSize.Axis.Integers sc u W) (fit:maxPrice u W≤K)
    (cover:WordRoll.Covers dec (grand u))
    (s:Pool H sc u old now V M dec m N l A)
    (lim:i<N) (j:jobs final old now i=true) (space:Small b N) (bound:∀i∈axes old,i<N)
    (front tail:List Code) (pc:Small b (front.length+20))
    (tab:TripleTable H V M m r w K) (cfg:Published H i m)
    (room:RoomFor b 2 1 K w 1 1) (sm:Small b (m+1)):
    ∃D q V' M',Run C I (front++payment++tail) (atPC σ H front.length)
      (.step (atPC σ D (front.length+21))) q ∧ q≤1000+birthFee r w m ∧
      TripleTable D V' M' (m+1) r w K ∧ Published D i (m+1) ∧
      TipFrame H D i m ∧
      Label sc (Ground u) V' M' dec (m+1) m (now.book.p i) ∧
      Centers.Intact V M m V' M' := by
  obtain ⟨mi,pl,eq,_⟩:=tr.payable en j
  let src:=freshSource old now i
  let B:=save H .outer (src+1:Nat)
  let J:=save B .inner (Centers.sign (reverse old i))
  have cB:Const B.env:=⟨cfg.fixed.one,cfg.fixed.neg,cfg.fixed.space⟩
  have oldB:atReg B.env .old (i+1:Nat):=cfg.src
  have f₁:=fetch cfg.fixed cfg.src s.photo s.map.pin s.live lim tr en j space bound
  have f₂:=fetch cB oldB (H:=B) s.photo s.map.pin s.live lim tr en j space bound
  obtain ⟨k₁,g₁,q₁⟩:=f₁.1
  obtain ⟨k₂,g₂,q₂⟩:=f₂.2
  have ent (n:Nat) (hn:n<2):=WordBootCell.embedded front install (reprice++tail) n hn
  have t₀:=compAt (C:=C) (I:=I) (σ:=σ) (H:=H) (r:=.outer)
    (pc.down (by omega)) (ent 0 (by decide)) g₁ g₁.fits
  have t₁:=compAt (C:=C) (I:=I) (σ:=σ) (H:=B) (r:=.inner)
    (pc.down (by omega)) (ent 1 (by decide)) g₂ g₂.fits
  have active:Published J i m:=
    ⟨⟨cfg.src,cfg.dst,cfg.blk,cfg.dig⟩,cfg.fixed.one,cfg.fixed.neg,cfg.fixed.space⟩
  have table:TripleTable J V M m r w K:=⟨tab.br,tab.bw,tab.aux,tab.main,tab.norm,tab.size⟩
  have x:=((WordSize.localBound en'.big en'.even en'.legal wt en'.reached).1.raw i mi).mono fit
  obtain ⟨D,q,V',M',go,cost,tab',aq,fr,_,hit,good⟩:=atom (C:=C) (I:=I) (σ:=σ)
    en wt tr.basis pl eq (s.sender _ pl) s.origin cover x
    (front++install) tail (pc.down (by rw [List.length_append];change _+2+18≤_;omega))
    table active (ownEnv H .outer g₁.fits) (ownEnv B .inner g₂.fits) (s.sig _ pl) s.pin room sm
  have len:(front++install).length=front.length+2:=by rw [List.length_append];rfl
  rw [len] at go
  have sum:load transfer+load mutateSign+4≤1000:=by decide
  simp only [payment,List.append_assoc] at t₀ t₁ go ⊢
  exact ⟨D,_,V',M',.more t₀ (.more t₁ go),by omega,tab',aq,⟨fr.row,fr.other⟩,hit,good⟩

#print axioms paymentAt
end Bias.Pay
end WordRAM.Native
