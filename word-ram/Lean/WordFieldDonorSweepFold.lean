import WordFieldDonorPhaseBill
import WordFieldDonorHeritage

/-! Fold the contact archive's descending physical visits. The interface
is local to the fixed image: at positive counter it returns to the
same instruction with the predecessor counter; at zero it takes the
exit. It is not a producer or an algorithm correctness theorem. -/
namespace WordRAM.FieldCPU.DonorScan
open Lean.Grind WordRAM Ordinary Native ParityCode
open PortChart.Exit.RoundState.Rotor (Cursor)
open WordRAM.Native.Low32.Flat (fromCut)
open WordRAM.Native.Low32.Chrono.Tint.Archive (Chain Delta count)
open FiveBound (width)
open FiveStore (Store)
open RollKernel (Recipe)

set_option linter.unusedSectionVars false
set_option maxRecDepth 8500
set_option maxHeartbeats 2200000

structure KeepArchive {b : Nat} (h g : File b) : Prop where
  aux : g.aux=h.aux
  digit : g.main .digit=h.main .digit
  plane : ∀ p k : Nat,Small b p → p≠8 → p≠15 → ∀i,get g.main .gram p k i=get h.main .gram p k i

theorem KeepArchive.refl {b : Nat} (h : File b) : KeepArchive h h :=
  ⟨rfl,rfl,fun _ _ _ _ _ _=>rfl⟩

theorem KeepArchive.then {b : Nat} {a h g : File b} (u : KeepArchive a h) (v : KeepArchive h g) :
    KeepArchive a g :=
  ⟨v.aux.trans u.aux,v.digit.trans u.digit,fun p k hp h8 h15 i=>(v.plane p k hp h8 h15 i).trans (u.plane p k hp h8 h15 i)⟩

theorem KeepArchive.fromDelta {b j : Nat} {h g : File b}
    (same : g.aux=h.aux) (d : Delta h.main g.main j) : KeepArchive h g :=
  ⟨same,d.other .digit (by decide),fun p k hp h8 h15 i=>by
    have f : idx b (idx b k).val=idx b k := Fin.ext (idx_eq (idx b k).isLt)
    have q := d.gr p hp (idx b k).val (idx b k).isLt (.inl h15) (.inl h8) i
    unfold get at q
    rw [f] at q
    exact q⟩

theorem KeepArchive.allHigh {b : Nat} {h g : File b} (hold : KeepArchive h g)
    (small : Small b 13) (k i : Nat) :
    get g.main .gram 13 k i=get h.main .gram 13 k i :=
  hold.plane 13 k small (by decide) (by decide) i

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {c : Cursor sc u}
  {b f N n : Nat} {C : Codec F f} {I : InputROM b f} {prog : List Code}

/-- Local proof obligations for the stationary sweep. Permanent address
frames and the live numeric model may be included in ON; Chain advances
only one checked archive record at a time. -/
structure Visits (C : Codec F f) (I : InputROM b f) (prog : List Code)
    (c : Cursor sc u) (N n : Nat)
    (ON : List Nat→Nat→FiveStore.Store F→Machine b f→Prop)
    (OUT : List Nat→FiveStore.Store F→Machine b f→Prop)
    (charge : Nat→Nat→Nat) (exitCharge : Nat) where
  advance : ∀ {xs k S M}, Chain M.file.main N c xs (k+1) → ON xs (k+1) S M →
    ∃ (Y : Machine b f) (T : FiveStore.Store F) (l j p : Nat),
      Run C I prog M (.step Y) p ∧
      Chain Y.file.main N c (xs++[fromCut c k]) k ∧ ON (xs++[fromCut c k]) k T Y ∧
      KeepArchive M.file Y.file ∧ j*width n+FiveStore.width T≤FiveStore.width S+1 ∧
      l≤PortBill.physical n ∧ p≤charge l j
  finish : ∀ {xs S M}, Chain M.file.main N c xs 0 → ON xs 0 S M →
    ∃ Y p,Run C I prog M (.step Y) p ∧ Chain Y.file.main N c xs 0 ∧ OUT xs S Y ∧
      KeepArchive M.file Y.file ∧ p≤exitCharge

variable {ON : List Nat→Nat→FiveStore.Store F→Machine b f→Prop}
  {OUT : List Nat→FiveStore.Store F→Machine b f→Prop} {charge : Nat→Nat→Nat} {exitCharge : Nat}
  {xs : List Nat} {S : FiveStore.Store F} {M : Machine b f} {k : Nat}

theorem Visits.fold (v : Visits C I prog c N n ON OUT charge exitCharge)
    (check : Chain M.file.main N c xs k) (on : ON xs k S M) :
    ∃ (ys : List Nat) (T : FiveStore.Store F) (Y : Machine b f) (invoice : List (Nat×Nat)) (p : Nat),
      Run C I prog M (.step Y) p ∧ Chain Y.file.main N c ys 0 ∧ OUT ys T Y ∧
      KeepArchive M.file Y.file ∧ (invoice.length=k) ∧
      (∀e∈invoice,e.1≤PortBill.physical n) ∧
      PayWidth (width n) (FiveStore.width S) (invoice.map Prod.snd) (FiveStore.width T) ∧
      p≤exitCharge+(invoice.map (fun e=>charge e.1 e.2)).sum := by
  induction k generalizing xs S M with
  | zero =>
    obtain ⟨Y,p,run,data,out,keep,fee⟩:=v.finish check on
    exact ⟨xs,S,Y,[],p,run,data,out,keep,rfl,by simp,.done _,by simpa using fee⟩
  | succ k ih =>
    obtain ⟨Y,T,l,j,p,run,data,next,keep,w,bits,cost⟩:=v.advance check on
    obtain ⟨zs,B,Z,list,q,tail,endAt,out,frame,len,valid,credit,fee⟩:=ih data next
    refine ⟨zs,B,Z,(l,j)::list,p+q,run.append tail,endAt,out,keep.then frame,by simp [len],
      ?_,.step w credit,?_⟩
    · intro e me
      rcases List.mem_cons.mp me with rfl|keep
      · exact bits
      exact valid _ keep
    simp only [List.map_cons,List.sum_cons]
    omega

#print axioms Visits.fold
end WordRAM.FieldCPU.DonorScan
