import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

/-! Houses carry their original owner's name. Smaller scores are better.
A clock records a legal sequence of simultaneous cycle removals. -/
open Finset
namespace Housing
noncomputable section
abbrev Profile (A : Type) := A → (A ↪ ℕ)
abbrev Rule (A : Type) := Profile A → Equiv.Perm A
variable {A : Type}

def IR (p : Profile A) (x : Equiv.Perm A) := ∀ i, p i (x i) ≤ p i i

def PE (p : Profile A) (x : Equiv.Perm A) :=
  ∀ y : Equiv.Perm A, (∀ i, p i (y i) ≤ p i (x i)) → y = x

def SP (f : Rule A) :=
  ∀ (p q : Profile A) (i : A), (∀ j, j ≠ i → p j = q j) → p i (f p i) ≤ p i (f q i)

def Blocks (p : Profile A) (x : Equiv.Perm A) (s : Finset A) :=
  ∃ y : Equiv.Perm A, (∀ i ∈ s, y i ∈ s) ∧
    (∀ i ∈ s, p i (y i) ≤ p i (x i)) ∧ ∃ i ∈ s, p i (y i) < p i (x i)

def Core (p : Profile A) (x : Equiv.Perm A) := ∀ s, ¬ Blocks p x s

structure Run (p : Profile A) (x : Equiv.Perm A) (t : A → ℕ) : Prop where
  same : ∀ i, t (x i) = t i
  best : ∀ i j, t i ≤ t j → p i (x i) ≤ p i j

variable [Fintype A]

def permOfInj (f : A → A) (h : Function.Injective f) : Equiv.Perm A :=
  Equiv.ofBijective f ⟨h, Finite.surjective_of_injective h⟩

/-- Minimal nonempty forward-closed sets are directed cycles. -/
theorem cycle (p : Profile A) (s : Finset A) (hs : s.Nonempty) :
    ∃ (c : Finset A) (f : A → A), c ⊆ s ∧ c.Nonempty ∧
      (∀ i ∈ c, f i ∈ c) ∧ Set.InjOn f ↑c ∧
      ∀ i ∈ c, ∀ j ∈ s, p i (f i) ≤ p i j := by
  classical
  choose f hf hb using fun i => s.exists_min_image (p i) hs
  let u := s.powerset.filter fun c => c.Nonempty ∧ ∀ i ∈ c, f i ∈ c
  have su : s ∈ u := mem_filter.mpr ⟨mem_powerset.mpr (by exact Subset.rfl),
    hs, fun i _ => hf i⟩
  obtain ⟨c,hc,hm⟩ := u.exists_min_image card ⟨s,su⟩
  obtain ⟨hsub,hn,hh⟩ := mem_filter.mp hc
  have sc := mem_powerset.mp hsub
  have sub : c.image f ⊆ c := image_subset_iff.mpr hh
  have hu : c.image f ∈ u := mem_filter.mpr ⟨mem_powerset.mpr (sub.trans sc),
    hn.image _, fun i hi => mem_image_of_mem _ (sub hi)⟩
  exact ⟨c,f,sc,hn,hh,card_image_iff.mp (le_antisymm card_image_le (hm _ hu)),
    fun i _ => hb i⟩

/-- Recursive TTC on the remaining owners, fixing everyone outside. -/
theorem schedule (p : Profile A) (s : Finset A) :
    ∃ (x : Equiv.Perm A) (t : A → ℕ), (∀ i ∉ s, x i = i) ∧
      (∀ i ∈ s, x i ∈ s ∧ t (x i) = t i ∧ t i < s.card) ∧
      ∀ i ∈ s, ∀ j ∈ s, t i ≤ t j → p i (x i) ≤ p i j := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨c,f,cs,cn,hf,inj,top⟩ := cycle p s hs
      have lt := sdiff_ssubset cs cn
      obtain ⟨x,t,fix,hx,best⟩ := ih _ lt
      have left : ∀ i, i ∉ c → x i ∉ c := by
        intro i hi he
        have e := fix (x i) (fun h => (mem_sdiff.mp h).2 he)
        exact hi ((x.injective e) ▸ he)
      let g := fun i => if i ∈ c then f i else x i
      have gi : Function.Injective g := by
        intro i j e
        unfold g at e
        split_ifs at e with a b b
        · exact inj a b e
        · exact False.elim (left j b (e ▸ hf i a))
        · exact False.elim (left i a (e.symm ▸ hf j b))
        · exact x.injective e
      let d := fun i => if i ∈ c then 0 else t i + 1
      refine ⟨permOfInj g gi,d,?_,?_,?_⟩
      · intro i hi
        change g i = i
        exact (if_neg (fun h => hi (cs h))).trans (fix i (fun h => hi (mem_sdiff.mp h).1))
      · intro i hi
        change g i ∈ s ∧ d (g i) = d i ∧ d i < s.card
        by_cases a : i ∈ c
        · simp only [g,d,if_pos a,if_pos (hf i a)]
          exact ⟨cs (hf i a),trivial,card_pos.mpr hs⟩
        · obtain ⟨h,e,l⟩ := hx i (mem_sdiff.mpr ⟨hi,a⟩)
          simp only [g,d,if_neg a,if_neg (left i a)]
          exact ⟨(mem_sdiff.mp h).1,congrArg Nat.succ e,
            lt_of_le_of_lt (Nat.succ_le_of_lt l) (card_lt_card lt)⟩
      · intro i hi j hj h
        change p i (g i) ≤ _
        by_cases a : i ∈ c
        · simpa only [g,if_pos a] using top i a j hj
        · have b : j ∉ c := by
            intro b
            simp [d,a,b] at h
          simp only [d,if_neg a,if_neg b,Nat.add_le_add_iff_right] at h
          simpa only [g,if_neg a] using best i (mem_sdiff.mpr ⟨hi,a⟩) j
            (mem_sdiff.mpr ⟨hj,b⟩) h
    · refine ⟨Equiv.refl _,fun _ => 0,fun _ _ => rfl,?_,?_⟩ <;>
        intro i hi <;> exact (hs ⟨i,hi⟩).elim

theorem terminates (p : Profile A) :
    ∃ x t, Run p x t ∧ ∀ i, t i < Fintype.card A := by
  obtain ⟨x,t,_,h,b⟩ := schedule p univ
  exact ⟨x,t,⟨fun i => (h i (mem_univ i)).2.1,
    fun i j => b i (mem_univ i) j (mem_univ j)⟩,fun i => (h i (mem_univ i)).2.2⟩

def ttc : Rule A := fun p => (terminates p).choose

theorem ttc_run (p : Profile A) : ∃ t, Run p (ttc p) t :=
  let ⟨t,h,_⟩ := (terminates p).choose_spec
  ⟨t,h⟩

theorem valid (p : Profile A) : Function.Bijective (ttc p) := (ttc p).bijective

theorem rational (p : Profile A) : IR p (ttc p) := by
  obtain ⟨_,h⟩ := ttc_run p
  exact fun i => h.best i i le_rfl

end
end Housing
