import Housing.Core

/-! Minimal-counterexample proof following Sethuraman. -/
open Finset
namespace Housing
noncomputable section
open scoped Classical
variable {A : Type}

/-- Put a requested house first and the endowment second when different. -/
def request (r : A ↪ ℕ) (i a : A) : A ↪ ℕ where
  toFun j := if j = a then 0 else if j = i then 1 else r j + 2
  inj' := by
    intro j k h
    dsimp only at h
    split_ifs at h <;> first | exact r.injective (by omega) | grind
theorem request_score (r : A ↪ ℕ) (i a j : A) :
    request r i a j = if j = a then 0 else if j = i then 1 else r j + 2 := rfl


theorem request_top (r : A ↪ ℕ) (i a j : A)
    (h : request r i a j ≤ request r i a a) : j = a := by
  by_contra ne
  simp [request_score,ne] at h
  split at h <;> omega

variable [Fintype A] {f g : Rule A}

def size (p : Profile A) := ∑ i, p i i

theorem small_report (sf : SP f) (sg : SP g) (p : Profile A)
    (minim : ∀ q, size q < size p → f q = g q)
    (i : A) (better : p i (f p i) < p i (g p i)) : p i i ≤ 1 := by
  by_contra! large
  let q : Profile A := fun j => if j = i then request (p i) i (f p i) else p j
  have qi : q i = request (p i) i (f p i) := if_pos rfl
  have same : ∀ j, j ≠ i → q j = p j := fun _ hj => if_neg hj
  have li : q i i < p i i := by
    rw [qi]
    simp [request_score]
    split <;> omega
  have e := minim q (sum_lt_sum (f := fun j => q j j) (g := fun j => p j j)
    (by
      intro j _
      by_cases h : j = i
      · subst j; exact li.le
      · rw [same j h]) ⟨i,mem_univ _,li⟩)
  have h := sf q p i same
  rw [qi] at h
  have a := request_top _ _ _ _ h
  have b := sg p q i (fun j hj => (same j hj).symm)
  rw [← e,a] at b
  exact better.not_ge b

/-- In a minimal disagreement market at least one rule leaves
each disagreeing owner in place. -/
theorem stationary (rf : ∀ p, IR p (f p)) (rg : ∀ p, IR p (g p))
    (sf : SP f) (sg : SP g) (p : Profile A)
    (m : ∀ q, size q < size p → f q = g q) (i : A) :
    f p i = g p i ∨ f p i = i ∨ g p i = i := by
  have l := rf p i
  have r := rg p i
  rcases lt_trichotomy (p i (f p i)) (p i (g p i)) with h|h|h
  · have := small_report sf sg p m i h
    exact .inr (.inr ((p i).injective (by omega)))
  · exact .inl ((p i).injective h)
  · have := small_report sg sf p (fun q hq => (m q hq).symm) i h
    exact .inr (.inl ((p i).injective (by omega)))

/-- The owners who move only in x form a union of x-cycles. -/
theorem closed_moves {x y : Equiv.Perm A}
    (h : ∀ i, x i = y i ∨ x i = i ∨ y i = i)
    (i : A) (mi : x i ≠ i) (fi : y i = i) : y (x i) = x i := by
  let s := univ.filter fun j => x j ≠ j ∧ y j = j
  have sub : s.image x.symm ⊆ s := by
    apply image_subset_iff.mpr
    intro j hj
    obtain ⟨mj,fj⟩ := (mem_filter.mp hj).2
    have ne : x.symm j ≠ j := by
      intro e
      exact mj ((congrArg x e.symm).trans (x.apply_symm_apply j))
    have mv : x (x.symm j) ≠ x.symm j := by rw [x.apply_symm_apply]; exact ne.symm
    refine mem_filter.mpr ⟨mem_univ _,mv,?_⟩
    rcases h (x.symm j) with a|a|a
    · exact (ne (y.injective (a.symm.trans ((x.apply_symm_apply j).trans fj.symm)))).elim
    · contradiction
    · exact a
  have eq := eq_of_subset_of_card_le sub (card_image_of_injective _ x.symm.injective).ge
  have si : i ∈ s := mem_filter.mpr ⟨mem_univ _,mi,fi⟩
  obtain ⟨j,hj,e⟩ := mem_image.mp (eq.symm ▸ si : i ∈ s.image x.symm)
  rw [← e,x.apply_symm_apply]
  exact (mem_filter.mp hj).2.2

theorem splice {x y : Equiv.Perm A} {p : Profile A}
    (h : ∀ i, x i = y i ∨ x i = i ∨ y i = i)
    (rx : IR p x) (ry : IR p y) (px : PE p x) (py : PE p y) : x = y := by
  let z := fun i => if y i = i then x i else y i
  have inj : Function.Injective z := by
    have sep : ∀ i j, y i = i → y j ≠ j → x i ≠ y j := by
      intro i j fi mj e
      have fix : y (x i) = x i := by
        by_cases mi : x i = i
        · rwa [mi]
        · exact closed_moves h i mi fi
      rw [e] at fix
      exact mj (y.injective fix)
    intro i j e
    unfold z at e
    split_ifs at e with a b b
    · exact x.injective e
    · exact (sep i j a b e).elim
    · exact (sep j i b a e.symm).elim
    · exact y.injective e
  have ex : permOfInj z inj = x := by
    apply px
    intro i
    change p i (z i) ≤ _
    unfold z
    split
    · exact le_rfl
    · rename_i ne
      rcases h i with e|e|e
      · rw [e]
      · rw [e]; exact ry i
      · contradiction
  have ey : permOfInj z inj = y := by
    apply py
    intro i
    change p i (z i) ≤ _
    unfold z
    split
    · rename_i e; rw [e]; exact rx i
    · exact le_rfl
  exact ex.symm.trans ey

theorem ma (f : Rule A) :
    ((∀ p, IR p (f p)) ∧ (∀ p, PE p (f p)) ∧ SP f) ↔ f = ttc := by
  refine ⟨?_,fun e => e ▸ ⟨rational,efficient,strategyproof⟩⟩
  rintro ⟨r,b,s⟩
  funext p
  induction p using WellFounded.induction ((measure (size (A := A))).wf) with
  | h p ih =>
    exact splice (stationary r rational s strategyproof p ih) (r p) (rational p)
      (b p) (efficient p)

end
end Housing
