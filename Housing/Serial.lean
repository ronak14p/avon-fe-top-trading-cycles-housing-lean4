import Housing.Bounds

namespace Housing
open Finset
variable {A : Type} [Fintype A]

def Picks (p : Profile A) (t : A ↪ ℕ) (x : Equiv.Perm A) (k : ℕ) :=
  ∀ i, t i < k → ∀ j, p i (x j) < p i (x i) → t j < t i

theorem extend_picks (p : Profile A) (t : A ↪ ℕ) (k : ℕ) :
    ∃ x, Picks p t x k := by
  classical
  induction k with
  | zero => exact ⟨Equiv.refl _,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    obtain ⟨x,hx⟩ := ih
    by_cases e : ∃ i, t i = k
    · obtain ⟨a,ha⟩ := e
      let s := univ.filter fun j => k ≤ t j
      obtain ⟨b,hb,m⟩ := s.exists_min_image (fun j => p a (x j))
        ⟨a,mem_filter.mpr ⟨mem_univ _,ha.ge⟩⟩
      have kb := (mem_filter.mp hb).2
      let f := Equiv.swap a b
      have later : ∀ j, k ≤ t j → k ≤ t (f j) := by
        intro j hj
        by_cases ja : j = a
        · simpa [f,ja] using kb
        by_cases jb : j = b
        · simp [f,jb,ha]
        simpa [f,Equiv.swap_apply_of_ne_of_ne ja jb] using hj
      have early : ∀ j, t j < k → f j = j := fun j h =>
        Equiv.swap_apply_of_ne_of_ne (by rintro rfl; omega) (by rintro rfl; omega)
      refine ⟨f.trans x,?_⟩
      intro i hi j l
      change p i (x (f j)) < p i (x (f i)) at l
      by_cases d : t i < k
      · rw [early i d] at l
        have ll := hx i d (f j) l
        by_cases v : t j < k
        · rwa [early j v] at ll
        exact (ll.not_ge (d.le.trans (later j (by omega)))).elim
      · have ia : i = a := t.injective (by omega)
        subst i
        have fa : f a = b := Equiv.swap_apply_left _ _
        rw [fa] at l
        by_contra! v
        exact l.not_ge (m _ (mem_filter.mpr ⟨mem_univ _,later j (by omega)⟩))
    · exact ⟨x,fun i hi => hx i (lt_of_le_of_ne (Nat.le_of_lt_succ hi)
        (fun a => e ⟨i,a⟩))⟩

theorem serial_unique (p : Profile A) (t : A ↪ ℕ) :
    ∃! x : Equiv.Perm A, ∀ i j, p i (x j) < p i (x i) → t j < t i := by
  classical
  obtain ⟨x,hx⟩ := extend_picks p t (univ.sup t + 1)
  have h : ∀ i j, p i (x j) < p i (x i) → t j < t i :=
    fun i => hx i (Nat.lt_succ_of_le (le_sup (mem_univ i)))
  refine ⟨x,h,?_⟩
  intro y hy
  by_contra ne
  have hn : (diff y x).Nonempty := by
    by_contra bad
    exact ne (Equiv.ext fun i => by_contra fun d => bad ⟨i,(mem_diff i).mpr d⟩)
  obtain ⟨i,hi,m⟩ := (diff y x).exists_min_image t hn
  have before : ∀ j, t j < t i → y j = x j := by
    intro j l
    by_contra d
    exact l.not_ge (m j ((mem_diff j).mpr d))
  apply (mem_diff i).mp hi
  rcases lt_trichotomy (p i (y i)) (p i (x i)) with l|l|l
  · obtain ⟨j,e⟩ := x.surjective (y i)
    rw [← e] at l
    have ji := y.injective ((before j (h i j l)).trans e)
    rw [← e,ji]
  · exact (p i).injective l
  · obtain ⟨j,e⟩ := y.surjective (x i)
    rw [← e] at l
    have ji := x.injective ((before j (hy i j l)).symm.trans e)
    rw [← e,ji]

/-- Absence of a block that strictly improves every participating owner. -/
theorem shapley_scarf (p : Profile A) :
    ∃ x : Equiv.Perm A, ∀ (s : Finset A), s.Nonempty → ∀ y : Equiv.Perm A,
      (∀ i ∈ s, y i ∈ s) → ¬ ∀ i ∈ s, p i (y i) < p i (x i) := by
  refine ⟨ttc p,?_⟩
  rintro s ⟨i,hi⟩ y cl w
  exact core_nonempty p s ⟨y,cl,fun j hj => (w j hj).le,i,hi,w i hi⟩

end Housing
