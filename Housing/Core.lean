import Housing.Market

open Finset
namespace Housing
variable {A : Type} [Fintype A] {p q : Profile A} {x y : Equiv.Perm A} {t : A → ℕ}

omit [Fintype A] in
theorem Run.stable (h : Run p x t) : Core p x := by
  classical
  rintro s ⟨z,hz,weak,i,hi,strict⟩
  have sub : s.image z ⊆ s := image_subset_iff.mpr hz
  have eq := eq_of_subset_of_card_le sub (card_image_of_injective s z.injective).ge
  have bal : ∑ j ∈ s, t (z j) = ∑ j ∈ s, t j := by
    calc
      _ = ∑ j ∈ s.image z, t j := (sum_image z.injective.injOn).symm
      _ = _ := by rw [eq]
  apply (ne_of_lt (sum_lt_sum (s := s) (f := fun j => t (z j)) (g := t) ?_ ?_)) bal
  · intro j hj
    by_contra! bad
    have e := (p j).injective (le_antisymm (weak j hj) (h.best j _ bad.le))
    exact bad.ne ((congrArg t e).trans (h.same j)).symm
  · exact ⟨i,hi,lt_of_not_ge fun l => strict.not_ge (h.best i _ l)⟩

theorem core_nonempty (p : Profile A) : Core p (ttc p) := by
  obtain ⟨_,h⟩ := ttc_run p
  exact h.stable

theorem Core.efficient (hx : Core p x) : PE p x := by
  intro z hz
  ext i
  exact (p i).injective (le_antisymm (hz i) (le_of_not_gt fun bad =>
    hx univ ⟨z,fun _ _ => mem_univ _,fun j _ => hz j,i,mem_univ _,bad⟩))

theorem efficient (p : Profile A) : PE p (ttc p) := (core_nonempty p).efficient

/-- A core outcome after a profile change must preserve all batches
strictly before the first changed report. -/
theorem Run.prefix_fixed (h : Run p x t) (hy : Core q y) (k : ℕ)
    (agree : ∀ i, t i < k → p i = q i) :
    ∀ i, t i < k → x i = y i := by
  classical
  intro a ha
  by_contra ne
  let s := univ.filter fun i => x i ≠ y i
  obtain ⟨b,hb,m⟩ := s.exists_min_image t ⟨a,mem_filter.mpr ⟨mem_univ _,ne⟩⟩
  have bk := lt_of_le_of_lt (m a (mem_filter.mpr ⟨mem_univ _,ne⟩)) ha
  let c := univ.filter fun i => t i = t b
  have mem : ∀ i, i ∈ c ↔ t i = t b := by simp [c]
  have w : ∀ i ∈ c, q i (x i) ≤ q i (y i) := by
    intro i hi
    have ti := (mem i).mp hi
    rw [← agree i (ti ▸ bk)]
    apply h.best
    obtain ⟨j,e⟩ := x.surjective (y i)
    rw [← e,h.same,ti]
    by_contra! early
    have ej : x j = y j := by
      by_contra d
      exact early.not_ge (m j (mem_filter.mpr ⟨mem_univ _,d⟩))
    have ji := y.injective (ej.symm.trans e)
    exact early.ne (ji ▸ ti)
  have bc := (mem b).mpr rfl
  exact hy c ⟨x,fun i hi => (mem _).mpr ((h.same i).trans ((mem i).mp hi)),w,b,bc,
    lt_of_le_of_ne (w b bc) (fun e => (mem_filter.mp hb).2 ((q b).injective e))⟩

theorem Run.unique (h : Run p x t) (hy : Core p y) : x = y := by
  ext i
  exact h.prefix_fixed hy (t i + 1) (fun _ _ => rfl) i (Nat.lt_succ_self _)

theorem run_eq_ttc (h : Run p x t) : x = ttc p := h.unique (core_nonempty p)

theorem unique_core (p : Profile A) (y : Equiv.Perm A) : Core p y ↔ y = ttc p := by
  obtain ⟨_,h⟩ := ttc_run p
  exact ⟨fun hy => (h.unique hy).symm,fun e => e ▸ core_nonempty p⟩

theorem strategyproof : SP (ttc (A := A)) := by
  intro p q i same
  obtain ⟨t,h⟩ := ttc_run p
  apply h.best
  obtain ⟨j,e⟩ := (ttc p).surjective (ttc q i)
  rw [← e,h.same]
  by_contra! l
  have eq := h.prefix_fixed (core_nonempty q) (t i)
    (fun a ha => same a (fun eq => ha.ne (congrArg t eq))) j l
  exact l.ne (congrArg t ((ttc q).injective (eq.symm.trans e)))

end Housing
