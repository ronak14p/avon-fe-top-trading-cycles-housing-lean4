import Housing.Core

open Finset
namespace Housing
noncomputable section
open scoped Classical
variable {A : Type} [Fintype A] {p : Profile A} {x y : Equiv.Perm A}

/-- An SD transcript. No earlier picker leaves a preferable house for later. -/
def SD (p : Profile A) (x : Equiv.Perm A) :=
  ∃ t : A ↪ ℕ, ∀ i j, p i (x j) < p i (x i) → t j < t i

theorem SD.efficient (h : SD p x) : PE p x := by
  obtain ⟨t,h⟩ := h
  intro y w
  let z := y.trans x.symm
  have e : ∀ i, x (z i) = y i := fun i => x.apply_symm_apply _
  have down : ∀ i, z i ≠ i → t (z i) < t i := by
    intro i ne
    apply h
    rw [e]
    exact lt_of_le_of_ne (w i) fun eq => ne (x.injective ((e i).trans ((p i).injective eq)))
  ext i
  rw [← e i]
  by_cases ne : z i = i
  · rw [ne]
  apply False.elim
  have l : ∀ j ∈ univ, t (z j) ≤ t j := by
    intro j _
    by_cases d : z j = j
    · rw [d]
    exact (down j d).le
  exact (sum_lt_sum l ⟨i,mem_univ _,down i ne⟩).ne (z.sum_comp t)

/-- Zero-based ordinal loss. This counts houses, so gaps in scores do not matter. -/
def loss (p : Profile A) (x : Equiv.Perm A) (i : A) :=
  (univ.filter fun j => p i (x j) < p i (x i)).card

def cost (p : Profile A) (x : Equiv.Perm A) := Fintype.card A + ∑ i, loss p x i

def diff (x y : Equiv.Perm A) := univ.filter fun i => x i ≠ y i

theorem mem_diff (i : A) : i ∈ diff x y ↔ x i ≠ y i := by simp [diff]

theorem loss_sum (p : Profile A) (x : Equiv.Perm A) (i : A) :
    loss p x i = ∑ j, if p i (x j) < p i (x i) then 1 else 0 := by
  simp [loss,sum_boole]

theorem loss_set (p : Profile A) (x : Equiv.Perm A) (i : A) :
    loss p x i = (univ.filter fun j => p i j < p i (x i)).card := by
  rw [loss_sum]
  have e := Equiv.sum_comp x (fun j => if p i j < p i (x i) then 1 else 0 : A → ℕ)
  simpa only [sum_boole,Nat.cast_id] using e

theorem loss_lt (i : A) (h : p i (x i) < p i (y i)) : loss p x i < loss p y i := by
  rw [loss_set,loss_set]
  apply card_lt_card
  refine ⟨fun j hj => mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hj).2.trans h)⟩,?_⟩
  intro sub
  exact (lt_irrefl _) (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ (x i),h⟩))).2

omit [Fintype A] in
theorem no_pair (h : PE p x) (i j : A) (a : p i (x j) < p i (x i))
    (b : p j (x i) < p j (x j)) : False := by
  let y := (Equiv.swap i j).trans x
  have eq : y = x := by
    apply h
    intro k
    by_cases hi : k = i
    · simpa [y,hi] using a.le
    by_cases hj : k = j
    · simpa [y,hj] using b.le
    simp [y,Equiv.swap_apply_of_ne_of_ne hi hj]
  exact a.ne (congrArg (p i) (show x j = x i by simpa [y] using DFunLike.congr_fun eq i))

/-- Count directed comparisons internal to s twice and crossing comparisons once. -/
theorem count_edges [DecidableEq A] (s : Finset A) (e : A → A → ℕ) :
    2 * (∑ i ∈ s, ∑ j, e i j) + s.card =
      (∑ i ∈ s, ∑ j ∈ s, (e i j + e j i + if i = j then 1 else 0)) +
      2 * (∑ i ∈ s, ∑ j ∈ sᶜ, e i j) := by
  have split : (∑ i ∈ s, ∑ j, e i j) =
      (∑ i ∈ s, ∑ j ∈ s, e i j) + ∑ i ∈ s, ∑ j ∈ sᶜ, e i j := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => (sum_add_sum_compl s (e i)).symm
  have diag : (∑ i ∈ s, ∑ j ∈ s, if i = j then 1 else 0 : ℕ) = s.card := by
    rw [← mul_one s.card]
    apply sum_const_nat
    intro i hi
    simp [hi]
  simp only [sum_add_distrib,diag,split]
  rw [sum_comm (f := fun i j => e j i)]
  omega

def capacity (n b : ℕ) := b*b + 2*(b*(n-b))

theorem edge_bound (h : PE p x) (s : Finset A) :
    2 * (∑ i ∈ s, loss p x i) + s.card ≤ capacity (Fintype.card A) s.card := by
  let e := fun i j => if p i (x j) < p i (x i) then 1 else 0
  simp_rw [loss_sum]
  rw [count_edges s e]
  unfold capacity
  apply Nat.add_le_add
  · calc
      _ ≤ ∑ _i ∈ s, ∑ _j ∈ s, (1 : ℕ) := by
        apply sum_le_sum
        intro i _
        apply sum_le_sum
        intro j _
        by_cases hij : i = j
        · simp [e,hij]
        have := no_pair h i j
        simp only [e,if_neg hij]
        split_ifs <;> first | omega | exact (this (by assumption) (by assumption)).elim
      _ = _ := by simp
  · apply Nat.mul_le_mul_left
    calc
      _ ≤ ∑ _i ∈ s, ∑ _j ∈ sᶜ, (1 : ℕ) := by
        apply sum_le_sum
        intro i _
        apply sum_le_sum
        intro j _
        unfold e
        split <;> omega
      _ = _ := by simp [card_compl]

theorem prefers (h : PE p x) (ne : x ≠ y) : ∃ i, p i (x i) < p i (y i) := by
  by_contra! w
  exact ne (h y w).symm

/-- Cross-multiplied additive bound at distance b+1. -/
theorem frontier {b : ℕ} (h : PE p x) (d : (diff x y).card = b + 1) :
    2 * cost p x + b + 2 ≤ 2 * cost p y + capacity (Fintype.card A) b ∧
      Fintype.card A + 1 ≤ cost p y := by
  have ne : x ≠ y := by
    rintro rfl
    simp [diff] at d
  obtain ⟨a,ha⟩ := prefers h ne
  have mem : a ∈ diff x y := mem_filter.mpr ⟨mem_univ _,fun e => ha.ne (congrArg (p a) e)⟩
  let s := (diff x y).erase a
  have c : s.card = b := by simp [s,card_erase_of_mem mem,d]
  have sa : a ∈ sᶜ := by simp [s]
  have l := loss_lt a ha
  have comp : ∑ i ∈ sᶜ, loss p x i < ∑ i ∈ sᶜ, loss p y i := by
    refine sum_lt_sum ?_ ⟨a,sa,l⟩
    intro i hi
    by_cases ia : i = a
    · exact ia ▸ l.le
    have e : x i = y i := by
      by_contra bad
      exact (mem_compl.mp hi) (mem_erase.mpr ⟨ia,mem_filter.mpr ⟨mem_univ _,bad⟩⟩)
    rw [loss_set,loss_set,e]
  have u := edge_bound h s
  rw [c] at u
  unfold cost
  rw [← sum_add_sum_compl s,← sum_add_sum_compl s (loss p y)]
  omega

end
end Housing
