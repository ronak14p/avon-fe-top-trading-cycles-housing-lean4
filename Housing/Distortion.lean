import Housing.Sharp

namespace Housing
noncomputable section
open Finset
variable {A : Type} [Fintype A] {p : Profile A} {x y : Equiv.Perm A}

/-- Twice the maximum excess cost at distance b+1. -/
def gap (n b : ℕ) := capacity n b - b - 2

theorem distortion {b : ℕ} (h : PE p x) (d : (diff x y).card = b+1) :
    2 * cost p x ≤ 2 * cost p y + gap (Fintype.card A) b ∧
    (2 * (Fintype.card A + 1)) * cost p x ≤
      (2 * (Fintype.card A + 1) + gap (Fintype.card A) b) * cost p y := by
  obtain ⟨a,l⟩ := frontier h d
  have u : 2 * cost p x ≤ 2 * cost p y + gap (Fintype.card A) b := by
    unfold gap
    omega
  refine ⟨u,?_⟩
  have m := Nat.mul_le_mul_left (Fintype.card A + 1) u
  have r := Nat.mul_le_mul_right (gap (Fintype.card A) b) l
  nlinarith only [m,r]

theorem capacity_bound {b n : ℕ} (h : b+1 ≤ n) : capacity n b ≤ n*(n-1)+b := by
  unfold capacity
  have eb : n-b+b = n := by omega
  have en : n-1+1 = n := by omega
  have le : b*b + 2*(b*(n-b)) ≤ n*(n-1)+b := by
    nlinarith only [Nat.zero_le ((n-b)*(n-b-1)),
      congrArg (fun k => k*n) en,congrArg (fun k => k*b) eb,
      congrArg (fun k => k*(n-b)) eb,congrArg (fun k => k*n) eb,
      congrArg (fun k => k*(n-b)) (show n-b-1+1 = n-b by omega)]
  omega

theorem global_rank {b : ℕ} (h : PE p x) (d : (diff x y).card = b+1) :
    2 * cost p x + 2 ≤ 2 * cost p y + Fintype.card A * (Fintype.card A - 1) ∧
    2 * cost p x ≤ Fintype.card A * cost p y := by
  have l := card_le_univ (diff x y)
  rw [d] at l
  obtain ⟨a,r⟩ := frontier h d
  have e := capacity_bound l
  have u : 2 * cost p x + 2 ≤ 2 * cost p y + Fintype.card A * (Fintype.card A - 1) := by omega
  refine ⟨u,?_⟩
  have lb : 2 ≤ Fintype.card A := by
    by_contra! small
    have : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have eq : x = y := Equiv.ext fun _ => Subsingleton.elim _ _
    simp [eq,diff] at d
  have v := Nat.mul_le_mul_left (Fintype.card A - 2) r
  have e1 : Fintype.card A - 1 + 1 = Fintype.card A := by omega
  have e2 : Fintype.card A - 2 + 2 = Fintype.card A := by omega
  nlinarith only [u,v,e2,congrArg (fun k => k * Fintype.card A) e1,
    congrArg (fun k => k * Fintype.card A) e2,congrArg (fun k => k * cost p y) e2]

/-- Give agent i physical house x(i), then name houses by their new owner. -/
def endowed (p : Profile A) (x : Equiv.Perm A) : Profile A :=
  fun i => x.toEmbedding.trans (p i)

theorem implement (h : SD p x) : ttc (endowed p x) = Equiv.refl _ := by
  obtain ⟨t,h⟩ := h
  symm
  apply run_eq_ttc (t := t)
  refine ⟨fun i => rfl,?_⟩
  intro i j l
  exact le_of_not_gt fun bad => l.not_gt (h i j bad)

omit [Fintype A] in
theorem transport (h : SD p y) (x : Equiv.Perm A) :
    SD (endowed p x) (y.trans x.symm) := by
  obtain ⟨t,h⟩ := h
  refine ⟨t,?_⟩
  intro i j l
  change p i (x (x.symm (y j))) < p i (x (x.symm (y i))) at l
  rw [x.apply_symm_apply,x.apply_symm_apply] at l
  exact h i j l

theorem transport_cost (p : Profile A) (x y : Equiv.Perm A) :
    cost (endowed p x) (y.trans x.symm) = cost p y := by
  unfold cost
  congr 1
  apply sum_congr rfl
  intro i _
  rw [loss_sum,loss_sum]
  apply sum_congr rfl
  intro j _
  change (if p i (x (x.symm (y j))) < p i (x (x.symm (y i))) then 1 else 0) = _
  rw [x.apply_symm_apply,x.apply_symm_apply]

theorem attain (hx : SD p x) (hy : SD p y) :
    ∃ q : Profile A, ∃ z, SD q z ∧ diff (ttc q) z = diff x y ∧
      cost q (ttc q) = cost p x ∧ cost q z = cost p y := by
  refine ⟨endowed p x,y.trans x.symm,transport hy x,?_,?_,transport_cost p x y⟩
  · rw [implement hx]
    ext i
    rw [mem_diff,mem_diff]
    change i ≠ x.symm (y i) ↔ _
    rw [← x.injective.ne_iff,x.apply_symm_apply]
  · rw [implement hx,← transport_cost p x x]
    simp

theorem both_directions {n : ℕ} (b : Fin (n+1)) (hb : b.val > 0) :
    (∃ p : Profile (Fin (n+1)), ∃ z, SD p z ∧ (diff (ttc p) z).card = b.val+1 ∧
      cost p z = n+2 ∧ 2 * cost p (ttc p) = 2*(n+2) + gap (n+1) b.val) ∧
    (∃ p : Profile (Fin (n+1)), ∃ z, SD p z ∧ (diff z (ttc p)).card = b.val+1 ∧
      cost p (ttc p) = n+2 ∧ 2 * cost p z = 2*(n+2) + gap (n+1) b.val) := by
  have g := good_cost b hb
  have v := bad_cost b
  have c : 2 + b.val ≤ capacity (n+1) b.val := by
    unfold capacity
    have h₁ := Nat.mul_le_mul_left b.val (show 1 ≤ n+1-b.val by omega)
    have h₂ := Nat.mul_le_mul_left b.val hb
    omega
  have a : 2 * cost (family b) (Equiv.refl _) = 2*(n+2) + gap (n+1) b.val := by
    unfold gap
    omega
  constructor
  · obtain ⟨p,z,h,d,l,r⟩ := attain (bad_sd b) (good_sd b)
    rw [changes b hb] at d
    exact ⟨p,z,h,by rw [d,Fin.card_Iic],r.trans g,by rw [l,a]⟩
  · obtain ⟨p,z,h,d,l,r⟩ := attain (good_sd b) (bad_sd b)
    have e : diff z (ttc p) = diff (Equiv.refl _) (rot b) := by
      ext i
      rw [mem_diff,ne_comm,← mem_diff,d,mem_diff,mem_diff,ne_comm]
    exact ⟨p,z,h,by rw [e,changes b hb,Fin.card_Iic],l.trans g,by rw [r,a]⟩

theorem endpoint (n : ℕ) : gap (n+1) n = (n+1)*n - 2 := by
  unfold gap capacity
  rw [Nat.add_sub_cancel_left,Nat.mul_one, Nat.add_mul, Nat.one_mul]
  omega

theorem sd_ttc_bounds {b : ℕ} (h : SD p x) (d : (diff x (ttc p)).card = b+1) :
    (2 * (Fintype.card A + 1)) * cost p x ≤
      (2 * (Fintype.card A + 1) + gap (Fintype.card A) b) * cost p (ttc p) ∧
    (2 * (Fintype.card A + 1)) * cost p (ttc p) ≤
      (2 * (Fintype.card A + 1) + gap (Fintype.card A) b) * cost p x := by
  have eq : diff (ttc p) x = diff x (ttc p) := by
    ext i
    rw [mem_diff,mem_diff,ne_comm]
  exact ⟨(distortion h.efficient d).2,
    (distortion (efficient p) ((congrArg card eq).trans d)).2⟩

end
end Housing
