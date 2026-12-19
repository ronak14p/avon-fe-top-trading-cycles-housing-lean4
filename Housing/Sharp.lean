import Housing.Rotation
import Housing.Ma
import Mathlib.Order.Interval.Finset.Fin

open Finset
namespace Housing
noncomputable section
variable {n : ℕ} (b : Fin (n+1))

def priority : Fin (n+1) ↪ ℕ where
  toFun i := if 0 < i.val ∧ i.val ≤ b.val then n + i.val else i.val
  inj' := by
    intro i j e
    dsimp only at e
    split_ifs at e <;> apply Fin.ext <;> omega

theorem pr (i : Fin (n+1)) :
    priority b i = if 0 < i.val ∧ i.val ≤ b.val then n + i.val else i.val := rfl

def family : Profile (Fin (n+1)) := fun i =>
  if i = 0 then request (priority b) b 0 else request (priority b) (rot b i) (rot b i)

theorem row {i : Fin (n+1)} (hi : i.val ≠ 0) (j : Fin (n+1)) :
    family b i j = if j = rot b i then 0 else priority b j + 2 := by
  have h : i ≠ 0 := fun e => hi (congrArg Fin.val e)
  simp [family,h,request_score]
  split <;> simp_all

theorem best_rot (i : Fin (n+1)) (hi : i.val ≠ 0) (j : Fin (n+1)) :
    family b i (rot b i) ≤ family b i j := by
  rw [row b hi,if_pos rfl]
  exact Nat.zero_le _

theorem edge (i j : Fin (n+1)) :
    family b i j < family b i i ↔
      i ∈ Ioc 0 b ∧ (j.val < i.val ∨ b.val < j.val) := by
  by_cases hi : i.val = 0
  · have he : i = 0 := Fin.ext hi
    simp [he,family,request_score]
  rw [row b hi,row b hi,pr,pr,mem_Ioc]
  have := rot_val b i
  have z : (0 : Fin (n+1)).val = 0 := rfl
  split_ifs at this <;> split_ifs <;> omega

theorem bad_sd : SD (family b) (Equiv.refl _) := by
  refine ⟨priority b,?_⟩
  intro i j l
  obtain ⟨m,d⟩ := (edge b i j).mp l
  rw [mem_Ioc] at m
  rw [pr,pr]
  split_ifs <;> omega

theorem good_sd : SD (family b) (rot b) := last_pick (best_rot b)

theorem changes (hb : b.val > 0) : diff (Equiv.refl _) (rot b) = Iic b := by
  ext i
  rw [mem_diff,mem_Iic,Equiv.refl_apply]
  have := rot_val b i
  split_ifs at this <;> omega

theorem good_cost (hb : b.val > 0) : cost (family b) (rot b) = n+1+1 := by
  unfold cost
  rw [Fintype.card_fin,sum_eq_single_of_mem 0 (mem_univ _)]
  · rw [loss_set,rot_zero]
    have e : (univ.filter fun j => family b 0 j < family b 0 b) = {0} := by
      ext j
      have ne : b ≠ 0 := fun e => hb.ne' (congrArg Fin.val e)
      simp [family,request_score,ne]
      split_ifs <;> simp_all
    rw [e,card_singleton]
  · intro i _ hi
    rw [loss_sum]
    exact sum_eq_zero fun j _ => if_neg (best_rot b i (fun e => hi (Fin.ext e)) _).not_gt

theorem bad_cost :
    2 * cost (family b) (Equiv.refl _) + b.val = 2 * (n+1) + capacity (n+1) b.val := by
  let s := Ioc 0 b
  let e := fun i j => if family b i j < family b i i then 1 else 0
  have c : s.card = b.val := by simp [s,Fin.card_Ioc]
  have inner : ∀ i ∈ s, ∀ j ∈ s, e i j + e j i + (if i = j then 1 else 0) = 1 := by
    intro i hi j hj
    change i ∈ Ioc 0 b at hi
    change j ∈ Ioc 0 b at hj
    simp only [e,edge,hi,hj,true_and]
    rw [mem_Ioc] at hi hj
    split_ifs <;> omega
  have outer : ∀ i ∈ s, ∀ j ∈ sᶜ, e i j = 1 := by
    intro i hi j hj
    apply if_pos
    apply (edge b i j).mpr
    refine ⟨hi,?_⟩
    simp only [s,mem_compl,mem_Ioc] at hi hj
    have z : (0 : Fin (n+1)).val = 0 := rfl
    omega
  have a := count_edges s e
  have l : (∑ i ∈ s, ∑ j ∈ s, (e i j + e j i + if i = j then 1 else 0)) =
      s.card*s.card := by
    apply sum_const_nat
    intro i hi
    simpa using sum_const_nat (m := 1) (inner i hi)
  have r : (∑ i ∈ s, ∑ j ∈ sᶜ, e i j) = s.card*sᶜ.card := by
    apply sum_const_nat
    intro i hi
    simpa using sum_const_nat (m := 1) (outer i hi)
  rw [l,r,card_compl,c,Fintype.card_fin] at a
  have reduce : (∑ i, loss (family b) (Equiv.refl _) i) = ∑ i ∈ s, ∑ j, e i j := by
    simp_rw [loss_sum,Equiv.refl_apply]
    apply (sum_subset (subset_univ s) ?_).symm
    intro i _ hi
    exact sum_eq_zero fun j _ => if_neg (fun h => hi ((edge b i j).mp h).1)
  unfold cost capacity
  rw [reduce,Fintype.card_fin]
  omega

end
end Housing
