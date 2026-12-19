import Housing.Distortion

namespace Housing
open Finset
variable {A : Type} [Fintype A] {p : Profile A} {x y : Equiv.Perm A}

/-- Positive Borda points, from n down to one. -/
noncomputable def welfare (p : Profile A) (x : Equiv.Perm A) :=
  Fintype.card A * (Fintype.card A + 1) - cost p x

theorem triangular (h : PE p x) :
    2 * cost p x ≤ Fintype.card A * (Fintype.card A + 1) := by
  have e := edge_bound h univ
  rw [card_univ,capacity,Nat.sub_self,Nat.mul_zero,Nat.mul_zero,add_zero] at e
  unfold cost
  rw [Nat.mul_add _ _ 1,Nat.mul_one]
  omega

theorem complement (h : PE p x) :
    welfare p x + cost p x = Fintype.card A * (Fintype.card A + 1) := by
  have := triangular h
  unfold welfare
  omega

theorem welfare_bound {b : ℕ} (hx : PE p x) (hy : PE p y)
    (d : (diff x y).card = b+1) :
    2 * welfare p y ≤ 2 * welfare p x + gap (Fintype.card A) b ∧
    Fintype.card A * welfare p y ≤ 2 * (Fintype.card A - 1) * welfare p x := by
  have u := (distortion hx d).1
  have g := (global_rank hx d).1
  have l := triangular hx
  have ex := complement hx
  have ey := complement hy
  refine ⟨by omega,?_⟩
  let n := Fintype.card A
  have low : 2 ≤ n := by
    by_contra! small
    have : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have eq : x = y := Equiv.ext fun _ => Subsingleton.elim _ _
    simp [eq,diff] at d
  have lower : n*(n+1) ≤ 2*welfare p x := by unfold n; omega
  have upper : 2*welfare p y + 2 ≤ 2*welfare p x + n*(n-1) := by unfold n; omega
  have a := Nat.mul_le_mul_left n upper
  have c := Nat.mul_le_mul_left (n-2) lower
  have e1 : n-1+1 = n := by omega
  have e2 : n-2+2 = n := by omega
  change n * _ ≤ 2 * (n-1) * _
  nlinarith only [a,c,congrArg (fun k => k*(n*n)) e1,
    congrArg (fun k => k*(n*n)) e2,congrArg (fun k => k*n) e2,
    congrArg (fun k => k*welfare p x) e1,congrArg (fun k => k*welfare p x) e2]

theorem welfare_endpoint {n : ℕ} (h : 0 < n) :
    (∃ p : Profile (Fin (n+1)), ∃ z, SD p z ∧
      2*welfare p (ttc p) = (n+1)*(n+2) ∧ welfare p z = (n+1)^2-1) ∧
    (∃ p : Profile (Fin (n+1)), ∃ z, SD p z ∧
      2*welfare p z = (n+1)*(n+2) ∧ welfare p (ttc p) = (n+1)^2-1) := by
  obtain ⟨⟨p,x,s,_,u,v⟩,⟨q,y,t,_,j,k⟩⟩ := both_directions (Fin.last n) h
  rw [Fin.val_last,endpoint] at v k
  have low : 2 ≤ (n+1)*n := by nlinarith
  have a : (n+1)*(n+2) = (n+1)*n+2*(n+1) := by nlinarith
  have c : (n+1)^2 = (n+1)*n+(n+1) := by nlinarith
  refine ⟨⟨p,x,s,?_⟩,⟨q,y,t,?_⟩⟩ <;>
    simp only [welfare,Fintype.card_fin,show n+1+1 = n+2 by rfl] <;> omega

theorem rank_range (p : Profile A) (x : Equiv.Perm A) (i : A) :
    loss p x i + 1 ≤ Fintype.card A := by
  apply Nat.succ_le_of_lt
  unfold loss
  apply card_lt_card
  refine ⟨filter_subset _ _,?_⟩
  intro sub
  exact (lt_irrefl _) (mem_filter.mp (sub (mem_univ i))).2

theorem individual {n : ℕ} (h : 0 < n) :
    ∃ p : Profile (Fin (n+1)), ∃ z, SD p z ∧
      loss p (ttc p) (Fin.last n) = n ∧ loss p z (Fin.last n) = 0 := by
  let b := Fin.last n
  have v : b.val = n := rfl
  have z : (0 : Fin (n+1)).val = 0 := rfl
  have run : Run (family b) (Equiv.refl _) (priority b) := by
    refine ⟨fun _ => rfl,?_⟩
    intro i j l
    apply le_of_not_gt
    intro bad
    obtain ⟨m,d⟩ := (edge b i j).mp bad
    rw [mem_Ioc] at m
    rw [pr,pr] at l
    split_ifs at l <;> omega
  refine ⟨family b,rot b,good_sd b,?_,?_⟩
  · rw [← run_eq_ttc run]
    have e : (univ.filter fun j => family b b j < family b b b) = univ.erase b := by
      ext j
      simp only [mem_filter,mem_univ,true_and,edge,mem_Ioc,mem_erase,and_true]
      omega
    change (univ.filter fun j => family b b j < family b b b).card = n
    rw [e,card_erase_of_mem (mem_univ _),card_fin]
    exact Nat.add_sub_cancel _ _
  · rw [loss_sum]
    exact sum_eq_zero fun j _ => if_neg (best_rot b b (by omega) _).not_gt

end Housing
