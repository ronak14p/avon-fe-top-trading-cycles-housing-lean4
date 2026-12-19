import Housing.Rotation
import Housing.Ma
import Mathlib.Order.Interval.Finset.Fin

namespace Housing
noncomputable section
open Finset
variable {A : Type} [Fintype A] {p : Profile A} {x : Equiv.Perm A}

theorem block_size (r : IR p x) (h : PE p x) (s : Finset A) (w : Blocks p x s) :
    2 ≤ s.card ∧ s.card < Fintype.card A := by
  obtain ⟨y,closed,weak,i,hi,l⟩ := w
  constructor
  · have ne : i ≠ y i := by
      intro e
      rw [← e] at l
      exact l.not_ge (r i)
    exact one_lt_card.mpr ⟨i,hi,y i,closed i hi,ne⟩
  · apply card_lt_card
    refine ⟨subset_univ _,?_⟩
    intro sub
    have eq := h y (fun j => weak j (sub (mem_univ _)))
    exact l.ne (congrArg (fun z : Equiv.Perm A => p i (z i)) eq)

theorem detectable (r : IR p x) (h : PE p x) (ne : x ≠ ttc p) :
    ∃ s, Blocks p x s ∧ 2 ≤ s.card ∧ s.card < Fintype.card A := by
  have k := mt (unique_core p x).mp ne
  unfold Core at k
  push Not at k
  obtain ⟨s,w⟩ := k
  exact ⟨s,w,block_size r h s w⟩

variable {n : ℕ}

/-- All positive indices want the preceding house. Zero wants b, then n. -/
def chain (b : Fin (n+1)) : Profile (Fin (n+1)) := fun i =>
  if i = 0 then request (priorityBase n) (Fin.last n) b
  else request (priorityBase n) i (rot (Fin.last n) i)
where
  priorityBase (m : ℕ) : Fin (m+1) ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩

theorem chain_top (b i : Fin (n+1)) (hi : i.val ≠ 0) (j : Fin (n+1)) :
    chain b i (rot (Fin.last n) i) ≤ chain b i j := by
  have ne : i ≠ 0 := fun e => hi (congrArg Fin.val e)
  simp [chain,ne,request_score]

theorem chain_ir (b : Fin (n+1)) (hb : 0 < b.val) (lt : b.val < n) :
    IR (chain b) (rot (Fin.last n)) := by
  intro i
  by_cases hi : i.val = 0
  · have e : i = 0 := Fin.ext hi
    have ne : Fin.last n ≠ b := fun h => lt.ne (congrArg Fin.val h.symm)
    have nz : (0 : Fin (n+1)) ≠ b := fun h => hb.ne (congrArg Fin.val h)
    have z : (0 : Fin (n+1)) ≠ Fin.last n := fun h =>
      (lt_trans hb lt).ne (congrArg Fin.val h)
    rw [e,rot_zero]
    simp [chain,request_score,ne,nz,z]
  exact chain_top b i hi _

theorem chain_block (b : Fin (n+1)) (lt : b.val < n) :
    Blocks (chain b) (rot (Fin.last n)) (Iic b) := by
  have z : (0 : Fin (n+1)).val = 0 := rfl
  have ne : Fin.last n ≠ b := fun h => lt.ne (congrArg Fin.val h.symm)
  have gain : chain b 0 (rot b 0) < chain b 0 (rot (Fin.last n) 0) := by
    simp [chain,request_score,rot_zero,ne]
  refine ⟨rot b,?_,?_,0,mem_Iic.mpr (by omega),gain⟩
  · intro i hi
    rw [mem_Iic] at hi ⊢
    have := rot_val b i
    split_ifs at this <;> omega
  · intro i hi
    rw [mem_Iic] at hi
    by_cases e : i.val = 0
    · rw [show i = 0 from Fin.ext e]; exact gain.le
    have eq : rot b i = rot (Fin.last n) i := by
      apply Fin.ext
      rw [rot_val,rot_val,Fin.val_last]
      split_ifs <;> omega
    rw [eq]

theorem chain_gain (b : Fin (n+1)) (lt : b.val < n) (y : Equiv.Perm (Fin (n+1)))
    (i : Fin (n+1)) (l : chain b i (y i) < chain b i (rot (Fin.last n) i)) :
    i = 0 ∧ y 0 = b := by
  have z : i = 0 := by
    apply Fin.ext
    by_contra d
    exact l.not_ge (chain_top b i d _)
  subst i
  have ne : Fin.last n ≠ b := fun h => lt.ne (congrArg Fin.val h.symm)
  have e : y 0 = b := by
    by_contra bad
    simp [chain,rot_zero,request_score,ne,bad] at l
    split at l <;> omega
  exact ⟨rfl,e⟩

theorem chain_forced (b : Fin (n+1)) (lt : b.val < n) (s : Finset (Fin (n+1)))
    (w : Blocks (chain b) (rot (Fin.last n)) s) : Iic b ⊆ s := by
  obtain ⟨y,cl,weak,i,hi,l⟩ := w
  obtain ⟨rfl,e⟩ := chain_gain b lt y i l
  have sb : b ∈ s := e ▸ cl 0 hi
  have all : ∀ k : ℕ, ∀ j : Fin (n+1), j.val + k = b.val → j ∈ s := by
    intro k
    induction k with
    | zero =>
      intro j hj
      have jb : j = b := Fin.ext (by omega)
      exact jb ▸ sb
    | succ k ih =>
      intro j hj
      let a : Fin (n+1) := ⟨j.val+1,by omega⟩
      have va : a.val = j.val+1 := rfl
      have ha := ih a (by omega)
      have eq := (chain b a).injective
        (le_antisymm (weak a ha) (chain_top b a (by omega) _))
      have stepEq : rot (Fin.last n) a = j := by
        apply Fin.ext
        rw [rot_val,va,Fin.val_last,if_neg (Nat.succ_ne_zero _),if_pos (by omega)]
        exact Nat.add_sub_cancel _ _
      rw [← stepEq,← eq]
      exact cl _ ha
  intro j hj
  rw [mem_Iic] at hj
  exact all (b.val-j.val) j (by omega)

theorem chain_only (b : Fin (n+1)) (lt : b.val < n) (s : Finset (Fin (n+1)))
    (w : Blocks (chain b) (rot (Fin.last n)) s) : s = Iic b := by
  have sub := chain_forced b lt s w
  obtain ⟨y,cl,weak,i,hi,l⟩ := w
  obtain ⟨rfl,e⟩ := chain_gain b lt y i l
  apply Subset.antisymm _ sub
  intro a ha
  rw [mem_Iic]
  by_contra! gt
  let u := s.filter fun j => b < j
  obtain ⟨j,hj,m⟩ := u.exists_min_image Fin.val ⟨a,mem_filter.mpr ⟨ha,gt⟩⟩
  obtain ⟨js,bj⟩ := mem_filter.mp hj
  have nz : j.val ≠ 0 := by omega
  have nz' : j ≠ 0 := fun h => nz (congrArg Fin.val h)
  have eq := (chain b j).injective
    (le_antisymm (weak j js) (chain_top b j nz _))
  have v : (y j).val = j.val-1 := by
    rw [eq,rot_val,if_neg nz,if_pos (show j.val ≤ (Fin.last n).val by rw [Fin.val_last]; omega)]
  have d : y j ≠ b := fun h => nz' (y.injective (h.trans e.symm))
  have smaller := m (y j) (mem_filter.mpr ⟨cl j js,by omega⟩)
  omega

/-- Every proper nonsingleton size is realized by a unique blocking coalition. -/
theorem spectrum (b : Fin (n+1)) (hb : 0 < b.val) (lt : b.val < n) :
    ∃ (p : Profile (Fin (n+1))) (x : Equiv.Perm (Fin (n+1))) (s : Finset (Fin (n+1))),
      IR p x ∧ PE p x ∧ x ≠ ttc p ∧ s.card = b.val+1 ∧ ∀ u, Blocks p x u ↔ u = s := by
  have w := chain_block b lt
  refine ⟨chain b,rot (Fin.last n),Iic b,chain_ir b hb lt,
    (last_pick (chain_top b)).efficient,?_,Fin.card_Iic _,?_⟩
  · intro e
    exact ((unique_core _ _).mpr e) _ w
  · exact fun u => ⟨chain_only b lt u,fun e => e ▸ w⟩

theorem unique_block (n : ℕ) (h : 2 ≤ n) :
    ∃ (p : Profile (Fin (n+1))) (x : Equiv.Perm (Fin (n+1))) (s : Finset (Fin (n+1))),
      IR p x ∧ PE p x ∧ x ≠ ttc p ∧ s.card = n ∧ ∀ u, Blocks p x u ↔ u = s := by
  let b : Fin (n+1) := ⟨n-1,by omega⟩
  have vb : b.val = n-1 := rfl
  have lt : b.val < n := by omega
  have a := spectrum b (by omega) lt
  rwa [show b.val+1 = n by omega] at a

end
end Housing
