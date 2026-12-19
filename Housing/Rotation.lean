import Housing.Bounds
namespace Housing
noncomputable section
variable {n : ℕ}

/-- Cyclic backward shift on the initial segment through b, fixing the tail. -/
def step (b i : Fin (n+1)) : Fin (n+1) :=
  if i.val = 0 then b else if i.val ≤ b.val then ⟨i.val - 1,by omega⟩ else i

theorem step_inj (b : Fin (n+1)) : Function.Injective (step b) := by
  intro i j e
  unfold step at e
  split_ifs at e <;> apply Fin.ext <;> simp only [Fin.ext_iff] at * <;> omega

def rot (b : Fin (n+1)) := permOfInj (step b) (step_inj b)

theorem rot_val (b i : Fin (n+1)) :
    (rot b i).val = if i.val = 0 then b.val else if i.val ≤ b.val then i.val - 1 else i.val := by
  change (step b i).val = _
  unfold step
  split_ifs <;> rfl

theorem rot_zero (b : Fin (n+1)) : rot b 0 = b := rfl

def tailFirst (n : ℕ) : Fin (n+1) ↪ ℕ where
  toFun i := if i.val = 0 then n+1 else i.val
  inj' := by
    intro i j e
    dsimp only at e
    split_ifs at e <;> apply Fin.ext <;> omega

/-- When everyone except possibly zero gets first choice, put zero last. -/
theorem last_pick {p : Profile (Fin (n+1))} {x : Equiv.Perm (Fin (n+1))}
    (h : ∀ i, i.val ≠ 0 → ∀ j, p i (x i) ≤ p i j) : SD p x := by
  refine ⟨tailFirst n,?_⟩
  intro i j l
  have z : i.val = 0 := by
    by_contra ne
    exact l.not_ge (h i ne _)
  have nz : j.val ≠ 0 := fun e => l.ne (congrArg (fun k => p i (x k)) (Fin.ext (e.trans z.symm)))
  change (if j.val = 0 then n+1 else j.val) < if i.val = 0 then n+1 else i.val
  rw [if_neg nz,if_pos z]
  exact j.isLt

end
end Housing
