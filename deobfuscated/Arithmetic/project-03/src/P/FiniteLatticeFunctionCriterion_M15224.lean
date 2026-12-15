module
public import P.NumberFieldCoordinateCondition_M82179

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1

section h_arg_12871

variable {K : Type} [Field K] {k : ℕ}

private lemma prod_units_zpow_mul (γ δ : Fin k → Kˣ) (n : Fin k → ℤ) :
    prod_units_zpow (γ * δ) n = prod_units_zpow γ n * prod_units_zpow δ n := by
  simp only [prod_units_zpow, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]

private lemma prod_units_zpow_single (i : Fin k) (μ : Kˣ) (n : Fin k → ℤ) :
    prod_units_zpow (Pi.mulSingle i μ) n = μ ^ n i := by
  unfold prod_units_zpow
  rw [Fintype.prod_eq_single i fun l hl => by simp [Pi.mulSingle_eq_of_ne hl]]
  simp

private lemma prod_units_zpow_one (n : Fin k → ℤ) : prod_units_zpow (1 : Fin k → Kˣ) n = 1 := by
  simp [prod_units_zpow]

private lemma lattice_function_const (c : K) : lattice_function_condition_1 (fun _ : Fin k → ℤ => c) :=
  ⟨1, fun _ => c, fun _ => 1, fun n => by simp [torus_fourier_sum, prod_units_zpow_one]⟩

private lemma lattice_function_coordinate_zpow (i : Fin k) (μ : Kˣ) :
    lattice_function_condition_1 (fun n : Fin k → ℤ => ((μ ^ n i : Kˣ) : K)) :=
  ⟨1, fun _ => 1, fun _ => Pi.mulSingle i μ, fun n => by simp [torus_fourier_sum, prod_units_zpow_single]⟩

private lemma lattice_function_add {f g : (Fin k → ℤ) → K} (hf : lattice_function_condition_1 f)
    (hg : lattice_function_condition_1 g) : lattice_function_condition_1 (f + g) := by
  obtain ⟨r₁, a₁, β₁, h₁⟩ := hf
  obtain ⟨r₂, a₂, β₂, h₂⟩ := hg
  refine ⟨r₁ + r₂, Fin.append a₁ a₂, Fin.append β₁ β₂, fun n => ?_⟩
  simp [torus_fourier_sum, Fin.sum_univ_add, h₁ n, h₂ n]

private lemma lattice_function_mul {f g : (Fin k → ℤ) → K} (hf : lattice_function_condition_1 f)
    (hg : lattice_function_condition_1 g) : lattice_function_condition_1 (f * g) := by
  obtain ⟨r₁, a₁, β₁, h₁⟩ := hf
  obtain ⟨r₂, a₂, β₂, h₂⟩ := hg
  refine ⟨r₁ * r₂, fun j => a₁ (finProdFinEquiv.symm j).1 * a₂ (finProdFinEquiv.symm j).2,
    fun j => β₁ (finProdFinEquiv.symm j).1 * β₂ (finProdFinEquiv.symm j).2, fun n => ?_⟩
  rw [Pi.mul_apply, h₁ n, h₂ n]
  unfold torus_fourier_sum
  rw [← finProdFinEquiv.sum_comp, Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
  simp only [Equiv.symm_apply_apply, prod_units_zpow_mul, Units.val_mul]
  ring

theorem finite_lattice_function_criterion : lattice_function_algebra_laws := fun _ _ _ =>
  ⟨lattice_function_const, lattice_function_coordinate_zpow, fun _ _ => lattice_function_add,
    fun _ _ => lattice_function_mul⟩

end h_arg_12871

end w_arith.Roth_1.Subspace_1
