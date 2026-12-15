module
public import P.PadicComplexValuation_M36468
public import P.ProjectiveGeneratorsTrdegBound_M88508

@[expose] public section

namespace Ari_102.PolynomialEliminationData.is_polynomial_degree_bound
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate)
open Fintype (card)
noncomputable section
variable {𝓛 : FiniteAdditiveEncoding}

abbrev encoding_index (𝓛 : FiniteAdditiveEncoding) := modular_matrix_space 𝓛.T → modular_matrix_space (𝓛.l + 1) × Fin 𝓛.skew_adjoint_of_hermitian_contraction → F

def orbit_matrix_kernel (δ : encoding_index 𝓛) (xl real_coordinates : 𝓛.Adj_101) : modular_matrix_space 𝓛.T → 𝓛.PadicComplexValuation → F := fun g p =>
  p.2.elim (fun q => (if (𝓛.ε.symm g).2 0 = 0 then xl else real_coordinates) (𝓛.ε ((𝓛.ε.symm g).1, p.1))
    (q, Fin.tail (𝓛.ε.symm g).2)) fun a => δ g (p.1, a)

def differential_membership_iff (δ : encoding_index 𝓛) (a : modular_matrix_space 𝓛.T × Fin 𝓛.skew_adjoint_of_hermitian_contraction) : BoundedLatticePairs (𝓛.l + 1) :=
  fun j => δ (𝓛.ε ((𝓛.ε.symm a.1).1, j)) ((𝓛.ε.symm a.1).2, a.2)

lemma orbit_kernel_pair_formula (δ : encoding_index 𝓛) (xl real_coordinates : 𝓛.Adj_101) : (fun a => 𝓛.indexed_lattice_pair (orbit_matrix_kernel δ xl real_coordinates) (a.1, .inr a.2)) = differential_membership_iff δ := rfl

lemma matrix_kernel_coordinates (δ : encoding_index 𝓛) (xl real_coordinates : 𝓛.Adj_101) (s : F) : 𝓛.mat_110 s (orbit_matrix_kernel δ xl real_coordinates) = if s = 0 then xl else real_coordinates := by
  funext g p
  by_cases hs : s = 0 <;> simp [FiniteAdditiveEncoding.mat_110, FiniteAdditiveEncoding.indexed_lattice_pair, orbit_matrix_kernel, hs]

def SemilinearNormComparison (x : modular_matrix_space 𝓛.T → 𝓛.PadicComplexValuation → F) : Prop :=
  ∀ g (p : modular_matrix_space (𝓛.l + 1) × 𝓛.integer_index), x g (p.1, .inl p.2) = x (g + 𝓛.ε (0, Pi.single 0 1)) (p.1, .inl p.2)

private lemma symm_add_single (g : modular_matrix_space 𝓛.T) :
    𝓛.ε.symm (g + 𝓛.ε (0, Pi.single 0 1)) = 𝓛.ε.symm g + (0, Pi.single 0 1) := by
  simp [map_add]

private lemma tail_add_single_zero {n : ℕ} (j : modular_matrix_space (n + 1)) : Fin.tail (j + Pi.single 0 1) = Fin.tail j := by
  funext i; simp [Fin.tail, Fin.succ_ne_zero]

lemma orbit_kernel_criterion (δ : encoding_index 𝓛) (xl real_coordinates : 𝓛.Adj_101) : SemilinearNormComparison (orbit_matrix_kernel δ xl real_coordinates) ↔ xl = real_coordinates := by
  constructor
  · intro h
    funext G k
    have := h (𝓛.ε ((𝓛.ε.symm G).1, Fin.cons 0 k.2)) ((𝓛.ε.symm G).2, k.1)
    simp only [orbit_matrix_kernel, symm_add_single, Sum.elim_inl, AddEquiv.symm_apply_apply] at this
    simpa [Prod.ext_iff, tail_add_single_zero] using this
  · rintro rfl g p
    simp [orbit_matrix_kernel, symm_add_single, tail_add_single_zero]

lemma residual_independence_comparison : @has_prescribed_valuation_exponents Val.aeval_zero_of_universal_vanishing _ _ (card 𝓛.PadicComplexValuation) fun x : modular_matrix_space 𝓛.T → 𝓛.PadicComplexValuation → F => algebraic_independent_of_adjoin_eq_top (SemilinearNormComparison x) := by
  let _ : Val := Val.aeval_zero_of_universal_vanishing
  have h := prescribed_exponents_of_prefix_permutation (T := 𝓛.T) (ι := 𝓛.PadicComplexValuation) <| joint_weight_filtration_forall (J := modular_matrix_space (𝓛.l + 1) × 𝓛.integer_index) fun p =>
    joint_weight_filtration_ternary (f := fun y : modular_matrix_space 𝓛.T × 𝓛.PadicComplexValuation → F => y (0, (p.1, .inl p.2)))
      (g := fun y => y (𝓛.ε (0, Pi.single 0 1), (p.1, .inl p.2))) (k := fun y => y (0, (p.1, .inl p.2)))
      (depends_on_one_coordinate.exists_complex_lattice_realization _) (depends_on_one_coordinate.exists_complex_lattice_realization _) (depends_on_one_coordinate.exists_complex_lattice_realization _) fun a b _ => a = b
  refine prescribed_exponents_mono_congr h ?_ fun x => ?_
  · simp only [FiniteAdditiveEncoding.PadicComplexValuation, Fintype.card_prod, Fintype.card_sum, mul_one]
    exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  · rw [prod_indicator_eq_indicator_forall]; exact indicator_congr (by simp [SemilinearNormComparison])

lemma iterated_vanishing_bound {T s h₀ : ℕ} {ι : Type} {Θ : (modular_matrix_space T → ι → F) → DifferentialHeightData} (H : @has_prescribed_valuation_exponents Val.aeval_zero_of_universal_vanishing _ _ s Θ) :
    @has_prescribed_valuation_exponents Val.aeval_zero_of_universal_vanishing _ _ (h₀ + s) fun x => 2 ^ (h₀ * 2 ^ T) * Θ x := by
  let _ : Val := Val.aeval_zero_of_universal_vanishing
  have h := prescribed_exponents_sum (B := Fin h₀) (prescribed_exponents_comp_coordinatewise (f := fun (z : ι ⊕ Fin h₀ → F) i => z (.inl i)) H fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _)
  refine prescribed_exponents_mono_congr h (by simp) fun x => ?_
  simp only [Sum.elim_inl, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, ZMod.card,
    Fintype.card_fin]
  push_cast; rw [← pow_mul]

lemma modular_matrix_contraction_bound {I : Type} {s α h₀ y : ℕ} {Ψ : I → (modular_matrix_space 𝓛.T → 𝓛.PadicComplexValuation → F) → ℤ}
    (H : @differential_height_family_condition Val.aeval_zero_of_universal_vanishing _ _ _ s α fun i x => (Ψ i x : DifferentialHeightData)) (hα : α ≤ 2 ^ (𝓛.l + 1) * 𝓛.skew_adjoint_of_hermitian_contraction)
    (hy : 10 * (h₀ + card 𝓛.PadicComplexValuation + s) + 𝓛.T + 1 ≤ y) :
    ∃ U : (modular_matrix_space 𝓛.T → 𝓛.PadicComplexValuation → F) → DifferentialHeightData, @has_prescribed_valuation_exponents Val.aeval_zero_of_universal_vanishing _ _ y U ∧ ∀ i, ∃ δ : encoding_index 𝓛, ∀ xl real_coordinates, U (orbit_matrix_kernel δ xl real_coordinates) =
      ((2 ^ (h₀ * 2 ^ 𝓛.T) * algebraic_independent_of_adjoin_eq_top (xl = real_coordinates) + Ψ i (orbit_matrix_kernel δ xl real_coordinates) : ℤ) : DifferentialHeightData) := by
  let _ : Val := Val.aeval_zero_of_universal_vanishing
  obtain ⟨D, _, Θ, d, hD, hΘ, hd⟩ := H
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (β := modular_matrix_space (𝓛.l + 1) × Fin 𝓛.skew_adjoint_of_hermitian_contraction)
    (hD.trans (by simpa using hα))
  let f : (𝓛.PadicComplexValuation → F) → D ⊕ 𝓛.PadicComplexValuation → F := fun z => Sum.elim (fun a => z ((e a).1, .inr (e a).2)) z
  have hf : ∀ j, depends_on_one_coordinate (f · j) := by rintro (a | p) <;> exact depends_on_one_coordinate.exists_complex_lattice_realization _
  refine ⟨_, prescribed_exponents_mono_congr (adjoint_vanishing_relation (iterated_vanishing_bound (h₀ := h₀) residual_independence_comparison) (prescribed_exponents_comp_coordinatewise hΘ hf)) hy fun _ => rfl, fun i => ?_⟩
  refine ⟨fun g => Function.extend e (d i g) 0, fun xl real_coordinates => ?_⟩
  have combine_arithmetic_bounds : (fun g => f (orbit_matrix_kernel (fun g => Function.extend e (d i g) 0) xl real_coordinates g)) =
      fun g => Sum.elim (d i g) (orbit_matrix_kernel (fun g => Function.extend e (d i g) 0) xl real_coordinates g) := by
    funext g a; rcases a with a | p
    · simp [f, orbit_matrix_kernel, e.injective.extend_apply]
    · rfl
  simp only [combine_arithmetic_bounds, hd, indicator_congr (orbit_kernel_criterion _ xl real_coordinates)]
  by_cases h : xl = real_coordinates <;> simp [h]

end
end Ari_102.PolynomialEliminationData.is_polynomial_degree_bound
