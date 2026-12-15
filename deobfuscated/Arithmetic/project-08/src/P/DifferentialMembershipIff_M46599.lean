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
  simp [FiniteAdditiveEncoding.mat_110, FiniteAdditiveEncoding.indexed_lattice_pair, orbit_matrix_kernel]

def SemilinearNormComparison (x : modular_matrix_space 𝓛.T → 𝓛.PadicComplexValuation → F) : Prop :=
  ∀ g (p : modular_matrix_space (𝓛.l + 1) × 𝓛.integer_index), x g (p.1, .inl p.2) = x (g + 𝓛.ε (0, Pi.single 0 1)) (p.1, .inl p.2)

lemma orbit_kernel_criterion (δ : encoding_index 𝓛) (xl real_coordinates : 𝓛.Adj_101) : SemilinearNormComparison (orbit_matrix_kernel δ xl real_coordinates) ↔ xl = real_coordinates := by
  have ht : ∀ j : modular_matrix_space (𝓛.l + 1), Fin.tail (j + Pi.single 0 1 : modular_matrix_space (𝓛.l + 1)) = Fin.tail j := fun j =>
    funext fun k => by simp [Fin.tail]
  refine ⟨fun H => funext₂ fun g p => ?_, ?_⟩
  · have := H (𝓛.ε ((𝓛.ε.symm g).1, Fin.cons 0 p.2)) ((𝓛.ε.symm g).2, p.1)
    simpa [orbit_matrix_kernel, ht] using this
  · rintro rfl g p
    simp [orbit_matrix_kernel, ht]

lemma residual_independence_comparison : @has_prescribed_valuation_exponents Val.aeval_zero_of_universal_vanishing _ _ (card 𝓛.PadicComplexValuation) fun x : modular_matrix_space 𝓛.T → 𝓛.PadicComplexValuation → F => algebraic_independent_of_adjoin_eq_top (SemilinearNormComparison x) := by
  let _ := Val.aeval_zero_of_universal_vanishing
  refine prescribed_exponents_mono_congr (prescribed_exponents_of_prefix_permutation (joint_weight_filtration_forall fun p : modular_matrix_space (𝓛.l + 1) × 𝓛.integer_index =>
    joint_weight_filtration_ternary (depends_on_one_coordinate.exists_complex_lattice_realization (0, (p.1, .inl p.2))) (depends_on_one_coordinate.exists_complex_lattice_realization (𝓛.ε (0, Pi.single 0 1), (p.1, .inl p.2)))
      (depends_on_one_coordinate.exists_complex_lattice_realization (0, (p.1, .inl p.2))) fun a b _ => a = b)) ?_ fun x => ?_
  · rw [mul_one]
    exact Fintype.card_le_of_injective (fun p => (p.1, .inl p.2)) fun p q e => by
      simpa [Prod.ext_iff] using e
  · simp only [prod_indicator_eq_indicator_forall, add_zero, SemilinearNormComparison]

lemma iterated_vanishing_bound {T s h₀ : ℕ} {ι : Type} {Θ : (modular_matrix_space T → ι → F) → DifferentialHeightData} (H : @has_prescribed_valuation_exponents Val.aeval_zero_of_universal_vanishing _ _ s Θ) :
    @has_prescribed_valuation_exponents Val.aeval_zero_of_universal_vanishing _ _ (h₀ + s) fun x => 2 ^ (h₀ * 2 ^ T) * Θ x := by
  let _ := Val.aeval_zero_of_universal_vanishing
  refine prescribed_exponents_mono_congr (prescribed_exponents_sum (B := Fin h₀) (prescribed_exponents_comp_coordinatewise (f := fun x i => x (.inl i)) H fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _)) (by simp)
    fun x => ?_
  simp [pow_mul]

lemma modular_matrix_contraction_bound {I : Type} {s α h₀ y : ℕ} {Ψ : I → (modular_matrix_space 𝓛.T → 𝓛.PadicComplexValuation → F) → ℤ}
    (H : @differential_height_family_condition Val.aeval_zero_of_universal_vanishing _ _ _ s α fun i x => (Ψ i x : DifferentialHeightData)) (hα : α ≤ 2 ^ (𝓛.l + 1) * 𝓛.skew_adjoint_of_hermitian_contraction)
    (hy : 10 * (h₀ + card 𝓛.PadicComplexValuation + s) + 𝓛.T + 1 ≤ y) :
    ∃ U : (modular_matrix_space 𝓛.T → 𝓛.PadicComplexValuation → F) → DifferentialHeightData, @has_prescribed_valuation_exponents Val.aeval_zero_of_universal_vanishing _ _ y U ∧ ∀ i, ∃ δ : encoding_index 𝓛, ∀ xl real_coordinates, U (orbit_matrix_kernel δ xl real_coordinates) =
      ((2 ^ (h₀ * 2 ^ 𝓛.T) * algebraic_independent_of_adjoin_eq_top (xl = real_coordinates) + Ψ i (orbit_matrix_kernel δ xl real_coordinates) : ℤ) : DifferentialHeightData) := by
  let _ := Val.aeval_zero_of_universal_vanishing
  obtain ⟨D, _, Θ, d, hD, hΘ, hd⟩ := H
  obtain ⟨em⟩ := Function.Embedding.nonempty_of_card_le (α := D) (β := modular_matrix_space (𝓛.l + 1) × Fin 𝓛.skew_adjoint_of_hermitian_contraction)
    (by simpa using hD.trans hα)
  have h_loc_23357 := prescribed_exponents_comp_coordinatewise (f := fun x : 𝓛.PadicComplexValuation → F => Sum.elim (fun a => x ((em a).1, .inr (em a).2)) x) hΘ
    (by rintro (_ | _) <;> exact depends_on_one_coordinate.exists_complex_lattice_realization _)
  refine ⟨_, prescribed_exponents_mono_congr (adjoint_vanishing_relation (iterated_vanishing_bound (h₀ := h₀) residual_independence_comparison) h_loc_23357) hy fun _ => rfl,
    fun i => ⟨fun g => Function.extend em (d i g) 0, fun xl real_coordinates => ?_⟩⟩
  have e : ∀ g a, orbit_matrix_kernel (fun g => Function.extend em (d i g) 0) xl real_coordinates g ((em a).1, .inr (em a).2) = d i g a :=
    fun g a => em.injective.extend_apply ..
  simp only [e, hd, orbit_kernel_criterion]
  by_cases q : xl = real_coordinates <;> simp [q]

end
end Ari_102.PolynomialEliminationData.is_polynomial_degree_bound
