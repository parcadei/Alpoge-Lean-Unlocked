module

public import P.LocalComponentLifting_M33397
import P.PowUnit_M60539
import P.HomogeneousGradientEstimate_M13501

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Ari_102.Pri_101.prime_power_bound_condition.PrimeSubmodules
open Fin_101 int_102

section AdmissibleSubobjectAction
variable {K : Type} [Field K] {M : Fin_101.{0} K} {b a : M.Sub Unit} (h : b ≤ a)

def induced_measure_morphism : relative_endomorphism_algebra b a →ₐ[K] (M.interval_rank_measure b a h).toint_102.admissible_endomorphisms := (exists_interval_subspace_map h).choose

open Classical in
def arithmeticAction_1 (f : M.toint_102.admissible_endomorphisms) : (M.interval_rank_measure b a h).toint_102.admissible_endomorphisms :=
  if hf : f ∈ relative_endomorphism_algebra b a then induced_measure_morphism h ⟨f, hf⟩ else 0

variable {h} {f g : M.toint_102.admissible_endomorphisms}

theorem arithmetic_action_block_formula (hf : f ∈ relative_endomorphism_algebra b a) : arithmeticAction_1 h f = induced_measure_morphism h ⟨f, hf⟩ := dif_pos hf

theorem one_matrix_action : arithmeticAction_1 h 1 = 1 := (arithmetic_action_block_formula (one_mem _)).trans (map_one _)

theorem zero_matrix_action : arithmeticAction_1 h 0 = 0 := (arithmetic_action_block_formula (zero_mem _)).trans (map_zero _)

theorem matrix_mul_action_eq_comp_apply (hf : f ∈ relative_endomorphism_algebra b a) (hg : g ∈ relative_endomorphism_algebra b a) :
    arithmeticAction_1 h (f * g) = arithmeticAction_1 h f * arithmeticAction_1 h g := by
  rw [arithmetic_action_block_formula hf, arithmetic_action_block_formula hg, arithmetic_action_block_formula (mul_mem hf hg), ← map_mul]; rfl

theorem witt_action_add (hf : f ∈ relative_endomorphism_algebra b a) (hg : g ∈ relative_endomorphism_algebra b a) :
    arithmeticAction_1 h (f + g) = arithmeticAction_1 h f + arithmeticAction_1 h g := by
  rw [arithmetic_action_block_formula hf, arithmetic_action_block_formula hg, arithmetic_action_block_formula (add_mem hf hg), ← map_add]; rfl

theorem matrix_action_smul (r : K) (hf : f ∈ relative_endomorphism_algebra b a) : arithmeticAction_1 h (r • f) = r • arithmeticAction_1 h f := by
  rw [arithmetic_action_block_formula hf, arithmetic_action_block_formula (Subalgebra.smul_mem _ hf r), ← map_smul]; rfl

theorem arithmetic_action_sum {ι : Type} (s : Finset ι) {F : ι → M.toint_102.admissible_endomorphisms}
    (hF : ∀ i ∈ s, F i ∈ relative_endomorphism_algebra b a) :
    arithmeticAction_1 h (∑ i ∈ s, F i) = ∑ i ∈ s, arithmeticAction_1 h (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_matrix_action]
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at hF
    rw [Finset.sum_insert hi, Finset.sum_insert hi, witt_action_add hF.1 (Subalgebra.sum_mem _ hF.2),
      ih hF.2]

theorem transform_submodule_arithmetic_action (hf : f ∈ relative_endomorphism_algebra b a) {S : M.Sub Unit} (hS : S ≤ a) :
    (interval_subspace_map h Unit S).transform_submodule (arithmeticAction_1 h f) = interval_subspace_map h Unit (S.transform_submodule f) := by
  rw [arithmetic_action_block_formula hf]; exact (exists_interval_subspace_map h).choose_spec.1 _ S hS

def interval_unit (u : M.toint_102.admissible_endomorphismsˣ) (hu : u.1 ∈ relative_endomorphism_algebra b a) (hu' : u⁻¹.1 ∈ relative_endomorphism_algebra b a) :
    (M.interval_rank_measure b a h).toint_102.admissible_endomorphismsˣ :=
  Units.mk (arithmeticAction_1 h u.1) (arithmeticAction_1 h u⁻¹.1) (by rw [← matrix_mul_action_eq_comp_apply hu hu', Units.mul_inv, one_matrix_action])
    (by rw [← matrix_mul_action_eq_comp_apply hu' hu, Units.inv_mul, one_matrix_action])

variable (h)
theorem quotient_le_iff_le_sup {S T : M.Sub Unit} :
    interval_subspace_map h Unit S ≤ interval_subspace_map h Unit T ↔ S ⊓ a ≤ T ⊓ a ⊔ b := by
  simp only [interval_subspace_map_le_iff_1, int_102.Sub.pow_unit_1]

theorem residue_specialization_top : interval_subspace_map h Unit a = ⊤ := by
  obtain ⟨S, hS⟩ := interval_subspace_surjective (ι := Unit) h ⊤
  rw [eq_top_iff, ← hS, quotient_le_iff_le_sup, inf_idem]
  exact le_sup_of_le_left inf_le_right

theorem interval_map_inf_sup (S : M.Sub Unit) : interval_subspace_map h Unit (S ⊓ a ⊔ b) = interval_subspace_map h Unit S :=
  le_antisymm ((quotient_le_iff_le_sup h).2 inf_le_left)
    ((quotient_le_iff_le_sup h).2 (le_sup_of_le_left (le_inf le_sup_left inf_le_right)))

theorem exists_restricted_matrix_bounds (S : M.Sub Unit) : eta_100 (interval_subspace_map h Unit S) = eta_100 (S ⊓ a) - eta_100 (S ⊓ b) := by
  simp only [measure_inf_pow_difference, int_102.Sub.pow_unit_1]
end AdmissibleSubobjectAction

section Poly
variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}

theorem etale_eval_mem_minimal_prime {A : Type} [Ring A] [Algebra (preserves_product_and_polynomial p) A]
    (T : PolynomialElimination_2.Mat_100 (relation_term_degree j) →₀ A) (V : Submodule (preserves_product_and_polynomial p) A)
    (h : ∀ ξ : PolynomialElimination_2.WittCoordinateLift p B (preserves_product_and_polynomial p), complex_coordinate_components T ξ ∈ V) (I : PolynomialElimination_2.Mat_100 (relation_term_degree j)) :
    T I ∈ V :=
  MultivariateSpecialization.etale_eval_mem_minimal_prime (p := p) (N := V) (x := T) LinearMap.id h I

omit [Fintype B] [DecidableEq B] in
theorem complex_components_sum {A ι : Type} [Ring A] [Algebra (preserves_product_and_polynomial p) A] (s : Finset ι)
    (T : ι → PolynomialElimination_2.Mat_100 (relation_term_degree j) →₀ A) (ξ : PolynomialElimination_2.WittCoordinateLift p B (preserves_product_and_polynomial p)) :
    complex_coordinate_components (∑ i ∈ s, T i) ξ = ∑ i ∈ s, complex_coordinate_components (T i) ξ :=
  map_sum (MultivariateSpecialization.eigenvalue_valuation_eq_of_integral_left_mul ξ) T s

omit [Fintype B] [DecidableEq B] in
theorem components_map_range {M : Fin_101.{0} (preserves_product_and_polynomial p)} {b a : M.Sub Unit} (h : b ≤ a)
    (T : PolynomialElimination_2.Mat_100 (relation_term_degree j) →₀ M.toint_102.admissible_endomorphisms)
    (hT : ∀ I, T I ∈ relative_endomorphism_algebra b a) (ξ : PolynomialElimination_2.WittCoordinateLift p B (preserves_product_and_polynomial p)) :
    complex_coordinate_components (T.mapRange (arithmeticAction_1 h) zero_matrix_action) ξ = arithmeticAction_1 h (complex_coordinate_components T ξ) := by
  simp only [complex_coordinate_components, PolynomialElimination_2.val]
  rw [Finsupp.sum_mapRange_index fun _ => smul_zero _, Finsupp.sum, Finsupp.sum,
    arithmetic_action_sum _ fun I _ => Subalgebra.smul_mem _ (hT I) _]
  exact Finset.sum_congr rfl fun I _ => (matrix_action_smul _ (hT I)).symm

theorem coefficient_mul_eq_of_components {A : Type} [Ring A] [Algebra (preserves_product_and_polynomial p) A]
    {T T' : PolynomialElimination_2.Mat_100 (relation_term_degree j) →₀ A} {x y : A}
    (h : ∀ ξ : PolynomialElimination_2.WittCoordinateLift p B (preserves_product_and_polynomial p), x * complex_coordinate_components T ξ * y = complex_coordinate_components T' ξ)
    (I : PolynomialElimination_2.Mat_100 (relation_term_degree j)) : x * T I * y = T' I := by
  exact DFunLike.congr_fun (MultivariateSpecialization.valuation_eigenvalue_injective (p := p) (x := T.mapRange
    (LinearMap.mulRight (preserves_product_and_polynomial p) y ∘ₗ LinearMap.mulLeft (preserves_product_and_polynomial p) x) (map_zero _))
    fun ξ => by rw [← MultivariateSpecialization.map_range_commutes_eigenvalue]; exact h ξ) I

theorem polynomial_relation_of_independent_subfamily {M : Fin_101.{0} (preserves_product_and_polynomial p)} {ι : Type} (G : MonodromySubspaceConditions M ι)
    (F : PolynomialElimination_2.WittCoordinateLift p B (preserves_product_and_polynomial p) → M.toint_102.admissible_endomorphisms)
    (Q : PolynomialElimination_2.Mat_100 (relation_term_degree j) → ι → ι → Prop)
    (hF : ∀ h h', ∃ co : PolynomialElimination_2.Mat_100 (relation_term_degree j) →₀ M.toint_102.admissible_endomorphisms,
      (∀ I ∈ co.support, Q I h h') ∧ ∀ ξ, G.π h' * F ξ * G.π h = complex_coordinate_components co ξ) :
    ∃ co : PolynomialElimination_2.Mat_100 (relation_term_degree j) →₀ M.toint_102.admissible_endomorphisms, (∀ ξ, F ξ = complex_coordinate_components co ξ) ∧
      ∀ I h h', G.π h' * co I * G.π h ≠ 0 → Q I h h' := by
  choose co hQ wed_100 using hF
  have hb : ∀ k k' I, G.π k' * co k k' I * G.π k = co k k' I := fun k k' =>
    coefficient_mul_eq_of_components fun ξ => by
      rw [← wed_100 k k' ξ, ← mul_assoc, ← mul_assoc, G.idem, mul_assoc _ (G.π k), G.idem]
  refine ⟨∑ h' ∈ G.π.support, ∑ h ∈ G.π.support, co h h', fun ξ => ?_,
    fun I h h' eva_108 => ?_⟩
  · rw [MultivariateSpecialization.double_support_expansion G (F ξ), complex_components_sum]
    exact Finset.sum_congr rfl fun h' _ => by
      rw [complex_components_sum]; exact Finset.sum_congr rfl fun h _ => wed_100 h h' ξ
  · contrapose! eva_108
    simp only [Finsupp.finset_sum_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun k' _ => Finset.sum_eq_zero fun k _ => ?_
    rw [← hb k k' I]
    by_cases hk' : h' = k'
    · by_cases hk : h = k
      · subst hk hk'; simp [Finsupp.notMem_support_iff.1 (mt (hQ h h' I) eva_108)]
      · simp [mul_assoc, G.ske_100 k h (Ne.symm hk)]
    · simp [← mul_assoc, G.ske_100 h' k' hk']
end Poly

end Ari_102.Pri_101.prime_power_bound_condition.PrimeSubmodules
