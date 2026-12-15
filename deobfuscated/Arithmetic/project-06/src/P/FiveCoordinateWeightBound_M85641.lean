import P.ExistsValuationAdaptedCoordinates_M37040
import P.MemWeightFiltrationMono_M61570

noncomputable section
namespace w_arith.IntegralPoints_1
open Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open Ari_102.Pri_101.PolynomialElimination_2.MultivariatePolynomials_1 (map_val_1 map_rename_universal_witt rename_mem_weight_filtration weight_rename_of_proportional)
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)
open D (not_independent_of_single_generator polynomial_multi_index coordinate_algebra_map meb_100 mem_weight_filtration_mono_2 fin_prod_mem_weight_filtration_mul weight_filtration_scale polynomial_submodule_bound_1 eval_comp_rename rename_mem_weighted_submodule
  witt_map_coordinate eval_coordinate_algebra_map coordinate_map_mem_weight_filtration coordinate_variable_estimate)

namespace intermediate_field_valuation_comparison_1
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d : ℕ} {R : Type} [CommRing R]

def witt_coordinate_polynomial_lift (σ : Fin d → (R →+* WittVector p K)) (ρ : Fin 2 → MvPolynomial (Fin 5) R) (i : Fin d) :
    WittCoordinateLift p (Fin 2) (Pol_101 K fun _ : Fin 5 => 2) :=
  fun q => eval₂ (WittVector.map C) (exists_universal_support_polynomial p not_independent_of_single_generator K) (MvPolynomial.map (σ i) (ρ q))

def quadratic_polynomial_atlas_1 (σ : Fin d → (R →+* WittVector p K)) (ρ : Fin 2 → MvPolynomial (Fin 5) R) :
    WittCoordinateLift p (Fin 2 × Fin d) (Pol_101 K fun _ : Fin 5 × Fin d => 2) :=
  fun q => eval₂ ((WittVector.map C).comp (σ q.2)) (fun l => exists_universal_support_polynomial p (polynomial_multi_index d) K (l, q.2)) (ρ q.1)

theorem polynomial_family_eq_coordinatewise (σ : Fin d → (R →+* WittVector p K)) (ρ : Fin 2 → MvPolynomial (Fin 5) R) (i : Fin d) :
    WittCoordinateLift.map (coordinate_algebra_map K i : Pol_101 K not_independent_of_single_generator →+* Pol_101 K (polynomial_multi_index d)) (witt_coordinate_polynomial_lift σ ρ i) = fun j => quadratic_polynomial_atlas_1 σ ρ (j, i) := by
  funext j
  simp only [WittCoordinateLift.map, witt_coordinate_polynomial_lift, quadratic_polynomial_atlas_1]
  rw [eval₂_comp_left, eval₂_map, witt_map_coordinate]
  congr 1
  funext l
  exact map_rename_universal_witt (φ := fun l : Fin 5 => (l, i)) (h_loc_2562 := not_independent_of_single_generator) (dep := polynomial_multi_index d) (fun _ => rfl) l

theorem coordinate_map_range_le_submodule (σ : Fin d → (R →+* WittVector p K)) (ρ : Fin 2 → MvPolynomial (Fin 5) R) (i : Fin d) {k k' : ℕ} (hk : k ≤ k') :
    (associated_submodule_2 p K 2 k (witt_coordinate_polynomial_lift σ ρ i)).map (coordinate_algebra_map K i).toLinearMap ≤ associated_submodule_2 p K 2 k' (quadratic_polynomial_atlas_1 σ ρ) := by
  intro Q hQ
  obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hQ
  obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hP
  have hA' := Submodule.mem_inf.1 hA
  have hk' : (k : ℝ) ≤ k' := by exact_mod_cast hk
  refine Submodule.mem_map.2 ⟨rename (map_val_1 (fun j : Fin 2 => (j, i)) (h_loc_2562 := fun _ : Fin 2 => 2)
    (dep := fun _ : Fin 2 × Fin d => 2) fun _ => rfl) A,
    Submodule.mem_inf.2 ⟨rename_mem_weighted_submodule (ω := 1) _ _ hA'.1, rename_mem_weight_filtration (ω := 1) _ (meb_100 hA'.2 hk')⟩, ?_⟩
  simp only [AlgHom.toLinearMap_apply]
  rw [map_coordinate_eval, polynomial_family_eq_coordinatewise]
  exact (DFunLike.congr_fun (eval_comp_rename (h_loc_2562 := fun _ : Fin 2 => 2) (dep := fun _ : Fin 2 × Fin d => 2)
    (fun j : Fin 2 => (j, i)) (fun _ => rfl) (quadratic_polynomial_atlas_1 σ ρ)) A).symm

theorem variable_power_estimate (σ : Fin d → (R →+* WittVector p K)) (ρ : Fin 2 → MvPolynomial (Fin 5) R)
    (n k polynomial_degree_bound_1 : ℕ) (hk : polynomial_degree_bound_1 ≤ k) (i : Fin d) {P : Pol_101 K not_independent_of_single_generator}
    (hP : P ∈ (Submodule.span K {disjoint_average_norm_dist_bounds p not_independent_of_single_generator K (X 0) ^ (n + 1)} ⊔ associated_submodule_2 p K 2 polynomial_degree_bound_1 (witt_coordinate_polynomial_lift σ ρ i)) *
      weight_filtration_1 p not_independent_of_single_generator K 1 polynomial_degree_bound_1) :
    coordinate_algebra_map K i P ∈ Submodule.span K {disjoint_average_norm_dist_bounds p (polynomial_multi_index d) K (X (0, i)) ^ (n + 1)} * weight_filtration_1 p (polynomial_multi_index d) K 1 polynomial_degree_bound_1 ⊔
      associated_submodule_2 p K 2 k (quadratic_polynomial_atlas_1 σ ρ) * weight_filtration_1 p (polynomial_multi_index d) K 1 polynomial_degree_bound_1 := by
  rw [← Submodule.sup_mul]
  have h1 : Submodule.span K {disjoint_average_norm_dist_bounds p not_independent_of_single_generator K (X 0) ^ (n + 1)} ⊔ associated_submodule_2 p K 2 polynomial_degree_bound_1 (witt_coordinate_polynomial_lift σ ρ i) ≤
      (Submodule.span K {disjoint_average_norm_dist_bounds p (polynomial_multi_index d) K (X (0, i)) ^ (n + 1)} ⊔ associated_submodule_2 p K 2 k (quadratic_polynomial_atlas_1 σ ρ)).comap
        (coordinate_algebra_map K i).toLinearMap := by
    refine sup_le ?_ ?_
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      rw [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_pow, coordinate_variable_estimate]
      exact Submodule.mem_sup_left (Submodule.subset_span rfl)
    · exact (Submodule.map_le_iff_le_comap.1 (coordinate_map_range_le_submodule σ ρ i hk)).trans
        (Submodule.comap_mono le_sup_right)
  have h2 : (Submodule.span K {disjoint_average_norm_dist_bounds p not_independent_of_single_generator K (X 0) ^ (n + 1)} ⊔ associated_submodule_2 p K 2 polynomial_degree_bound_1 (witt_coordinate_polynomial_lift σ ρ i)) *
      weight_filtration_1 p not_independent_of_single_generator K 1 polynomial_degree_bound_1 ≤ ((Submodule.span K {disjoint_average_norm_dist_bounds p (polynomial_multi_index d) K (X (0, i)) ^ (n + 1)} ⊔
        associated_submodule_2 p K 2 k (quadratic_polynomial_atlas_1 σ ρ)) * weight_filtration_1 p (polynomial_multi_index d) K 1 polynomial_degree_bound_1).comap (coordinate_algebra_map K i).toLinearMap :=
    Submodule.mul_le.2 fun u hu v wed_100 => by
      rw [Submodule.mem_comap, AlgHom.toLinearMap_apply, map_mul]
      exact Submodule.mul_mem_mul (h1 hu) (coordinate_map_mem_weight_filtration (ω := 1) i wed_100)
  exact h2 hP

end intermediate_field_valuation_comparison_1
open intermediate_field_valuation_comparison_1

theorem five_coordinate_weight_bound {d k p n c : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (padic_matrix_set_transform p))) (ρ : Fin 2 → MvPolynomial (Fin 5) R) (z : Fin 5 → R) (ω : Fin 5 → ℝ)
    {h_loc_20110 : ℝ} (hτ : 0 ≤ h_loc_20110) (ultrafilter_prime_weight : n + 1 ≤ c) (hk : 2 * d * c ≤ k)
    (hP : ∀ i, ∃ P : Pol_101 (padic_matrix_set_transform p) not_independent_of_single_generator, P ∈ weight_filtration_1 p not_independent_of_single_generator (padic_matrix_set_transform p) 1 c ∧ P ∈ weight_filtration_1 p not_independent_of_single_generator (padic_matrix_set_transform p) ω n ∧
      P ∈ (Submodule.span (padic_matrix_set_transform p) {disjoint_average_norm_dist_bounds p not_independent_of_single_generator (padic_matrix_set_transform p) (X 0) ^ (n + 1)} ⊔ associated_submodule_2 p (padic_matrix_set_transform p) 2 c (witt_coordinate_polynomial_lift σ ρ i)) *
        weight_filtration_1 p not_independent_of_single_generator (padic_matrix_set_transform p) 1 c ∧
      ev (padic_matrix_set_transform p) not_independent_of_single_generator (fun l => σ i (z l)) P ≠ 0) :
    ∃ PairedRepresentationBounds ∈ null (ι := Fin 5 × Fin d) (κ := Fin 2 × Fin d) (φ := Unit) p (padic_matrix_set_transform p) 2 k (quadratic_polynomial_atlas_1 σ ρ)
        (fun q => h_loc_20110 * ω q.1) (fun _ => d * n * h_loc_20110) (fun _ _ => (∏ i, disjoint_average_norm_dist_bounds p _ _ (X ((0 : Fin 5), i))) ^ (n + 1)) 1,
      ev (padic_matrix_set_transform p) (fun _ : Fin 5 × Fin d => 2) (fun q => σ q.2 (z q.1)) PairedRepresentationBounds ≠ 0 := by
  classical
  choose P hP1 hP2 h_loc_4302 h_le_3288 using hP
  have h_loc_7855 : (d : ℝ) * c ≤ k := by
    have : d * c ≤ k := (Nat.mul_le_mul_right c (by omega : d ≤ 2 * d)).trans hk
    exact_mod_cast this
  have h_loc_20615 : (d : ℝ) * (2 * c) ≤ k := by
    have : d * (2 * c) ≤ k := by rw [← mul_assoc, mul_comm d 2]; exact hk
    exact_mod_cast this
  refine ⟨∏ i, coordinate_algebra_map (padic_matrix_set_transform p) i (P i), ?_, ?_⟩
  · have exists_weighted_homogeneous_monic_relation : ∏ i, coordinate_algebra_map (padic_matrix_set_transform p) i (P i) ∈ weight_filtration_1 p (polynomial_multi_index d) (padic_matrix_set_transform p) 1 k := by
      refine meb_100 (fin_prod_mem_weight_filtration_mul _ _ (fun _ => (c : ℝ)) fun i _ => coordinate_map_mem_weight_filtration (ω := 1) i (hP1 i)) ?_
      simpa using h_loc_7855
    have hwt : ∏ i, coordinate_algebra_map (padic_matrix_set_transform p) i (P i) ∈
        weight_filtration_1 p (polynomial_multi_index d) (padic_matrix_set_transform p) (fun q => h_loc_20110 * ω q.1) (d * n * h_loc_20110) := by
      refine meb_100 (fin_prod_mem_weight_filtration_mul _ _ (fun _ => h_loc_20110 * (n : ℝ)) fun i _ =>
        coordinate_map_mem_weight_filtration (ω := fun q => h_loc_20110 * ω q.1) i (weight_filtration_scale hτ (hP2 i))) ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_eq (by ring)
    have h_loc_3471 : ∏ i, coordinate_algebra_map (padic_matrix_set_transform p) i (P i) ∈
        (Submodule.span (padic_matrix_set_transform p) {(∏ i : Fin d, disjoint_average_norm_dist_bounds p (polynomial_multi_index d) (padic_matrix_set_transform p) (X (0, i))) ^ (n + 1)} ⊔
          associated_submodule_2 p (padic_matrix_set_transform p) 2 k (quadratic_polynomial_atlas_1 σ ρ)) * weight_filtration_1 p (polynomial_multi_index d) (padic_matrix_set_transform p) 1 k := by
      have hA : ∀ i : Fin d, Submodule.span (padic_matrix_set_transform p) {disjoint_average_norm_dist_bounds p (polynomial_multi_index d) (padic_matrix_set_transform p) (X (0, i)) ^ (n + 1)} ≤
          weight_filtration_1 p (polynomial_multi_index d) (padic_matrix_set_transform p) 1 ((n + 1 : ℕ) : ℝ) := by
        intro i
        rw [Submodule.span_le, Set.singleton_subset_iff]
        have hx : disjoint_average_norm_dist_bounds p (polynomial_multi_index d) (padic_matrix_set_transform p) (X (0, i)) ∈ weight_filtration_1 p (polynomial_multi_index d) (padic_matrix_set_transform p) 1 ((1 : ℕ) : ℝ) :=
          MultivariatePolynomials_1.mem_weight_filtration_of_mem_unit_submodule (homogeneous_transform_mem (fun _ => by norm_num) (isHomogeneous_X _ _))
        simpa using pow_mem_weight_filtration_4 hx (n + 1)
      have hy := fun i : Fin d => variable_power_estimate σ ρ n k c
        ((Nat.le_mul_of_pos_left c (by have := i.pos; omega : 0 < 2 * d)).trans hk) i (h_loc_4302 i)
      have hc : ∀ i : Fin d, coordinate_algebra_map (padic_matrix_set_transform p) i (P i) ∈ weight_filtration_1 p (polynomial_multi_index d) (padic_matrix_set_transform p) 1 (c : ℝ) :=
        fun i => coordinate_map_mem_weight_filtration (ω := 1) i (hP1 i)
      have h0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
      have h_le_1699 : ((n + 1 : ℕ) : ℝ) + c ≤ 2 * c := by
        have : ((n + 1 : ℕ) : ℝ) ≤ c := by exact_mod_cast ultrafilter_prime_weight
        linarith
      have key := (polynomial_submodule_bound_1 _ _ _ h_le_1699 (by linarith : (c : ℝ) ≤ 2 * c)
        (by linarith : (c : ℝ) ≤ 2 * c) hA hy hc Finset.univ).2
      rw [Finset.card_univ, Fintype.card_fin, Submodule.prod_span_singleton, Finset.prod_pow] at key
      exact SetLike.le_def.1 (sup_le
        (Submodule.mul_le.2 fun u hu v wed_100 => Submodule.mul_mem_mul (Submodule.mem_sup_left hu) (mem_weight_filtration_mono_2 h_loc_7855 wed_100))
        (Submodule.mul_le.2 fun u hu v wed_100 => Submodule.mul_mem_mul (Submodule.mem_sup_right hu)
          (mem_weight_filtration_mono_2 h_loc_20615 wed_100))) key
    simp only [null, bot_sup_eq, sup_bot_eq]
    exact Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨exists_weighted_homogeneous_monic_relation, hwt⟩, Submodule.mem_iInf _ |>.2 fun _ => h_loc_3471⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by rw [eval_coordinate_algebra_map]; exact h_le_3288 i


theorem multivariate_polynomial_estimate_2 : dedekind_field_condition_87 := by
  intro a N R S _ _ φ G m0 q
  have key : ternary_polynomial_lift a N (G.map (Polynomial.mapRingHom φ)) = MvPolynomial.map φ (ternary_polynomial_lift a N G) := by
    unfold ternary_polynomial_lift
    rw [Polynomial.sum_eq_of_subset (p := G.map (Polynomial.mapRingHom φ)) _ (fun _ => by simp)
      (Polynomial.support_map_subset _ _), Polynomial.sum_def, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_map, Polynomial.coe_mapRingHom,
      Polynomial.sum_eq_of_subset (p := (G.coeff i).map φ) _ (fun _ => by simp) (Polynomial.support_map_subset _ _),
      Polynomial.sum_def, map_sum]
    exact Finset.sum_congr rfl fun j _ => by simp
  fin_cases q
  · simp only [lie_representation_of_adjoint_generation, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    rw [key, map_rename]
  · simp [lie_representation_of_adjoint_generation]

end w_arith.IntegralPoints_1
