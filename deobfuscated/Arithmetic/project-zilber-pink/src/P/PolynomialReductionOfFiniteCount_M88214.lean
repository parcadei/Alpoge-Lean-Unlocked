import P.ExistsHomogeneousOfBoundedPolynomial_M81382

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.extended_lie_algebra.uniformized_torsion_subgroup
open Matrix MvPolynomial NumberField finite_scale_index.integral_matrix_polynomial_bound LocalEvaluationField IsLocalRing
open Subring (inclusion)
open valuation_matrix_subring (OrderedFamilyIso PeriodGrowthBounds)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {s : ValuativeRankOneBounds} {K : BoundedLieFiltration} {W : LocalEvaluationField D C s K} {l N : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l} {p : ℕ} [hp : Fact p.Prime] {v : PadicComplexValuation p}
  {M M' d : ℕ} {R R' : Type} [CommRing R] [CommRing R'] {δ : W.ModularDivisibilityData v M R} {δ' : W.ModularDivisibilityData v M' R'} {a : AnalyticLocalSection v C s M} {b : AnalyticLocalSection v C s M'}
  {ι : R →+* a.R} {ι' : R' →+* b.R} {y : complex_coordinate_condition D.n ℝ} {α : transform_compatible D.n ℚ} {j : Fin W.n} {i : Fin (C.r 3)} {E : Matrix (Fin s.N) (Fin D.n) ℂ}

theorem polynomial_reduction_of_finite_count (etale_reduction_of_etale_coordinates : specialization_differential_valuation) (tendsto_of_completion_fixed : modular_matrix_condition_9) (smo_100 : differential_valuation_condition_2) (local_orbit_comparison : matrix_growth_condition_1) (integral_ring_principle : valuation_derivative_bound_1) : exists_small_irreducible_factor_set_1 := by
  intro D C s K W l H N A p hp v P r m c 𝔱 den M cp a ⟨R, _, δ, ι, h⟩ U hU x y hy E n b g t u
  haveI := residue_field_is_alg_closed_1 v.V
  choose g₀ e₀ using fun l => h.cp.2.2.1 (g l)
  have derivation_residue_set : ∀ z : a.R →+* v.V, IsUnit (∑ l, b l * z (g l)) ↔ ∑ l, residue _ (b l) * residue _ (z (ι (g₀ l))) ≠ 0 := fun z => by
    simp only [← residue_ne_zero_iff_isUnit, map_sum, map_mul, fun l => residue_eq_of_prime_dvd_sub (dvd_of_frequently_pow_dvd z (e₀ l))]
  have t := etale_solution_of_power_series h t
  have exists_unique_adic_variable_lift := modular_lambda_etale A etale_reduction_of_etale_coordinates δ
  obtain ⟨Q, _, η, η', cm, -, e, -, un, -⟩ := integral_ring_principle δ.S (MvPolynomial (Fin n) δ.S) R MvPolynomial.C δ.lam
  have sum_mul_vec_smul : ∀ (ζ : Q →+* ResidueField v.V) (z : a.R →+* v.V) (ε : δ.S →+* v.V), ζ.comp η = (residue _).comp (eval₂Hom ε b) →
      ζ.comp η' = (residue _).comp (z.comp ι) → (ζ (∑ l, η (X l) * η' (g₀ l)) ≠ 0 ↔ IsUnit (∑ l, b l * z (g l))) := fun ζ z ε e e' => by
    have e : ∀ q, ζ (η q) = _ := RingHom.congr_fun e
    have e' : ∀ q, ζ (η' q) = _ := RingHom.congr_fun e'
    simp only [derivation_residue_set, map_sum, map_mul, e, e', RingHom.comp_apply, eval₂Hom_X']
  obtain ⟨ζ, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := un _ ((residue _).comp (eval₂Hom ((x.comp ι).comp δ.lam) b)) ((residue _).comp (x.comp ι))
    (RingHom.ext fun q => congrArg (residue v.V) (eval₂Hom_C _ _ q))
  obtain ⟨β, evr_100, blm_100⟩ := (local_orbit_comparison _ Unit (fun _ => Q) (fun _ => η) fun _ => e exists_unique_adic_variable_lift).1 () _ (RingHom.ker ζ) (RingHom.ker_isPrime ζ)
    ((sum_mul_vec_smul ζ x _ map_zeta_ratio_inv_action determinant_product_equations_of_fintype).2 u)
  obtain ⟨lv, le, k, h_loc_10895, com_109, coordinate_evaluation_condition, op⟩ := δ.mul_mem_both.exists_finite_valuation_neighborhood
  have finite_intersection_property : k ∈ W.B v.V.toSubring (3 * M) (W.i δ.j) :=
    (op 1 (one_mem _)).elim fun n u => ⟨h_loc_10895, IsIntegral.of_pow n.succ_pos (mul_one (k ^ (n + 1)) ▸ u)⟩
  obtain ⟨G, differential_height_condition_3, h_loc_6979⟩ := P.norm_correction_le_tenth _ _ lv k finite_intersection_property
  have ch : ∀ {y} {ε : δ.S →+* v.V}, W.WittCoordinateLift y (valuation_nat_eq_one_of_comap_eq v ε) → ScaledLaurentMonomialData v C (W.i δ.j) y := fun t => A.exi_103 (ε := RingHom.comp _ (inclusion δ.mul_mem_both.le)) (t.exists_residue_specialization δ.mul_mem_both.le)
  have key : ∃ (n : ℕ) (f : _), has_normalized_inverse_data v C (3 * M) (W.i δ.j) f ∧ ∀ y (ε : δ.S →+* v.V), W.WittCoordinateLift y (valuation_nat_eq_one_of_comap_eq v ε) → f y = G y ^ n * eval₂Hom ε b β := by
    clear evr_100 blm_100
    induction β using MvPolynomial.induction_on with
    | C q =>
      obtain ⟨n, u⟩ := op q q.2
      obtain ⟨f, B, e⟩ := P.norm_correction_le_tenth _ _ lv _ ⟨mul_mem (pow_mem h_loc_10895 _) (le q.2), u⟩
      exact ⟨n + 1, f, B, fun y ε t => by
        rw [eval₂Hom_C]; exact (e y t.pow_mul_mem_of_span_mul_le (ch t).2.1).lift_unique_of_jacobian (((h_loc_6979 y t.pow_mul_mem_of_span_mul_le (ch t).2.1).pow _).mul (t q))⟩
    | add q q' i i' =>
      obtain ⟨n, f, B, e⟩ := i
      obtain ⟨n', f', B', e'⟩ := i'
      exact ⟨n + n', _, (normalized_inverse_add_mul (normalized_inverse_add_mul B (valuation_pow_mul_le differential_height_condition_3 n')).2 (normalized_inverse_add_mul B' (valuation_pow_mul_le differential_height_condition_3 n)).2).1, fun y ε t => by
        simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, e y ε t, e' y ε t, map_add]; push_cast; ring⟩
    | mul_X q l i =>
      obtain ⟨n, f, B, e⟩ := i
      exact ⟨n, _, (normalized_inverse_add_mul B (constant_has_normalized_inverse_data (b l))).2, fun y ε t => by
        simp only [Pi.mul_apply, e y ε t, map_mul, eval₂Hom_X']; push_cast; ring⟩
  obtain ⟨n', f, ProductCoordinateModel, valuation_subring_tuple_condition⟩ := key
  have mixed_anticommutator_eq_scaled_delta : ∃ y ∈ D.analytic_sequence_of_auxiliary_hypotheses U c, ScaledLaurentMonomialData v C (W.i δ.j) y ∧ v.V.valuation ((f * G) y) = 1 := by
    have c := ch (ε := (x.comp ι).comp δ.lam) t
    obtain ⟨z, h_mem_446, specialize_integer_variables⟩ := (mem_normalized_weight_iff c.1).1 (cartier_operator_inverse (local_action_le_weight A c finite_intersection_property.2) (valuation_space_mono (sup_le (subspace_le_valuation_weight (ε := (x.comp ι).comp δ.lam) t) (specialization_le_weight A c.1)) coordinate_evaluation_condition))
    have g1 := valuation_bound_of_derivation_basis (differential_height_condition_3.1 y c) h_mem_446 (by rw [((h_loc_6979 y c.1 c.2.1).mul specialize_integer_variables).lift_unique_of_jacobian (mul_inv_cancel₀ com_109 ▸ valuation_degree_bound_aux c.1), map_one])
    refine ⟨y, hy, c, ?_⟩
    rw [Pi.mul_apply, valuation_subring_tuple_condition y ((x.comp ι).comp δ.lam) t, map_mul, map_mul, map_pow, g1, reduction_eq_one_iff.1 fun w => evr_100 ((RingHom.congr_fun map_zeta_ratio_inv_action β).trans w)]
    simp
  have automorphic_norm_condition := (normalized_inverse_add_mul ProductCoordinateModel differential_height_condition_3).2
  obtain ⟨j, α, a1, a2, a3, le_one_sub_inv_mul, c', w⟩ := den M cp U hU _ _ _ automorphic_norm_condition automorphic_norm_condition (fun _ => rfl) mixed_anticommutator_eq_scaled_delta mixed_anticommutator_eq_scaled_delta
  have w := valuation_bound_of_derivation_basis (automorphic_norm_condition.1 _ c') (automorphic_norm_condition.1 _ c') w
  have g1 := valuation_bound_of_derivation_basis (differential_height_condition_3.1 _ c') (ProductCoordinateModel.1 _ c') (mul_comm (f _) _ ▸ w)
  obtain ⟨ε, t'⟩ := exists_valuation_ring_lift (S := δ.S) v fun q u => (op q u).elim fun _ u => (mem_normalized_weight_iff c'.1).1 (cancel_invertible_power com_109 ((mem_normalized_weight_iff c'.1).2
    ⟨_, (v.V.valuation_le_one_iff _).1 (by rw [map_inv₀, g1, inv_one]), A.exi_104 (h_loc_6979 _ c'.1 c'.2.1) fun e => by simp [e] at g1⟩) (local_action_le_weight A c' u))
  obtain ⟨ζ', unit_equation_ratio_height_le, four_tuple_coordinates⟩ := blm_100 _ ((residue _).comp (eval₂Hom ε b)) (reduction_eq_one_iff.2 (by
    simpa only [Pi.mul_apply, valuation_subring_tuple_condition _ ε t', map_mul, map_pow, g1, one_pow, one_mul, mul_one] using w))
  obtain ⟨x₁, ⟨rfl, h_loc_6351⟩, -⟩ := (smo_100 _ _ _ exists_unique_adic_variable_lift).1 v.V ε (ζ'.comp η') (by
    rw [RingHom.comp_assoc, ← cm, ← RingHom.comp_assoc, unit_equation_ratio_height_le]; exact RingHom.ext fun q => congrArg (residue v.V) (eval₂Hom_C _ _ q))
  obtain ⟨x', rfl, E', o⟩ := on tendsto_of_completion_fixed P h (x₀ := x₁) t'
  exact ⟨α, x', E', ⟨⟨j, a1⟩, a2, a3, le_one_sub_inv_mul⟩, o, (sum_mul_vec_smul ζ' x' _ unit_equation_ratio_height_le h_loc_6351.symm).1 four_tuple_coordinates⟩

end finite_scale_index.extended_lie_algebra.uniformized_torsion_subgroup
