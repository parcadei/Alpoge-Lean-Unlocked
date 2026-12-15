import P.AffineRelationSystem_M41489
import P.ExistsQuarticDuplicationMatrix_M73808
import P.ExistsSquareDecompositionOfQuartic_M72368
import P.HeightLeProjectedHeightAddConst_M72279
set_option autoImplicit false

namespace ValuedPolynomialAlgebra.ValuedPolynomialMatrices
end ValuedPolynomialAlgebra.ValuedPolynomialMatrices
namespace AlgebraicCoordinates.ValuedPolynomialMatrices
open ValuedPolynomialAlgebra ValuedPolynomialAlgebra.ValuedPolynomialMatrices
variable [lie_coordinate_transform]
open MvPolynomial Matrix ValuedFieldExtensions_6 E291425 ValuedFieldExtensions_3 ValuedFieldExtensions_3.Moc_101 ArithmeticPolynomials_5 Submodule
open Fintype (card)
attribute [local irreducible] ArithmeticPolynomials_5.exists_ring_maps_with_nilpotent_images
theorem block_mem_lie_algebra_iff {ι κ Q L : Type} [Field Q] [Field L] [Algebra Q L] (w : ι → L) (y : κ → Q) :
    (aeval w : MvPolynomial ι Q →ₐ[Q] L) ∘ C ∘ y = algebraMap Q L ∘ y := _root_.funext fun _ => aeval_C _ _

theorem coefficient_bound_of_algebraic_independence {e δ t j : ℕ} (he : e ≤ j) (hd : δ ≤ j) (ht : t ≤ T 6 j) : e + 1 + (0 : Fin 2) + (e + 1 + (1 : Fin 2)) +
    δ * (e + 1 + (1 : Fin 2)) + (t + δ) * (e + 1 + (1 : Fin 2)) ≤ T 10 j := by
  have r : ∀ i a, a ≤ j + 2 → Le i (T 6 j) a := fun i a h => .measure_singleton_eq_zero (h.trans ((Nat.add_le_add_left (by omega) j).trans (term_le_fibre_bound 6 _)))
  rw [Fin.val_zero, Fin.val_one]
  have a := r 0 (e + 1 + 1) (by omega)
  have b := r 0 δ (by omega)
  exact flat_local_transfer_1 3 6 ((((r 0 (e + 1 + 0) (by omega)).add a).add (b.mul a)).add (((Le.measure_singleton_eq_zero (j := 0) ht).add b).mul (a.mono (k := 1))))
theorem matrix_reduction_of_auxiliary_bounds {ι : Type} [Fintype ι] [DecidableEq ι] {t j : ℕ} (n1 : card ι ≤ T 14 j) (ht : t ≤ T 14 j) :
    card (ι × (Fin t → ι)) + card (ι × ι × (Fin t → ι)) * T 20 (T 14 j) + 2 ≤ T 40 j := by
  have r : Le 3 (T 14 j) (card (ι × (Fin t → ι))) := .hei_100 (Fintype.card_prod _ _).le ((Le.measure_singleton_eq_zero n1).mul
    (.hei_100 (bounded_weighted_family_estimate n1 ht (lt_of_lt_of_le (by norm_num) (contains_special_linear_growth 14 j))) ((Le.measure_singleton_eq_zero (j := 0) le_rfl).pow (.measure_singleton_eq_zero le_rfl))))
  exact flat_local_transfer_1 24 14 (Le.add (r.mono.add ((Le.hei_100 (Fintype.card_prod _ _).le ((Le.measure_singleton_eq_zero n1).mul r)).mono.mul ((Le.measure_singleton_eq_zero (j := 0) le_rfl).T 20))) Le.exists_exponential_counting_parameters)

set_option maxHeartbeats 800000 in
theorem zpow_mul_mem_padic_int_iff (polynomial_condition_of_trace : cocharacter_valuation_extension_condition) : number_field_polynomial_height_condition_6 := fun M κ δ D k G ok j ε integral_matrix_hypotheses_transfer h_loc_4884 homogeneous_relation_matrix ⟨A, B, Y, le, weierstrass_coordinate_data, h_le_1636, exi_145, hY⟩ => by
  have e1 := lie_coordinate_transform.one.trans h_loc_4884
  obtain ⟨t, ht, G', hG⟩ := polynomial_condition_of_trace M κ δ D k G ok
  have two := D.two
  have transcendence_basis_specialization_step := ok.le
  obtain ⟨L, _, _, x, φ, hx, top, hφ⟩ := exists_field_endomorphism_of_stable_prime D.prime (F := D.F) fun P =>
    ⟨Moc_101.prime_quotient_substitution_relations D.prime D.hom D.induced_element_map (by omega) D.maps D.nd, D.maps P⟩
  obtain ⟨τ, t0, hτ⟩ : ∃ τ : (OrthogonalTripotentDecomposition M base_field ⧸ D.I) →ₗ[base_field] L, LinearMap.ker τ = ⊥ ∧ ∀ P, τ (Ideal.Quotient.mk D.I P) = aeval x P :=
    ⟨(Ideal.Quotient.liftₐ D.I (aeval x) fun P => (hx P).2).toLinearMap, LinearMap.ker_eq_bot'.2 fun a z => by
      obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact Ideal.Quotient.eq_zero_iff_mem.2 ((hx P).1 z), fun _ => rfl⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ∀ a, Fin (A.r a) → OrthogonalTripotentDecomposition M base_field, ∀ a i, Ψ a i = scaled_ratio_mem_valuation_subring (B a i) (A.P a) := ⟨_, fun _ _ => rfl⟩
  have hom : ∀ a i, (Ψ a i).IsHomogeneous (A.e + 1 + a) := fun a i => hΨ a i ▸ homogeneous_linear_combination_2 _ (A.hom a)
  have c : ∀ a, LinearIndependent base_field (aeval x ∘ Ψ a) ∧
      span base_field (Set.range (aeval x ∘ Ψ a)) = span base_field (Set.range fun i => aeval x (A.P a i)) := fun a => by
    have := (A.ind a).map' τ t0
    simp only [Function.comp_def, hτ, hΨ, aeval_scaled_sum] at this ⊢
    exact homogeneous_relations_change_basis (h_le_1636 a) this
  have hm : span base_field (Set.range (aeval x ∘ Ψ 1)) = thi_100 base_field x (aeval x ∘ Ψ 0) := by
    have := congrArg (Submodule.map τ) A.mul
    simp only [map_span, ← Set.range_comp, Function.comp_def, hτ] at this
    simp only [map_mul, aeval_X] at this
    rw [field_realization_eq_coordinates, (c 0).2, (c 1).2, ← field_realization_eq_coordinates, this]
  have h0 := (c 0).1.ne_zero ⟨0, A.ne⟩
  have reindex_sigma_of_admissible : LinearIndependent base_field x := Fintype.linearIndependent_iff.2 fun v z i => by
    have := congrArg (eval (Pi.single i 1)) (homogeneous_relation_matrix.1 (scaled_ratio_mem_valuation_subring v X) ((hx _).1 (by simpa only [aeval_scaled_sum, aeval_X] using z))
      (homogeneous_linear_combination_2 _ (isHomogeneous_X base_field)))
    simpa [eval_linear_fraction_generators] using this
  have base_bound_of_witness : ∀ i, φ (x i) = aeval x (D.F i) := fun i => by simpa using hφ (X i)
  choose f hf using fun i => homogeneous_evaluation_as_linear_combination (D.induced_element_map i) x
  choose g' hg' using fun i l => homogeneous_evaluation_as_linear_combination ((hG i).2 l) x
  simp only [← base_bound_of_witness] at hf
  have level_correspondence_compatibility_1 : ∀ (y : PeriodIsogenyData (Fin (M + 1)) (Fin (A.r 0)) (Fin (A.r 1)) δ t → base_field) k,
      E ⟨0, A.ne⟩ (algebraMap base_field L ∘ y) (aeval x ∘ Ψ 0) (aeval x ∘ Ψ 1) (φ ∘ aeval x ∘ Ψ 1) k = 0 ↔ ∀ z : Y,
        E ⟨0, A.ne⟩ y (aeval z.1 ∘ Ψ 0) (aeval z.1 ∘ Ψ 1) (aeval (cont_diff_at_complex_linear_apply D.F z.1) ∘ Ψ 1) k = 0 := fun y k => by
    obtain ⟨e, l, h⟩ := exists_bounded_homogeneous_degree ⟨0, A.ne⟩ y (hom 0) (hom 1) (q' := bind₁ D.F ∘ Ψ 1) (fun i => (hom 1 i).aeval _ D.induced_element_map) k
    have a : ∀ z : number_field_coordinates M, E ⟨0, A.ne⟩ y (aeval z ∘ Ψ 0) (aeval z ∘ Ψ 1) (aeval (cont_diff_at_complex_linear_apply D.F z) ∘ Ψ 1) k =
        aeval z (E ⟨0, A.ne⟩ (C ∘ y) (Ψ 0) (Ψ 1) (bind₁ D.F ∘ Ψ 1) k) := fun z => by
      rw [map_polynomial_expression, block_mem_lie_algebra_iff]
      congr 1
      exact _root_.funext fun i => (aeval_bind₁ _ _ _).symm
    rw [show φ ∘ aeval x ∘ Ψ 1 = aeval x ∘ bind₁ D.F ∘ Ψ 1 from _root_.funext fun i => hφ _, ← block_mem_lie_algebra_iff x, ← map_polynomial_expression, hx]
    refine ⟨fun m z => (a z).trans ((hY z z.2).1 m), fun m => by_contra fun n => ?_⟩
    obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := exi_145 _ ⟨n, e, l.trans (coefficient_bound_of_algebraic_independence (by omega) (by omega) (box_integer_coordinates ht)), h⟩
    exact determinant_product_equations_of_fintype ((a z).symm.trans (m ⟨z, map_zeta_ratio_inv_action⟩))
  obtain ⟨y₀, a0, a1⟩ := ex φ h0 (c 1).1 reindex_sigma_of_admissible hm hf (G := g') fun i => by
    simpa only [map_sub, map_pow, map_sum, map_mul, aeval_X, sub_eq_zero, hg', base_bound_of_witness] using (hx _).2 (hG i).1
  have hh : ∀ (z : Y) a, ∀ w ∈ ({z.1, cont_diff_at_complex_linear_apply D.F z.1} : Set (number_field_coordinates M)), affineHeight_1 (aeval w ∘ Ψ a) ≤ ε := fun z a w m =>
    (congrArg affineHeight_1 (_root_.funext fun i => (congrArg (eval w) (hΨ a i)).trans (eval_linear_combination_eq_dot_product _ _ _))).trans_le ((hY z z.2).2 a w m)
  have n0 : 0 < T 14 j := lt_of_lt_of_le (by norm_num) (contains_special_linear_growth 14 j)
  have n1 : card (Fin (M + 1)) ≤ T 14 j := (Fintype.card_fin _).trans_le (exists_alg_hom_of_relations 14)
  obtain ⟨y, exi_122, evr_100, blm_100⟩ := analytic_bound_of_arithmetic_data (σ := Y) ⟨0, A.ne⟩ n1 ((Fintype.card_fin _).trans_le (exists_alg_hom_of_relations 14)) ((Fintype.card_fin _).trans_le (exists_alg_hom_of_relations 14))
    (exists_alg_hom_of_relations 14) (box_integer_coordinates ht) ((Fintype.card_coe Y).trans_le weierstrass_coordinate_data) n0 e1 (fun z => hh z 0 _ (.inl rfl)) (fun z => hh z 1 _ (.inl rfl))
    (fun z => hh z 1 _ (.inr rfl)) a0 fun z k => (level_correspondence_compatibility_1 y₀ k).1 (a1 k) z
  obtain ⟨g, s, u, symmetric_shear_conjugation, s0, hu⟩ := exists_quartic_duplication_matrix φ h0 (c 1).1 hm hf (fun V => homogeneous_relation_matrix.2 L x φ V (Ideal.ext hx) top (_root_.funext base_bound_of_witness)) exi_122
    fun k => (level_correspondence_compatibility_1 y k).2 fun z => evr_100 z k
  have U : aeval x ∘ (fun i => scaled_ratio_mem_valuation_subring (g i) X) = u := _root_.funext fun i => by
    simpa only [Function.comp_apply, aeval_scaled_sum, aeval_X] using (hu i).1
  have U' : ∀ z : number_field_coordinates M, aeval z ∘ (fun i => scaled_ratio_mem_valuation_subring (g i) X) = g *ᵥ z := fun z => _root_.funext fun i => eval_linear_fraction_generators _ _
  have key : ∀ z : number_field_coordinates M, D.I ≤ eval_eq_zero_of_mapped_theta_vanishing base_field z → δ * affineHeight_1 (g *ᵥ z) + 2 * lie_coordinate_transform.ω ≤ (T 40 j : ℕ) * ε + affineHeight_1 (g *ᵥ cont_diff_at_complex_linear_apply D.F z) := fun z hz => by
    have tr : ∀ P P' : OrthogonalTripotentDecomposition M base_field, aeval x P = aeval x P' → aeval z P = aeval z P' := fun P P' h =>
      sub_eq_zero.1 ((map_sub _ _ _).symm.trans (hz ((hx _).1 ((map_sub _ _ _).trans (sub_eq_zero.2 h)))))
    have shifted_commutator_sandwich_eq_zero : g *ᵥ cont_diff_at_complex_linear_apply D.F z = s • admissible_weight_valuation_bound_1 y (g *ᵥ z) := _root_.funext fun i => by
      have := tr (bind₁ D.F (scaled_ratio_mem_valuation_subring (g i) X)) (C s * admissible_weight_valuation_bound_1 (C ∘ y) (fun i => scaled_ratio_mem_valuation_subring (g i) X) i) (by
        rw [← hφ, map_mul, map_weight_valuation_bound, block_mem_lie_algebra_iff, U, aeval_C, ← (hu i).2.1, ← U]; rfl)
      rw [aeval_bind₁, map_mul, map_weight_valuation_bound, block_mem_lie_algebra_iff, U', aeval_C] at this
      exact (congrFun (U' _) i).symm.trans this
    have mul_106 := con_101 blm_100 (u := g *ᵥ z) (v := admissible_weight_valuation_bound_1 y (g *ᵥ z)) fun i => by
      have := tr (scaled_ratio_mem_valuation_subring (g i) X ^ (t + δ)) (∑ l, bilinear_mem_span_of_mem_span (C ∘ y) (fun i => scaled_ratio_mem_valuation_subring (g i) X) i l * admissible_weight_valuation_bound_1 (C ∘ y) (fun i => scaled_ratio_mem_valuation_subring (g i) X) l) (by
        simp only [map_pow, map_sum, map_mul, map_weight_valuation_bound, map_bilinear_generator, block_mem_lie_algebra_iff, U]
        exact (congrArg (· ^ (t + δ)) (congrFun U i)).trans (hu i).2.2)
      simp only [map_pow, map_sum, map_mul, map_weight_valuation_bound, map_bilinear_generator, block_mem_lie_algebra_iff, U'] at this
      exact (congrArg (· ^ (t + δ)) (congrFun (U' z) i)).symm.trans this
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := matrix_reduction_of_auxiliary_bounds n1 (box_integer_coordinates ht)
    have scaled_product_le_scaled_sq := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 ad_mul_vec_eq_inclusion_mul_ad_mul_projection) (zero_le_one.trans e1)
    have card_orthogonal_set_le := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) (card (Fin (M + 1) × (Fin t → Fin (M + 1))))) e1
    rw [shifted_commutator_sandwich_eq_zero, affine_height_smul _ s0]
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, add_mul, add_mul, mul_assoc, Nat.cast_ofNat] at scaled_product_le_scaled_sq
    linarith
  obtain ⟨C, hC⟩ := ValuedPolynomialAlgebra.G.height_linear_forms_le (fun i => scaled_ratio_mem_valuation_subring (g i) X) fun i => homogeneous_linear_combination_2 _ (isHomogeneous_X base_field)
  refine ⟨g, symmetric_shear_conjugation, fun z ⟨_, hz, _, sl⟩ => ?_⟩
  obtain ⟨n, h | h⟩ := sl.mem_of_iterate_smul_relation two (fun v => affineHeight_1 (g *ᵥ v)) fun v => (congrArg affineHeight_1 (U' v)).ge.trans (hC v)
  · exact h.trans (mul_le_mul (Nat.ofNat_le_cast.2 (le_trans (by norm_num) (contains_special_linear_growth 40 j))) h_loc_4884 (zero_le_one.trans lie_coordinate_transform.one) (Nat.cast_nonneg _))
  refine le_of_add_le_add_right (h.trans (key _ ?_))
  clear h
  induction n with
  | zero => exact hz
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact fun P h => (aeval_bind₁ _ _ _).symm.trans (ih (D.maps P h))

end AlgebraicCoordinates.ValuedPolynomialMatrices
