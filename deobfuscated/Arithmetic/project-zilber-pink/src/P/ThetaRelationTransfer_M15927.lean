import P.ExistsPowBound_M37232
import P.GermDerivationRealSpanCondition_M89277
import P.LieSubalgebraPolynomialBound_M43306
import P.SumPullbackEqOfBilinearFormEq_M85187
import P.ExistsGenericPointOfPrime_M22477
import P.FrobeniusSemilinearGeneration_M35889
import P.BlockDiagonalAdjoint_M55655
import P.MemGeneratedSubmodule_M89282
import P.CommuteOrBoundedCommonMultiple_M06148
import P.ExistsSectionDerivativeMatrix_M65118
set_option autoImplicit false
noncomputable section
section
open Matrix
namespace SiegelGeometry.weighted_degree_sequence_condition
theorem polynomial_model_condition_holds_1 : polynomial_model_condition := by
  intro p _ R₀ hR hg₀
  refine ⟨2 * Fintype.card p ^ 2 + 4 * Fintype.card p + 1, (by
    have exi_122 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 0 hg₀)
    refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 0) hR ?_)
    repeat' first
      | with_reducible exact exi_122 _
      | with_reducible apply PolynomialMatrix_4.Le.add
      | with_reducible apply PolynomialMatrix_4.Le.mul
      | with_reducible apply PolynomialMatrix_4.Le.pow
      | with_reducible apply PolynomialMatrix_4.Le.norm_group_error_le
      | with_reducible apply PolynomialMatrix_4.Le.max
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.bounded_sum_nat_ceil
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.add
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.mul
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.pow
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.max
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_pair
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_quad
      | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)
      | (apply PolynomialMatrix_4.abs_le_iterate.bounded_projection_nat_cast; norm_num; done)), fun B hB => ?_⟩
  set P := Fintype.card p with hP
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have h_loc_24806 : (P : ℝ) + 1 ≤ B ^ P := by
    have h1 : ((P + 1 : ℕ) : ℝ) ≤ ((2 ^ P : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self (n := P)
    push_cast at h1
    exact h1.trans (pow_le_pow_left₀ (by norm_num) hB P)
  have hfac : ∀ n ≤ P, (n.factorial : ℝ) ≤ B ^ (P * P) := fun n hn => by
    have h1 : (n.factorial : ℝ) ≤ (P : ℝ) ^ P := by
      exact_mod_cast (Nat.factorial_le hn).trans (Nat.factorial_le_pow P)
    calc (n.factorial : ℝ) ≤ (P : ℝ) ^ P := h1
      _ ≤ (B ^ P) ^ P := pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) P
      _ = B ^ (P * P) := by rw [← pow_mul]
  have hb1 : (1 : ℝ) ≤ (P : ℝ) * B ^ 2 + 1 := by
    have : (0 : ℝ) ≤ (P : ℝ) * B ^ 2 := by positivity
    linarith
  have ten_101 : ∀ n ≤ P, ((P : ℝ) * B ^ 2 + 1) ^ n ≤ B ^ (P * (P + 2)) := fun n hn => by
    have submodule_independence : (1 : ℝ) ≤ B ^ 2 := one_le_pow₀ hB1
    have h1 : (P : ℝ) * B ^ 2 + 1 ≤ B ^ (P + 2) := by
      rw [pow_add]; nlinarith
    calc ((P : ℝ) * B ^ 2 + 1) ^ n ≤ ((P : ℝ) * B ^ 2 + 1) ^ P := pow_le_pow_right₀ hb1 hn
      _ ≤ (B ^ (P + 2)) ^ P := pow_le_pow_left₀ (by linarith) h1 P
      _ = B ^ (P * (P + 2)) := by rw [← pow_mul, mul_comm]
  constructor
  · intro n x hx hli t μ ht i
    have h_le_6114 : n ≤ P := by
      have := hli.fintype_card_le_finrank
      simpa [Module.finrank_fintype_fun_eq_card] using this
    have hp : Nonempty p := by
      rw [← Fintype.card_pos_iff, ← hP]; have := i.2; omega
    obtain ⟨a⟩ := hp
    have hμ : 0 ≤ μ := (abs_nonneg _).trans (ht a)
    have h := independent_linear_combination_coeff_bound B hB1 x hx hli t μ ht i
    have hn' : (n : ℝ) ≤ B ^ P := by
      have : (n : ℝ) ≤ P := by exact_mod_cast h_le_6114
      linarith
    have hP' : (P : ℝ) ≤ B ^ P := by linarith
    refine h.trans ?_
    calc ((n : ℝ) * (n.factorial * ((P : ℝ) * B ^ 2 + 1) ^ n)) * ((P : ℝ) * B * μ)
        ≤ (B ^ P * (B ^ (P * P) * B ^ (P * (P + 2)))) * (B ^ P * B * μ) := by
          gcongr
          · exact hfac n h_le_6114
          · exact ten_101 n h_le_6114
      _ = B ^ (2 * P ^ 2 + 4 * P + 1) * μ := by
          rw [← pow_succ, ← pow_add, ← pow_add, ← mul_assoc, ← pow_add]
          congr 2
          ring
  · intro s hs
    obtain ⟨Δ, hΔ, h_loc_12244, h_loc_10125⟩ := exists_bounded_determinant_certificate B hB1 s hs
    refine ⟨Δ, hΔ, h_loc_12244.trans ?_, h_loc_10125⟩
    calc (P.factorial : ℝ) * ((P : ℝ) * B ^ 2 + 1) ^ P ≤ B ^ (P * P) * B ^ (P * (P + 2)) :=
          mul_le_mul (hfac P le_rfl) (ten_101 P le_rfl) (by positivity) (by positivity)
      _ = B ^ (P * P + P * (P + 2)) := (pow_add _ _ _).symm
      _ ≤ B ^ (2 * P ^ 2 + 4 * P + 1) := pow_le_pow_right₀ hB1 (by nlinarith)
end SiegelGeometry.weighted_degree_sequence_condition
end

section
namespace SiegelGeometry.weighted_degree_sequence_condition
open Matrix Complex Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility exists_integral_lift_of_integer RelatedMatrixImages)
open MvPolynomial (eval)
theorem theta_relation_transfer_1 : signed_level_modular_matrix_condition → polynomial_model_condition → polynomial_model_bound := by
  classical
  intro pos gram g R₀ hR hg₀
  let p := (power_series_order_ideal g × power_series_order_ideal g) × (power_series_order_ideal g × power_series_order_ideal g)
  have b₀ : Fintype.card p ≤ PolynomialMatrix_4.E 1 R₀ := PolynomialMatrix_4.valuation_comparison_of_relations hR (PolynomialMatrix_4.Le.le_card_order_ideal_quad (PolynomialMatrix_4.Le.measure_singleton_eq_zero hg₀))
  obtain ⟨c₀, b₁, hc₀⟩ := gram p _ (hR.E 1) b₀
  rw [PolynomialMatrix_4.exp_iterate_add] at b₁
  refine ⟨(Fintype.card p + 1) * Fintype.card p + 1 + c₀ + Fintype.card p, (by
    have exi_122 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 2) b₀)
    have evr_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 2) b₁)
    refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 2) hR ?_)
    repeat' first
      | with_reducible exact exi_122 _
      | with_reducible exact evr_100 _
      | with_reducible apply PolynomialMatrix_4.Le.add
      | with_reducible apply PolynomialMatrix_4.Le.mul
      | with_reducible apply PolynomialMatrix_4.Le.pow
      | with_reducible apply PolynomialMatrix_4.Le.norm_group_error_le
      | with_reducible apply PolynomialMatrix_4.Le.max
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.bounded_sum_nat_ceil
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.add
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.mul
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.pow
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.max
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_pair
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_quad
      | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)
      | (apply PolynomialMatrix_4.abs_le_iterate.bounded_projection_nat_cast; norm_num; done)), fun G _ y A K B hA hy hB hb => ?_⟩
  let u : HomogeneousDerivationPolynomial g ℤ →+ (p → ℤ) := AddMonoidHom.mk' (fun z x => z x.1 x.2) fun _ _ => rfl
  let u' : (p → ℤ) →+ HomogeneousDerivationPolynomial g ℤ := AddMonoidHom.mk' (fun z => Matrix.of fun a b => z (a, b)) fun _ _ => rfl
  have hu : ∀ z, u' (u z) = z := fun _ => rfl
  have hy' : group_map_condition fun γ => u (y γ) := by
    intro γ
    obtain ⟨M, hM⟩ := hy γ
    refine ⟨u.comp (M.comp u'), fun δ => ?_⟩
    simp only [AddMonoidHom.comp_apply, hu, hM, map_add, map_nsmul]
  obtain ⟨w, hw, hs⟩ := pos G p _ A K hA hy'
  set ℓ := ((K + 1) ^ Fintype.card p + 1) ^ Fintype.card p with hℓ
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have hB' : 2 ≤ B ^ (ℓ + 1) := hB.trans (le_self_pow₀ hB1 (Nat.succ_ne_zero _))
  have h1 := fun s : Finset (Fin K) => (hc₀ _ hB').2 ((fun j => u (y (w j))) '' s) (by
    rintro _ ⟨j, _, rfl⟩ a
    have := hb _ _ (hw j) a.1 a.2
    rwa [Int.norm_eq_abs] at this)
  choose Δ h0 hle hΔ using h1
  refine ⟨∏ s ∈ Finset.univ.powersetCard (Fintype.card p), Δ s, Finset.prod_pos fun s _ => h0 s, ?_, ?_⟩
  · rw [Nat.cast_prod]
    refine le_trans (b := ∏ _s ∈ (Finset.univ : Finset (Fin K)).powersetCard (Fintype.card p), (B ^ (ℓ + 1)) ^ c₀)
      (by gcongr with s; exact hle s) ?_
    rw [Finset.prod_const, ← pow_mul, ← pow_mul, ← mul_assoc]
    refine pow_le_pow_right₀ hB1 (le_trans (Nat.mul_le_mul_left _ ?_) (nested_power_bound K _ c₀))
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_le_pow _ _
  intro l hl hN φ
  by_cases hF : ∀ γ, {j | Isr_100 l (φ (y (γ * w j)))}.ncard ≤ Fintype.card p
  · exact Or.inr ⟨w, fun γ => (hF γ).trans (Nat.le_add_left _ _)⟩
  left
  obtain ⟨γ, hγ⟩ := not_forall.1 hF
  rw [Set.ncard_eq_toFinset_card'] at hγ
  obtain ⟨s, hsub, hcard⟩ := Finset.exists_subset_card_eq (not_le.1 hγ).le
  obtain ⟨M, hM⟩ := hy γ
  intro δ a b
  let ψ : (p → ℤ) →+ ℤ := (AddMonoidHom.mk' (fun z : HomogeneousDerivationPolynomial g ℤ => z a b) fun _ _ => rfl).comp
    (φ.comp ((AddMonoidHom.id _ + 4 • M).comp u'))
  have hψ : ∀ ε, ψ (u (y ε)) = φ (y (γ * ε)) a b := fun ε => by
    rw [hM]
    rfl
  have h2 := hΔ s (u (y (γ⁻¹ * δ))) (by rw [Set.image_image]; exact hs s hcard.ge _)
  have h3 : ∀ z ∈ Submodule.span ℤ ((fun j => u (y (w j))) '' s), (l : ℤ) ∣ ψ z := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, hj, rfl⟩ := hz
      rw [hψ]
      exact (Set.mem_toFinset.1 (hsub hj)) a b
    | zero => simp
    | add _ _ _ _ h h' => rw [map_add]; exact dvd_add h h'
    | smul r _ _ h => rw [map_zsmul]; exact Dvd.dvd.mul_left h r
  have h4 := h3 _ h2
  rw [map_zsmul, hψ, mul_inv_cancel_left, smul_eq_mul] at h4
  refine ((Nat.prime_iff_prime_int.1 hl).dvd_or_dvd h4).resolve_left fun h => hN ?_
  exact (Int.natCast_dvd_natCast.1 h).trans
    (Finset.dvd_prod_of_mem _ (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hcard⟩))
end SiegelGeometry.weighted_degree_sequence_condition
end

section
set_option linter.deprecated false
namespace SiegelGeometry.weighted_degree_sequence_condition
open Matrix Complex Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility exists_integral_lift_of_integer RelatedMatrixImages)
open MvPolynomial (eval)
variable {g : ℕ}
theorem exists_dimension_bound : polynomial_family_property_1 → germ_derivation_real_span_condition := by
  intro exists_ring_model_of_product_independence g R₀ hR hg₀
  obtain ⟨hmul, bounded_field_representation_one, -⟩ := exists_ring_model_of_product_independence g
  set N := Fintype.card (power_series_order_ideal g × power_series_order_ideal g) with hN
  refine ⟨Module.finrank ℝ (HomogeneousDerivationPolynomial g ℝ) + 2 * (N + 2), (by
    have exi_122 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 0 hg₀)
    refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 0) hR ?_)
    rw [Module.finrank_matrix, Module.finrank_self, hN]
    repeat' first
      | with_reducible exact exi_122 _
      | with_reducible apply PolynomialMatrix_4.Le.add
      | with_reducible apply PolynomialMatrix_4.Le.mul
      | with_reducible apply PolynomialMatrix_4.Le.pow
      | with_reducible apply PolynomialMatrix_4.Le.norm_group_error_le
      | with_reducible apply PolynomialMatrix_4.Le.max
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.bounded_sum_nat_ceil
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.add
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.mul
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.pow
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.max
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_pair
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_quad
      | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)
      | (apply PolynomialMatrix_4.abs_le_iterate.bounded_projection_nat_cast; norm_num; done)), fun G _ σ σ' A y B hB hy hA => ⟨?_, ?_⟩⟩
  · have hB1 : 1 ≤ B := by linarith
    have hNB : (N : ℝ) ≤ B ^ N :=
      (by exact_mod_cast Nat.lt_two_pow_self.le : (N : ℝ) ≤ 2 ^ N).trans (pow_le_pow_left₀ zero_le_two hB N)
    have h1 : has_normalized_inverse_data 1 (1 : HomogeneousDerivationPolynomial g ℤ) := fun i j => by
      rw [one_apply]
      split_ifs <;> simp
    have word : ∀ τ : G →* GermExpressionBound g, (∀ a ∈ A, has_normalized_inverse_data B (τ a).1 ∧ has_normalized_inverse_data B (τ a)⁻¹.1) → ∀ k γ, GeneratedSublattice A k γ →
        has_normalized_inverse_data (B ^ ((N + 2) * k)) (germ_derivation_polynomial (τ γ)) ∧ has_normalized_inverse_data (B ^ ((N + 2) * k)) (germ_derivation_polynomial (τ γ)⁻¹) := by
      rintro τ hτ k _ ⟨L, hL, h_loc_14464, rfl⟩
      suffices h : has_normalized_inverse_data (B ^ ((N + 2) * L.length)) (germ_derivation_polynomial (τ L.prod)) ∧ has_normalized_inverse_data (B ^ ((N + 2) * L.length)) (germ_derivation_polynomial (τ L.prod)⁻¹) by
        have := pow_le_pow_right₀ hB1 (Nat.mul_le_mul_left (N + 2) hL)
        exact ⟨finite_index_span_condition_mono h.1 this, finite_index_span_condition_mono h.2 this⟩
      clear hL
      induction L with
      | nil => simpa [bounded_field_representation_one] using h1
      | cons δ L ih =>
        obtain ⟨h2, h3⟩ := ih fun x hx => h_loc_14464 x (List.mem_cons_of_mem _ hx)
        obtain ⟨h4, h5⟩ := hτ δ (h_loc_14464 δ List.mem_cons_self)
        have abv_100 : N * (B ^ 2 * B ^ ((N + 2) * L.length)) ≤ B ^ ((N + 2) * (L.length + 1)) :=
          (mul_le_mul_of_nonneg_right hNB (by positivity)).trans_eq (by ring)
        rw [List.prod_cons, map_mul, _root_.mul_inv_rev, hmul, hmul, List.length_cons]
        exact ⟨finite_index_span_condition_mono (normalized_inverse_data_mul_1 (normalized_inverse_germ h4 h5) h2) abv_100,
          finite_index_span_condition_mono (normalized_inverse_data_mul_1 h3 (normalized_inverse_germ h5 (by rwa [inv_inv]))) (by rwa [mul_comm _ (B ^ 2)])⟩
    intro k γ hγ
    obtain ⟨h2, h3⟩ := word σ (fun a ha => ⟨(hA a ha).1, (hA a ha).2.1⟩) k γ hγ
    obtain ⟨-, h4⟩ := word σ' (fun a ha => (hA a ha).2.2) k γ hγ
    rw [← pow_mul]
    have h5 : B ^ ((N + 2) * k) ≤ B ^ ((Module.finrank ℝ (HomogeneousDerivationPolynomial g ℝ) + 2 * (N + 2)) * (k + 1)) :=
      pow_le_pow_right₀ hB1 (Nat.mul_le_mul (by omega) (by omega))
    refine ⟨finite_index_span_condition_mono (normalized_inverse_data_mul_1 (normalized_inverse_data_mul_1 h2 hy) h4) ?_, finite_index_span_condition_mono h2 h5, finite_index_span_condition_mono h3 h5⟩
    calc (N : ℝ) * (N * (B ^ ((N + 2) * k) * B) * B ^ ((N + 2) * k))
        ≤ B ^ N * (B ^ N * (B ^ ((N + 2) * k) * B) * B ^ ((N + 2) * k)) := by gcongr
      _ = B ^ (2 * (N + 2) * k + 2 * N + 1) := by ring
      _ ≤ _ := pow_le_pow_right₀ hB1 (by nlinarith [Nat.zero_le (Module.finrank ℝ (HomogeneousDerivationPolynomial g ℝ) * (k + 1))])
  set o : G → HomogeneousDerivationPolynomial g ℤ := fun γ => germ_derivation_polynomial (σ γ) * y * germ_derivation_polynomial (σ' γ)⁻¹ with ho
  have tmul : ∀ a b : HomogeneousDerivationPolynomial g ℤ, etale_solution_span_pow (a * b) = etale_solution_span_pow a * etale_solution_span_pow b := fun a b => Matrix.map_mul (f := Int.castRingHom ℝ)
  let U : ℕ → Submodule ℝ (HomogeneousDerivationPolynomial g ℝ) := fun k => Submodule.span ℝ (Set.range fun γ : {γ // GeneratedSublattice A k γ} => etale_solution_span_pow (o γ))
  have transport_cartan_weight : ∀ k m γ, k ≤ m → GeneratedSublattice A k γ → GeneratedSublattice A m γ := fun k m γ h ⟨L, h1, h2⟩ => ⟨L, h1.trans h, h2⟩
  obtain ⟨k, hk, hU⟩ := exists_stabilization_le_finrank U fun k => Submodule.span_mono (by
    rintro _ ⟨γ, rfl⟩
    exact ⟨⟨γ.1, transport_cartan_weight _ _ _ (Nat.le_succ k) γ.2⟩, rfl⟩)
  have exists_square_parameter_configuration : ∀ a γ, etale_solution_span_pow (o (a * γ)) = etale_solution_span_pow (germ_derivation_polynomial (σ a)) * etale_solution_span_pow (o γ) * etale_solution_span_pow (germ_derivation_polynomial (σ' a)⁻¹) := fun a γ => by
    simp only [ho, map_mul, _root_.mul_inv_rev, hmul, tmul, Matrix.mul_assoc]
  have szp_100 : ∀ γ ∈ Submonoid.closure A, etale_solution_span_pow (o γ) ∈ U k := fun γ hγ => by
    induction hγ using Submonoid.closure_induction_left with
    | one => exact Submodule.subset_span ⟨⟨1, [], Nat.zero_le _, by simp, rfl⟩, rfl⟩
    | mul_left a ha γ _ ih =>
      rw [exists_square_parameter_configuration]
      refine Submodule.span_le (p := (U k).comap ((LinearMap.mulRight ℝ (etale_solution_span_pow (germ_derivation_polynomial (σ' a)⁻¹))).comp
        (LinearMap.mulLeft ℝ (etale_solution_span_pow (germ_derivation_polynomial (σ a)))))) |>.2 ?_ ih
      rintro _ ⟨⟨_, L, h1, h2, rfl⟩, rfl⟩
      refine hU (Submodule.subset_span ⟨⟨a * L.prod, a :: L, by simpa using h1, ?_, List.prod_cons⟩, exists_square_parameter_configuration _ _⟩)
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      exacts [ha, h2 x hx]
  obtain ⟨κ, a, -, commuting_matrix_polynomial_relation, hli⟩ := exists_linearIndependent' ℝ fun γ : {γ // GeneratedSublattice A k γ} => etale_solution_span_pow (o γ)
  have : Finite κ := hli.finite
  have : Fintype κ := Fintype.ofFinite κ
  have hc := hli.fintype_card_le_finrank
  let e := (Fintype.equivFin κ).symm
  refine ⟨_, fun i => (a (e i)).1, by omega, fun i => transport_cartan_weight _ _ _ (by omega) (a (e i)).2, hli.comp e e.injective,
    fun γ hγ => ?_⟩
  refine Submodule.span_mono ?_ (commuting_matrix_polynomial_relation.symm.le (szp_100 γ hγ))
  rintro _ ⟨i, rfl⟩
  obtain ⟨i, rfl⟩ := e.surjective i
  exact ⟨_, ⟨i, rfl⟩, rfl⟩
end SiegelGeometry.weighted_degree_sequence_condition
end

section
namespace SiegelGeometry.weighted_degree_sequence_condition.G
open Matrix Complex Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility exists_integral_lift_of_integer RelatedMatrixImages)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem polynomial_relation_of_trace_nondegeneracy : coefficientNorm_1 → period_coordinate_list → exponential_coordinate_list → lie_trace_nondegeneracy → polynomial_family_property_1 → exists_pos_def_pairing_matrix → polynomial_determinant_condition_1 := fun l1 _ exists_affine_fourth_power_repr count_le_succ_height_mul_pi _ t2 g R₀ hR hg₀ => by
  obtain ⟨-, -, t2⟩ := t2 g
  refine ⟨Fintype.card (power_series_order_ideal g × power_series_order_ideal g) + 1, (by
    have exi_122 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 0 hg₀)
    refine PolynomialMatrix_4.le_exp_bound_of_le (PolynomialMatrix_4.le_succ_iterate_of_abs_le (k := 0) hR ?_)
    repeat' first
      | with_reducible exact exi_122 _
      | with_reducible apply PolynomialMatrix_4.Le.add
      | with_reducible apply PolynomialMatrix_4.Le.mul
      | with_reducible apply PolynomialMatrix_4.Le.pow
      | with_reducible apply PolynomialMatrix_4.Le.norm_group_error_le
      | with_reducible apply PolynomialMatrix_4.Le.max
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.bounded_sum_nat_ceil
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.add
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.mul
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.pow
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.max
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_pair
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_quad
      | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)
      | (apply PolynomialMatrix_4.abs_le_iterate.bounded_projection_nat_cast; norm_num; done)), le_add_of_nonneg_left (Nat.cast_nonneg _), fun 𝔩 τ N v hn hp => ?_⟩
  obtain ⟨H, hH, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := t2 τ hn.1
  obtain ⟨a1, -, -, -, -, iterate_ack_le_higher_ack⟩ := count_le_succ_height_mul_pi g 𝔩 τ hn
  obtain ⟨evr_100, blm_100, def_100, par_102⟩ := iterate_ack_le_higher_ack N v hp
  change ∀ Y, cont_diff_at_complex_linear_apply (etale_solution_span_pow v) Y ∈ _ at evr_100
  change ∀ Y ∈ _, cont_diff_at_complex_linear_apply (etale_solution_span_pow v) Y = _ at blm_100
  change ∀ Y Z, (cont_diff_at_complex_linear_apply (etale_solution_span_pow v) Y * Z).trace = (Y * cont_diff_at_complex_linear_apply (etale_solution_span_pow v) Z).trace at def_100
  change ∀ Y, cont_diff_at_complex_linear_apply (etale_solution_span_pow v) _ = _ * cont_diff_at_complex_linear_apply (etale_solution_span_pow v) Y - cont_diff_at_complex_linear_apply (etale_solution_span_pow v) Y * _ at par_102
  change ∀ A B, valuation_nat_eq_one_of_comap_eq A ⬝ᵥ H *ᵥ valuation_nat_eq_one_of_comap_eq B = _ at eva_104
  have hN : (0 : ℝ) < N := by exact_mod_cast hp.1
  have wed_100 : etale_solution_span_pow v * etale_solution_span_pow v = (N : ℝ) • etale_solution_span_pow v := ext_of_apply_eq_1 fun Y => by rw [mul_mem_of_gap_induction, eval_homogeneous_smul, blm_100 _ (evr_100 Y)]
  have blo_104 := J_squared (Fin g) ℝ
  have k : ∀ Y ∈ derivation_residue_set 𝔩, ∀ B, valuation_nat_eq_one_of_comap_eq Y ⬝ᵥ H *ᵥ valuation_nat_eq_one_of_comap_eq B = (complex_of_rooted_direction_system τ * Y * complex_of_rooted_direction_system τ * B).trace := fun Y hY B => by
    have s : Yᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * Y) := eq_neg_of_add_eq_zero_left (specialization_of_mem_residue exists_affine_fourth_power_repr hn.2.1 hY)
    have e : J (Fin g) ℝ * (-(J (Fin g) ℝ * Y) * complex_of_rooted_direction_system τ * B * complex_of_rooted_direction_system τ) = Y * complex_of_rooted_direction_system τ * B * complex_of_rooted_direction_system τ := by
      linear_combination (norm := noncomm_ring) -(blo_104 * Y * complex_of_rooted_direction_system τ * B * complex_of_rooted_direction_system τ)
    rw [eva_104, s, trace_mul_comm, e, trace_mul_comm]
    simp only [mul_assoc]
  have s1 : (etale_solution_span_pow v)ᵀ * H * etale_solution_span_pow v = (N : ℝ) • ((etale_solution_span_pow v)ᵀ * H) := by
    refine Matrix.ext_iff_mulVec.2 fun y => dotProduct_eq _ _ fun x => ?_
    have e1 := k _ (evr_100 (bounded_doubled_coordinates x)) (bounded_doubled_coordinates y)
    have e2 := k _ (evr_100 (bounded_doubled_coordinates x)) (cont_diff_at_complex_linear_apply (etale_solution_span_pow v) (bounded_doubled_coordinates y))
    rw [← def_100, blm_100 _ (a1 _ (evr_100 (bounded_doubled_coordinates x))), smul_mul_assoc, trace_smul, ← e1] at e2
    change (etale_solution_span_pow v *ᵥ x) ⬝ᵥ H *ᵥ (etale_solution_span_pow v *ᵥ y) = _ • ((etale_solution_span_pow v *ᵥ x) ⬝ᵥ H *ᵥ y) at e2
    rw [smul_mulVec, smul_dotProduct]
    simp only [← mulVec_mulVec, mulVec_transpose, ← dotProduct_mulVec]
    rw [dotProduct_comm, e2, dotProduct_comm]
  have hs : (etale_solution_span_pow v)ᵀ * H = H * etale_solution_span_pow v := by
    have := congrArg transpose s1
    simp only [transpose_mul, transpose_smul, transpose_transpose, transpose_eq_of_positive_semidefinite hH.posSemidef, ← mul_assoc] at this
    exact smul_right_injective _ hN.ne' (s1.symm.trans this)
  obtain ⟨f1, f2⟩ := exists_trace_commutator_bound hH hN hs wed_100
  refine ⟨ext_of_apply_eq_1 fun Y => ?_, fun y => ?_, fun B hB h => ?_, fun x hx => ((exists_affine_fourth_power_repr g).2.2.1 𝔩 x).2 fun A hA => ?_,
    fun α h_arg_6425 hc => ⟨hp.1, fun A => ?_⟩⟩
  · simp only [domain_scale_eq_ad_sub, linear_apply_sub, mul_mem_of_gap_induction, ad_apply_eq_commutator, linear_apply_zero, par_102, sub_self]
  · rw [bracket_quadratic_form_le, bracket_quadratic_form_le]
    have : 0 ≤ (y * H⁻¹ * yᵀ * H).trace := by
      by_cases h0 : y = 0
      · simp [h0]
      · exact (trace_transpose_mul_pos_1 hH.inv hH h0).le
    nlinarith [f1 y, mul_nonneg (sq_nonneg (N : ℝ)) this]
  · refine normalized_inverse_mono (normalized_inverse_cast_iff.1 (f2 _ (definable_formula_exists_arrays B h).1 (definable_formula_exists_arrays B h).2)) ?_
    have : 0 ≤ N * B ^ 4 := by positivity
    nlinarith
  · have e := congrArg (fun z => cont_diff_at_complex_linear_apply z (toR A)) hx
    simp only [domain_scale_eq_ad_sub, linear_apply_sub, mul_mem_of_gap_induction, ad_apply_eq_commutator, linear_apply_zero, blm_100 _ (to_real_mem_lie hA), mul_smul_comm, smul_mul_assoc,
      ← smul_sub, sub_eq_zero] at e
    exact ((derivation_residue_set 𝔩).smul_mem_iff hN.ne').1 (e ▸ evr_100 _)
  · obtain ⟨c1, c2⟩ := hp.2 (cont_diff_at_complex_linear_apply (germ_derivation_polynomial α⁻¹) A)
    have e : ∀ (β : GermExpressionBound g) X, exists_derivation_over_algebraic_extension (cont_diff_at_complex_linear_apply (germ_derivation_polynomial β) X) = period_relation_action ℚ β (exists_derivation_over_algebraic_extension X) := fun β X => by
      rw [derivation_action_eq_conjugation, germ_value_mul, germ_value_mul]; rfl
    rw [mul_mem_of_gap_induction, mul_mem_of_gap_induction, e]
    refine ⟨(intertwine_conj_iff hc _).1 c1, fun Y hY => ?_⟩
    have := c2 (period_relation_action ℚ α⁻¹ Y) ((intertwine_conj_iff hc _).2 (by rwa [period_action_inv_cancel]))
    rw [← trace_period_relation_action α, period_relation_action_mul_1, period_action_sub, period_action_inv_cancel, e] at this
    rw [← this]
    congr 3
    conv_lhs => rw [← period_action_inv_cancel α (exists_derivation_over_algebraic_extension A)]
    simp only [period_relation_action, mul_smul_comm, smul_mul_assoc]
end SiegelGeometry.weighted_degree_sequence_condition.G
end

section
namespace SiegelGeometry.weighted_degree_sequence_condition.G
open Matrix Complex Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility exists_integral_lift_of_integer RelatedMatrixImages)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem determinant_product_equations_of_matrix : polynomial_system_reduction_1 → exists_pos_def_pairing_matrix → finite_variable_elimination_condition → commutation_or_bounded_common_multiple := fun symplectic_phase_eq t2 matrix_submodule_bound_combined g R₀ hR hg₀ => by
  obtain ⟨-, -, t2⟩ := t2 g
  obtain ⟨_, -, matrix_submodule_bound_combined⟩ := matrix_submodule_bound_combined g
  set P : ℕ := Fintype.card (power_series_order_ideal g × power_series_order_ideal g) with hP
  obtain ⟨c, e₁, hc⟩ := PolynomialMatrix_4.exists_pow_bound ((P * P : ℕ) * 4 * ((P * P).factorial * ((P : ℝ) ^ 4 + 1) ^ (P * P))) (2 + 2 * (P * P))
  refine ⟨c, (by
    have exi_122 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 0 hg₀)
    refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 0) hR ?_)
    rw [e₁, hP]
    repeat' first
      | with_reducible exact exi_122 _
      | with_reducible apply PolynomialMatrix_4.Le.add
      | with_reducible apply PolynomialMatrix_4.Le.mul
      | with_reducible apply PolynomialMatrix_4.Le.pow
      | with_reducible apply PolynomialMatrix_4.Le.norm_group_error_le
      | with_reducible apply PolynomialMatrix_4.Le.max
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.bounded_sum_nat_ceil
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.add
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.mul
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.pow
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.max
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_pair
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_quad
      | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)
      | (apply PolynomialMatrix_4.abs_le_iterate.bounded_projection_nat_cast; norm_num; done)), fun 𝔩 τ N v n x B hn hp hB hN hx li st => ?_⟩
  obtain ⟨H, hH, bracket_quadratic_form_le, -⟩ := t2 τ hn.1
  obtain ⟨d0, d1, -⟩ := matrix_submodule_bound_combined 𝔩 τ N v hn hp
  let φ : Module.End ℝ (HomogeneousDerivationPolynomial g ℝ) := LinearMap.mulRight ℝ (etale_solution_span_pow v) - LinearMap.mulLeft ℝ (etale_solution_span_pow v)
  have hφ : ∀ y, φ y = y * etale_solution_span_pow v - etale_solution_span_pow v * y := fun _ => rfl
  have hφ' : ∀ y, φ (etale_solution_span_pow y) = etale_solution_span_pow (y * v - v * y) := fun y => by rw [etale_solution_span_sub, homogeneous_eval_mul, homogeneous_eval_mul, hφ]
  have cm : Commute (DomainScaleBound (complex_of_rooted_direction_system τ) (complex_of_rooted_direction_system τ)) φ := by
    ext1 y
    rw [domain_scale_eq_ad_sub] at d0
    simp only [Module.End.mul_apply, domain_scale_eq_ad_sub, hφ]
    linear_combination (norm := noncomm_ring) y * d0 - d0 * y
  have hs : real_span_of_lattice (Set.range x) = Submodule.span ℝ (Set.range fun i => etale_solution_span_pow (x i)) := by
    rw [real_span_of_lattice, ← Set.range_comp]; rfl
  let local_subgroup_bound : Matrix (Fin n) (Fin n) ℤ := of fun i j => derivation_pairing (x i) (x j)
  let h_loc_4988 : Matrix (Fin n) (Fin n) ℤ := of fun i j => derivation_pairing (x i * v - v * x i) (x j * v - v * x j)
  have := symplectic_phase_eq _ (block_diagonal_adjoint (FiniteVariableFamily g ℝ) (FiniteVariableFamily g ℝ)) (lattice_theta_summand (complex_of_rooted_direction_system τ)) φ n (fun i => etale_solution_span_pow (x i)) (4 * N ^ 2)
    ((Int.castRingHom ℝ).mapMatrix local_subgroup_bound) ((Int.castRingHom ℝ).mapMatrix h_loc_4988)
    (fun u w => (bracket_quadratic_form_le u w).trans ((trace_pairing_symmetric (transpose_eq_of_positive_semidefinite hH.inv.posSemidef) (transpose_eq_of_positive_semidefinite hH.posSemidef) _ _).trans (bracket_quadratic_form_le w u).symm))
    (fun u hu => (trace_transpose_mul_pos_1 hH.inv hH hu).trans_eq (bracket_quadratic_form_le u u).symm)
    ((Commute.one_left φ).add_left (((cm.pow_left 2).mul_left
      ((cm.pow_left 2).add_left (Commute.ofNat_left 16 φ))).smul_left _)) d1 li
    (fun i => by
      have m := mem_generated_submodule (Set.mem_range_self (f := x) i)
      rw [← hs]
      simp only [lattice_theta_summand, LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply, pow_two,
        Module.End.ofNat_apply, Module.End.one_apply]
      exact add_mem m (Submodule.smul_mem _ _ (st _ (st _ (add_mem (st _ (st _ m)) (nsmul_mem m _))))))
    (fun i j => ⟨etale_derivation_pairing _ _, by rw [hφ', hφ']; exact etale_derivation_pairing _ _⟩)
  rcases this with h | ⟨h1, h2⟩
  · refine Or.inl fun y hy => sub_eq_zero.1 ?_
    exact map_span_mem_of_generators φ ⊥ (by rintro _ ⟨i, rfl⟩; exact h i) y hy
  have e : (((Int.castRingHom ℝ).mapMatrix local_subgroup_bound).adjugate * (Int.castRingHom ℝ).mapMatrix h_loc_4988).trace =
      ((local_subgroup_bound.adjugate * h_loc_4988).trace : ℤ) := by
    rw [← RingHom.map_adjugate, ← map_mul]; simp [trace]
  rw [e] at h1 h2
  refine Or.inr ⟨(local_subgroup_bound.adjugate * h_loc_4988).trace.natAbs, Int.natAbs_pos.2 (by exact_mod_cast h1), ?_, fun l hl => ?_⟩
  · rw [Nat.cast_natAbs, Int.cast_abs]
    refine h2.trans (le_trans ?_ (hc B hB))
    have hn' : n ≤ P * P := by
      have := li.fintype_card_le_finrank
      rwa [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin] at this
    have hG : ∀ i j, |(Int.castRingHom ℝ).mapMatrix local_subgroup_bound i j| ≤ ((P : ℝ) ^ 4 + 1) * B ^ 2 := fun i j => by
      have := abs_trace_le_card_mul_1 (normalized_inverse_data_mul_2 (normalized_inverse_data_mul_2 (normalized_inverse_data_mul_2 (normalized_inverse_cast_iff.2 (hx i)) normalized_inverse_for_real_variables) (normalized_inverse_transpose (normalized_inverse_cast_iff.2 (hx j)))) normalized_inverse_for_real_variables)
      refine ((congrArg abs (etale_derivation_pairing (x i) (x j))).trans_le this).trans ?_
      rw [← hP]; nlinarith [sq_nonneg B]
    have hd := Matrix.det_le (abv := AbsoluteValue.abs) hG
    rw [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply] at hd
    have o : 1 ≤ ((P : ℝ) ^ 4 + 1) * B ^ 2 := by
      have : (0 : ℝ) ≤ (P : ℝ) ^ 4 := by positivity
      nlinarith [mul_nonneg this (sq_nonneg B)]
    calc _ ≤ ((P * P : ℕ) : ℝ) * (4 * B ^ 2) * ((P * P).factorial * (((P : ℝ) ^ 4 + 1) * B ^ 2) ^ (P * P)) := by
          gcongr
          refine hd.trans ?_
          gcongr
      _ = _ := by rw [mul_pow, ← pow_mul, pow_add]; ring
  · refine Int.natCast_dvd.1 (Finset.dvd_sum fun i _ => relative_derivation_mul_left _ (fun i j => ?_) i i)
    exact Finset.dvd_sum fun p _ => relative_derivation_mul_right (relative_derivation_mul_right (relative_derivation_mul_right (hl i) _) _) _ p p
end SiegelGeometry.weighted_degree_sequence_condition.G
end

section
namespace SiegelGeometry.weighted_degree_sequence_condition.G
open Matrix Complex Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility exists_integral_lift_of_integer RelatedMatrixImages)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem semilinear_orbit_estimate (frobenius_semilinear_generation : germ_derivation_real_span_condition) (cg : commutation_or_bounded_common_multiple) (g R₀ : ℕ) (hR : PolynomialMatrix_4.ContainsSpecialLinear_1 R₀) (hg₀ : g ≤ R₀) : ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 4 R₀ ∧
    ∀ (G : Type) [Group G] (σ σ' : G →* GermExpressionBound g) (A : Set G)
    (y : HomogeneousDerivationPolynomial g ℤ) (B : ℝ) (𝔥 : Lie g) τ N v, 2 ≤ B → has_normalized_inverse_data B y → HomogeneousMonomialCircuit σ A B → HomogeneousMonomialCircuit σ' A B → lie_subspace_compatible 𝔥 τ → HomogeneousMetricData 𝔥 N v →
    (N : ℝ) ≤ B → Stab (DomainScaleBound (complex_of_rooted_direction_system τ) (complex_of_rooted_direction_system τ)) (exists_indicator_witnesses σ σ' A y) → (∀ z ∈ real_span_of_lattice (exists_indicator_witnesses σ σ' A y), z * etale_solution_span_pow v = etale_solution_span_pow v * z) ∨
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l, (∀ z ∈ exists_indicator_witnesses σ σ' A y, Isr_100 l (z * v - v * z)) → l ∣ m := by
  obtain ⟨c₁, b₁, frobenius_semilinear_generation⟩ := frobenius_semilinear_generation g R₀ hR hg₀
  obtain ⟨c₂, b₂, cg⟩ := cg g R₀ hR hg₀
  refine ⟨(c₁ * (c₁ + 1) + 1) * c₂, (by
    have exi_122 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 3) b₁)
    have evr_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 3) b₂)
    refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 3) hR ?_)
    repeat' first
      | with_reducible exact exi_122 _
      | with_reducible exact evr_100 _
      | with_reducible apply PolynomialMatrix_4.Le.add
      | with_reducible apply PolynomialMatrix_4.Le.mul
      | with_reducible apply PolynomialMatrix_4.Le.pow
      | with_reducible apply PolynomialMatrix_4.Le.norm_group_error_le
      | with_reducible apply PolynomialMatrix_4.Le.max
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.bounded_sum_nat_ceil
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.add
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.mul
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.pow
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.max
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_pair
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_quad
      | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)
      | (apply PolynomialMatrix_4.abs_le_iterate.bounded_projection_nat_cast; norm_num; done)), fun G _ σ σ' A y B 𝔥 τ N v hB hy s s' hn hp hN st => ?_⟩
  obtain ⟨b, n, w, -, hw, li, sp⟩ := frobenius_semilinear_generation G σ σ' A y B hB hy fun a ha => ⟨(s a ha).1, (s a ha).2, s' a ha⟩
  have sub : (Set.range fun i => germ_derivation_polynomial (σ (w i)) * y * germ_derivation_polynomial (σ' (w i))⁻¹) ⊆ exists_indicator_witnesses σ σ' A y := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨L, -, h1, h2⟩ := hw i
    exact ⟨w i, h2 ▸ list_prod_mem fun a ha => Submonoid.subset_closure (h1 a ha), rfl⟩
  have e : real_span_of_lattice (Set.range fun i => germ_derivation_polynomial (σ (w i)) * y * germ_derivation_polynomial (σ' (w i))⁻¹) = real_span_of_lattice (exists_indicator_witnesses σ σ' A y) :=
    le_antisymm (Submodule.span_mono (Set.image_mono sub))
      (map_span_mem_of_generators LinearMap.id _ (by rintro _ ⟨γ, h, rfl⟩; exact sp γ h))
  have := cg 𝔥 τ N v n _ (B ^ (c₁ * (c₁ + 1) + 1)) hn hp (hB.trans (translated_subobject_le hB _)) (hN.trans (translated_subobject_le hB _))
    (fun i => normalized_inverse_mono (b c₁ _ (hw i)).1 (by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega))) li
    (by unfold Stab; rwa [e])
  rw [e, ← pow_mul] at this
  exact this.imp_right fun ⟨m, h1, h2, h3⟩ => ⟨m, h1, h2, fun l hl => h3 l fun i => hl _ (sub ⟨i, rfl⟩)⟩
theorem group_condition_of_linear_independence : coefficientNorm_1 → polynomial_family_property_1 → germ_derivation_real_span_condition → finite_variable_elimination_condition → commutation_or_bounded_common_multiple → core_or_bounded_common_multiple := fun l1 _ frobenius_semilinear_generation matrix_submodule_bound_combined cg g R₀ hR hg₀ => by
  obtain ⟨c, b₁, rr⟩ := semilinear_orbit_estimate frobenius_semilinear_generation cg g R₀ hR hg₀
  obtain ⟨_, -, matrix_submodule_bound_combined⟩ := matrix_submodule_bound_combined g
  refine ⟨c, b₁, fun G _ ρ 𝒯 A B T 𝔥 N v F gen hB sh hT h1 h2 h3 s hs hn hp hN => ?_⟩
  have top : ∀ γ, γ ∈ Submonoid.closure A := fun γ => gen ▸ Submonoid.mem_top γ
  set Λ := exists_indicator_witnesses (ρ false) (ρ false) A (is_term_add ((ρ false T).1 - 1))
  have hU : ∀ γ, ∀ x ∈ (real_span_of_lattice Λ).comap (matrix_to_derivation_polynomial ℝ), period_relation_action ℝ (ρ false γ) x ∈ (real_span_of_lattice Λ).comap (matrix_to_derivation_polynomial ℝ) := fun γ x hx => by
    change is_term_add (_ : upper_half_plane_relation g ℝ) ∈ real_span_of_lattice Λ
    rw [period_action_eq_conjugation]; exact lattice_span_mul_mem (indicator_witness_conjugation (top γ)) _ hx
  refine (rr G _ _ A _ B 𝔥 _ N v hB hT sh sh hn hp hN (map_span_mem_of_generators _ _ fun z hz => ?_)).imp
    (fun h => ⟨_, place_specialization_cast_real h3, fun γ => ?_, fun e => h1 ?_⟩) fun ⟨m, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ => ⟨m, m1, dot_product_singleton_words, fun l hl => ad_cube_apply_eq_ad_apply l ?_⟩
  · obtain ⟨Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := F.split false
    have m := mem_generated_submodule hz
    obtain ⟨γ, -, rfl⟩ := hz
    simp only [conjugate_sub_one_identity, real_cast_term_sum, cast_complex_matrix_sub] at m ⊢
    have := determinant_product_equations_of_fintype _ hU s hs _ m
    have e := map_zeta_ratio_inv_action (γ * T * γ⁻¹)
    have e' := integral_matrix_inv_mul (R := ℝ) (ρ false (γ * T * γ⁻¹))
    rw [domain_scale_eq_ad_sub, ← matrix_bracket_eq_commutator]
    change is_term_add (_ : upper_half_plane_relation g ℝ) ∈ real_span_of_lattice Λ at this
    convert this using 2
    unfold period_relation_action at e
    generalize integral_matrix_over_ring ℝ (ρ false (γ * T * γ⁻¹))⁻¹ = b at *
    generalize integral_matrix_over_ring ℝ (ρ false (γ * T * γ⁻¹)) = a at *
    linear_combination (norm := noncomm_ring) a * Z * e' - e * a
  · refine (matrix_submodule_bound_combined 𝔥 _ N v hn hp).2.2.2.1 _ (sub_eq_zero.2 (h _ (hU γ _ ?_)))
    change is_term_add (_ : upper_half_plane_relation g ℝ) ∈ real_span_of_lattice Λ
    rw [← real_cast_term_sum]; exact mem_generated_submodule mem_indicator_witnesses
  · have a3 := ((l1 g).1 _ hn.1).2.2.1
    have k := place_specialization_cast_real h3
    have h2' := congrArg (Int.castRingHom ℝ).mapMatrix h2
    rw [map_mul, map_zero] at h2'
    have h0 : ((ρ false T).1 - 1).map (Int.cast : ℤ → ℝ) = 0 := by
      change Matrix.map _ (Int.cast : ℤ → ℝ) * Matrix.map _ (Int.cast : ℤ → ℝ) = 0 at h2'
      generalize ((ρ false T).1 - 1).map (Int.cast : ℤ → ℝ) = x at *
      by_contra h0
      have := trace_transpose_mul_pos_1 a3 PosDef.one (y := xᵀ) (by rwa [Ne, transpose_eq_zero])
      have z : xᵀ * finite_type_of_open_fiber_point (s false) * xᵀᵀ * 1 = 0 := by
        unfold PlaceSpecialization at k
        rw [transpose_transpose, finite_type_of_open_fiber_point]
        linear_combination (norm := noncomm_ring) J (Fin g) ℝ * e * x + J (Fin g) ℝ * complex_of_rooted_direction_system (s false) * h2'
          - k * complex_of_rooted_direction_system (s false) * x
      rw [z] at this; simp at this
    refine Subtype.ext (sub_eq_zero.1 ?_)
    ext i j
    exact Int.cast_eq_zero.1 (congrFun (congrFun h0 i) j)
  · rintro _ ⟨γ, -, rfl⟩
    simpa only [conjugate_sub_one_identity] using hl γ
theorem valuation_filtration_coordinate_criterion : coefficientNorm_1 → polynomial_family_property_1 → germ_derivation_real_span_condition → finite_variable_elimination_condition → commutation_or_bounded_common_multiple → lattice_span_invariance_condition → polynomial_normalization_condition := fun l1 _ frobenius_semilinear_generation matrix_submodule_bound_combined cg trace_mul_nilpotent_eq_zero g R₀ hR hg₀ => by
  obtain ⟨c, b₁, rr⟩ := semilinear_orbit_estimate frobenius_semilinear_generation cg g R₀ hR hg₀
  obtain ⟨_, -, matrix_submodule_bound_combined⟩ := matrix_submodule_bound_combined g
  refine ⟨c, b₁, fun G _ ρ 𝒯 A B b 𝔥 N v F gen hB sh hb s hs hn hp hN ne => ?_⟩
  have st := conjugate_mem_matrix_span (ρ := ρ) gen
  have exists_subst_hom_preserving_constant : Stab (DomainScaleBound (complex_of_rooted_direction_system b) (complex_of_rooted_direction_system b)) (integral_transformation_set ρ A) := map_span_mem_of_generators _ _ (matrix_submodule_induction
    (by rw [solution_span_one, domain_scale_eq_ad_sub, mul_one, one_mul, sub_self]; exact zero_mem _)
    fun j a y hy ih => ((trace_mul_nilpotent_eq_zero g).2 G ρ 𝒯 F).2 false j _ (st j) _ hb y hy ih a)
  have is_semisimple_ad_of_commuting : Stab (DomainScaleBound (complex_of_rooted_direction_system (s false)) (complex_of_rooted_direction_system (s false))) (integral_transformation_set ρ A) := fun y hy => by
    have := add_mem (F.key false false _ (st false) s hs _ hb y hy) (exists_subst_hom_preserving_constant y hy)
    rwa [domain_scale_sub_add, LinearMap.sub_apply, sub_add_cancel] at this
  have s1 : HomogeneousMonomialCircuit (MonoidHom.fst (GermExpressionBound g) (GermExpressionBound g)) (exists_field_endomorphism_of_stable_prime ρ A) B := by
    rintro _ ⟨j, a, ha, rfl⟩; simpa only [MonoidHom.coe_fst] using sh j a ha
  have s2 : HomogeneousMonomialCircuit (MonoidHom.snd (GermExpressionBound g) (GermExpressionBound g)) (exists_field_endomorphism_of_stable_prime ρ A) B := by
    rintro _ ⟨j, a, ha, rfl⟩; simpa only [MonoidHom.coe_snd] using sh false a ha
  refine (rr _ _ _ _ 1 B 𝔥 _ N v hB (normalized_inverse_mono bounded_one (by linarith)) s1 s2 hn hp hN is_semisimple_ad_of_commuting).imp
    (fun h => ⟨complex_of_rooted_direction_system (s true) - complex_of_rooted_direction_system (s false), place_specialization_sub ((l1 g).1 _ (F.mem s hs _)).2.1 ((l1 g).1 _ hn.1).2.1,
      fun γ => ?_, fun e => ne (period_eq_of_valuation_comparison l1 (F.mem s hs _) hn.1 ?_)⟩)
    fun ⟨m, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ => ⟨m, m1, dot_product_singleton_words, fun l v' hl => ad_cube_apply_eq_ad_apply l (commutator_is_relative_derivation_1 hl)⟩
  · refine (matrix_submodule_bound_combined 𝔥 _ N v hn hp).2.2.2.1 _ (sub_eq_zero.2 (h _ ?_))
    rw [period_action_eq_conjugation]
    refine lattice_span_mul_mem (st false γ) _ ?_
    have := F.key false true _ (st true) s hs _ hb _ (mem_generated_submodule mem_indicator_witnesses)
    rwa [solution_span_one, domain_scale_eq_ad_sub, mul_one, one_mul, ← term_map_sub, sub_sub_sub_cancel_right] at this
  · linear_combination (norm := noncomm_ring) e
end SiegelGeometry.weighted_degree_sequence_condition.G
end

section
namespace SiegelGeometry.weighted_degree_sequence_condition.G
open Matrix Complex Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility exists_integral_lift_of_integer RelatedMatrixImages)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem arithmetic_polynomial_of_submodule_condition (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (exi_119 : period_coordinate_list) (exists_affine_fourth_power_repr : exponential_coordinate_list) (polynomial_continuity_2 : polynomial_continuity_condition_17) (lie_normalizer_reduction_1 : lie_normalizer_reduction_2) (polynomial_matrix_data_5 : small_range_lie_subspace_laws) (lie_compatible_arithmetic_action : continuous_polynomial_condition_36) (eval_eq_zero_of_mapped_theta_vanishing : lie_subalgebra_polynomial_bound) :
    arithmetic_polynomial_condition_13 := fun g R₀ hR hg₀ => by
  obtain ⟨c, b₁, eval_eq_zero_of_mapped_theta_vanishing⟩ := eval_eq_zero_of_mapped_theta_vanishing g R₀ hR hg₀
  refine ⟨c, PolynomialMatrix_4.up b₁, fun G _ ρ 𝒯 𝔥 h_arg_9587 N F s hs τ hτ ha ⟨x, x1, deformed_anticommutator, cubic_parameter_bound⟩ ha' hd hn => ?_⟩
  obtain ⟨𝔫, mem, exists_spanning_field_generators⟩ := exists_quartic_duplication_matrix l1 exists_square_decomposition_of_quartic exi_119 exists_affine_fourth_power_repr lie_compatible_arithmetic_action F 𝔥.normalizer hs (derivation_residue_set_mono_1 𝔥.le_normalizer ha.1.2.2)
  obtain ⟨𝔨, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ := (lie_normalizer_reduction_1 g 𝔫 _).1 (exists_spanning_field_generators s hs)
  have pf := ((lie_normalizer_reduction_1 g 𝔨 _).2 mul_106).2.1
  have blo_104 := ((l1 g).1 _ hn.1).1
  have ana_103 : ∀ Y, Y ∈ dist_le_of_approximates_linear (s false) ↔ complex_of_rooted_direction_system (s false) * Y + Y * complex_of_rooted_direction_system (s false) = 0 := fun Y => Iff.rfl
  have m1 : 𝔨 ≤ subobject_of_weighted_submodule (s false) := mul_106.2 _ fun Y ⟨mixed_anticommutator_eq_scaled_delta, y2⟩ => by
    have h_le_4472 := ((mem Y).1 (derivation_residue_set_mono_1 shifted_commutator_sandwich_eq_zero mixed_anticommutator_eq_scaled_delta)).2 1
    rw [map_one, one_action_apply_2] at h_le_4472
    have distinguished_value_2 := bracket_span_le (((exists_affine_fourth_power_repr g).2.2.1 𝔥 Y).1 h_le_4472) _ ha.1.2.2
    have h_loc_9460 := bracket_span_le (x := complex_of_rooted_direction_system (s false)) (U := derivation_residue_set (subobject_of_weighted_submodule (s false))) (fun A hA => by
      have := bracket_span_le (x := toR A) (U := derivation_residue_set (subobject_of_weighted_submodule (s false))) (fun B hB => by
        have := to_real_mem_lie (ha.2 A hA B hB)
        rwa [to_real_sub, to_real_mul, to_real_mul] at this) _ ha.1.2.2
      simpa only [neg_sub] using neg_mem this) _ distinguished_value_2
    have h_loc_14151 := (ana_103 Y).1 y2
    refine ((derivation_residue_set (subobject_of_weighted_submodule (s false))).smul_mem_iff (show ((4 : ℕ) : ℝ) ≠ 0 by norm_num)).1 ?_
    rw [Nat.cast_smul_eq_nsmul]
    convert h_loc_9460 using 1
    linear_combination (norm := noncomm_ring) blo_104 * Y + 3 * Y * blo_104 - 2 * h_loc_14151 * complex_of_rooted_direction_system (s false)
  obtain ⟨-, -, d1, d2, -⟩ := (polynomial_matrix_data_5 g _).2.1 h_arg_9587 ha'.1
  have dot_product_singleton_words : 𝔨 ≤ h_arg_9587 := m1.trans (((exists_affine_fourth_power_repr g).2.2.2.2 _ hn.1).2 _ ((d2 _).1 ((d1 _).2 hn)).2.2)
  have ad_cube_apply_eq_ad_apply : subobject_of_weighted_submodule (τ false) ≤ 𝔫.normalizer :=
    ((exists_affine_fourth_power_repr g).2.2.2.2 _ ha'.1.1).2 _ (((exists_affine_fourth_power_repr g).2.2.1 𝔫 _).2 (exists_spanning_field_generators τ hτ).2.2)
  obtain ⟨N', n1, power_growth_estimate_of_le_pow⟩ := eval_eq_zero_of_mapped_theta_vanishing h_arg_9587 𝔨 _ N hn mul_106.1 dot_product_singleton_words (fun y hy => (LieSubalgebra.mem_normalizer_iff _ _).2
    (exists_section_derivative_matrix pf (fun a h => scaled_product_le_scaled_sq (exists_section_derivative_matrix pf (fun a h => ad_cube_apply_eq_ad_apply (ha'.2 y hy a (dot_product_singleton_words h))) shifted_commutator_sandwich_eq_zero a h)) le_rfl)) pf hd
  refine ⟨𝔨, N', fun h0 => cubic_parameter_bound ?_, mul_106, m1, power_growth_estimate_of_le_pow, by exact_mod_cast n1⟩
  have := (((polynomial_continuity_2 g 𝔫 _ (exists_spanning_field_generators s hs)).2.2.2.1 𝔨 mul_106.1).1.1 ad_mul_vec_eq_inclusion_mul_ad_mul_projection.symm.subset)
    ⟨bracket_span_le (exists_spanning_field_generators s hs).2.2 x ((mem x).2 ⟨x1, deformed_anticommutator⟩), (ana_103 _).2 (by linear_combination (norm := noncomm_ring) blo_104 * x - x * blo_104)⟩
  have z := linear_map_mem_of_real_span (𝔩 := 𝔨) LinearMap.id ⊥ (fun A hA => by
    rw [h0, LieSubalgebra.mem_bot] at hA
    rw [hA, Submodule.mem_bot]; ext; simp [toR]) _ this
  exact (sub_eq_zero.1 z).symm
end SiegelGeometry.weighted_degree_sequence_condition.G
end
