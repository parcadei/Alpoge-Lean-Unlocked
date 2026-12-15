import P.FiniteVariableFamily_M33543
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace SiegelGeometry.weighted_degree_sequence_condition
open Matrix Complex Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility exists_integral_lift_of_integer RelatedMatrixImages)
open MvPolynomial (eval)
variable {g : ℕ}

theorem normalized_inverse_data_mul_1 {l m n R : Type} [Fintype m] [NormedRing R] {P Q : ℝ} {A : Matrix l m R} {B : Matrix m n R}
    (hA : has_normalized_inverse_data P A) (hB : has_normalized_inverse_data Q B) : has_normalized_inverse_data (Fintype.card m * (P * Q)) (A * B) := fun i j => by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (P * Q) fun k _ => ?_).trans_eq ?_)
  · exact (norm_mul_le _ _).trans (mul_le_mul (hA i k) (hB k j) (norm_nonneg _) ((norm_nonneg _).trans (hA i k)))
  · rw [nsmul_eq_mul, Finset.card_univ]

theorem finite_index_span_condition_mono {m n R : Type} [Norm R] {P Q : ℝ} {A : Matrix m n R} (hA : has_normalized_inverse_data P A) (h : P ≤ Q) : has_normalized_inverse_data Q A :=
  fun i j => (hA i j).trans h

theorem normalized_inverse_germ {B : ℝ} {γ : GermExpressionBound g} (h : has_normalized_inverse_data B γ.1) (h' : has_normalized_inverse_data B (γ⁻¹).1) : has_normalized_inverse_data (B ^ 2) (germ_derivation_polynomial γ) := fun i j => by
  rw [sq]
  exact (norm_mul_le _ _).trans (mul_le_mul (h _ _) (h' _ _) (norm_nonneg _) ((norm_nonneg _).trans (h i.1 j.1)))

theorem exists_stabilization_le_finrank {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (U : ℕ → Submodule ℝ V)
    (h : ∀ k, U k ≤ U (k + 1)) : ∃ k ≤ Module.finrank ℝ V, U (k + 1) ≤ U k := by
  by_contra hn
  have : ∀ k ≤ Module.finrank ℝ V + 1, k ≤ Module.finrank ℝ (U k) := fun k hk => by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_not_ge (h k) fun h' => hn ⟨k, by omega, h'⟩)))
  have h1 := this _ le_rfl
  have h2 := Submodule.finrank_le (U (Module.finrank ℝ V + 1))
  omega

theorem frobenius_semilinear_generation : polynomial_relation_of_family := by
  intro exists_ring_model_of_product_independence g
  obtain ⟨hmul, bounded_field_representation_one, -⟩ := exists_ring_model_of_product_independence g
  set N := Fintype.card (power_series_order_ideal g × power_series_order_ideal g) with hN
  refine ⟨Module.finrank ℝ (HomogeneousDerivationPolynomial g ℝ) + 2 * (N + 2), fun G _ σ σ' A y B hB hy hA => ⟨?_, ?_⟩⟩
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
