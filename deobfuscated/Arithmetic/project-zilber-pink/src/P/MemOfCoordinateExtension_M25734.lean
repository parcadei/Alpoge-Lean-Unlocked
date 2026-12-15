import P.ExistsFiniteFiberOffExceptionalSet_M64687
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.G
open Matrix Complex SiegelGeometry Filter Topology
open SiegelGeometry.holds_for_admissible_forms (integral_matrix_over_ring period_relation_action)
open SiegelGeometry.weighted_degree_sequence_condition (has_normalized_inverse_data Isr_100 Inv_100 germ_derivation_polynomial is_term_add etale_solution_span_pow real_span_of_lattice DomainScaleBound conjugate_germ_representation aeval_preserves_congruence IsFractionFieldImage GeneratedSublattice)
open SiegelGeometry.weighted_degree_sequence_condition.G hiding bounded_doubled_coordinates exists_quartic_duplication_matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {G : ℕ}
theorem den_mul_matrix_eq_one (A : upper_half_plane_relation G ℚ) : ∃ (d : ℚ) (B : upper_half_plane_relation G ℤ), d ≠ 0 ∧ exists_derivation_over_algebraic_extension B = d • A := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun p : power_series_order_ideal G × power_series_order_ideal G => A p.1 p.2
  choose z hz using hb
  refine ⟨(b : ℤ), of fun i j => z (i, j), Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero b), ?_⟩
  ext i j
  simpa [exists_derivation_over_algebraic_extension] using hz (i, j)
theorem trace_integral_lift (A : upper_half_plane_relation G ℤ) : (exists_derivation_over_algebraic_extension A).trace = (A.trace : ℤ) := by simp [exists_derivation_over_algebraic_extension, trace]
theorem matrix_extension_sub (A B : upper_half_plane_relation G ℤ) : exists_derivation_over_algebraic_extension (A - B) = exists_derivation_over_algebraic_extension A - exists_derivation_over_algebraic_extension B := by ext; simp [exists_derivation_over_algebraic_extension]
theorem exists_period_approximation (exi_119 : period_coordinate_list) {𝔥 h_arg_9587 : Lie G} {z : HomogeneousDerivationPolynomial G ℤ} {A : upper_half_plane_relation G ℚ} (hA : A ∈ 𝔥)
    (h : cont_diff_at_complex_linear_apply (z.map (Int.cast : ℤ → ℚ)) A ∉ h_arg_9587) : ∃ φ : HomogeneousDerivationPolynomial G ℤ →+ ℤ, φ z ≠ 0 ∧ ∀ (L : ℕ) y,
      (∀ A, exists_derivation_over_algebraic_extension A ∈ 𝔥 → ∃ B, exists_derivation_over_algebraic_extension B ∈ h_arg_9587 ∧ congruent_at_prime L (cont_diff_at_complex_linear_apply y A) B) → (L : ℤ) ∣ φ y := by
  obtain ⟨T, hT⟩ := ((exi_119 G).1 h_arg_9587.toSubmodule).2
  have h' := _root_.mt (hT _).2 h
  push Not at h'
  obtain ⟨C, c1, c2⟩ := h'
  obtain ⟨d, A', d0, e⟩ := den_mul_matrix_eq_one A
  obtain ⟨d', C', d1, e'⟩ := den_mul_matrix_eq_one C
  refine ⟨AddMonoidHom.mk' (fun y => (C' * cont_diff_at_complex_linear_apply y A').trace) fun _ _ => by rw [iterated_transform_add, mul_add, trace_add],
    fun k => c2 ?_, fun L y k => ?_⟩
  · have mul_106 : cont_diff_at_complex_linear_apply (z.map (Int.cast : ℤ → ℚ)) (d • A) = d • cont_diff_at_complex_linear_apply (z.map (Int.cast : ℤ → ℚ)) A :=
      congrArg weighted_degree_sequence_condition.G.bounded_doubled_coordinates (Matrix.mulVec_smul _ d (valuation_nat_eq_one_of_comap_eq A))
    have := trace_integral_lift (C' * cont_diff_at_complex_linear_apply z A')
    rw [show (C' * cont_diff_at_complex_linear_apply z A').trace = 0 from k, weighted_degree_sequence_condition.G.germ_value_mul, e',
      show exists_derivation_over_algebraic_extension (cont_diff_at_complex_linear_apply z A') = cont_diff_at_complex_linear_apply (z.map (Int.cast : ℤ → ℚ)) (exists_derivation_over_algebraic_extension A') from map_polynomial_action (Int.castRingHom ℚ) z A', e, mul_106] at this
    simpa [d0, d1] using this
  · obtain ⟨B, evr_100, blm_100⟩ := k A' (e ▸ 𝔥.smul_mem d hA)
    have := trace_integral_lift (C' * B)
    rw [weighted_degree_sequence_condition.G.germ_value_mul, e', smul_mul_assoc, trace_smul, (hT _).1 evr_100 C c1, smul_zero] at this
    have z0 : (C' * B).trace = 0 := by exact_mod_cast this.symm
    change _ ∣ (C' * cont_diff_at_complex_linear_apply y A').trace
    rw [← sub_zero (trace _), ← z0, ← trace_sub, ← mul_sub]
    exact Finset.dvd_sum fun i _ => relative_derivation_mul_left C' blm_100 i i
theorem rational_local_data_of_transport {u : GermExpressionBound G} {𝔥 h_arg_9587 : Lie G} (h : ∀ A ∈ 𝔥, period_relation_action ℚ u A ∈ h_arg_9587) (e : Module.finrank ℚ 𝔥 = Module.finrank ℚ h_arg_9587) :
    SiegelGeometry.RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension u.1) 𝔥 h_arg_9587 := by
  let f : upper_half_plane_relation G ℚ →ₗ[ℚ] upper_half_plane_relation G ℚ := ⟨⟨period_relation_action ℚ u, period_relation_action_add_1 u⟩, period_action_smul u⟩
  have hf : Function.Injective f := Function.LeftInverse.injective (period_action_inv u)
  have : 𝔥.toSubmodule.map f = h_arg_9587.toSubmodule := Submodule.eq_of_le_of_finrank_eq
    (by rintro _ ⟨A, hA, rfl⟩; exact h A hA) ((Submodule.equivMapOfInjective f hf _).finrank_eq.symm.trans e)
  refine level_monodromy_comparison fun A => ⟨h A, fun k => ?_⟩
  obtain ⟨B, hB, k⟩ : f A ∈ 𝔥.toSubmodule.map f := this ▸ k
  exact hf k ▸ hB
theorem relative_derivation_transform {l : ℕ} {x : upper_half_plane_relation G ℤ} (h : Isr_100 l x) : Isr_100 l (is_term_add x) := fun p q =>
  ((h p.1 q.1).mul_right _).sub ((h q.2 p.2).mul_left _)
theorem relative_derivation_sub_of_congr {l : ℕ} {γ δ : GermExpressionBound G} (h : congruent_at_prime l γ.1 δ.1) : Isr_100 l (germ_derivation_polynomial γ - germ_derivation_polynomial δ) := fun p q => by
  have k : Isr_100 l ((γ⁻¹).1 - (δ⁻¹).1) := by
    convert relative_derivation_neg (relative_derivation_mul_right (relative_derivation_mul_left (γ⁻¹).1 h) (δ⁻¹).1) using 1
    linear_combination (norm := noncomm_ring) inv_val_mul_val_1 γ * (δ⁻¹).1 - (γ⁻¹).1 * coe_mul_inv δ
  convert ((h p.1 q.1).mul_right ((γ⁻¹).1 q.2 p.2)).add ((k q.2 p.2).mul_left (δ.1 p.1 q.1)) using 1
  simp only [germ_derivation_polynomial, Matrix.sub_apply, kroneckerMap_apply, transpose_apply]
  ring
theorem arithmetic_action_invariant {B : ℝ} {γ : GermExpressionBound G} (h : has_normalized_inverse_data B γ.1) : has_normalized_inverse_data B (γ⁻¹).1 := by
  have : integral_matrix_over_ring ℝ γ⁻¹ = -(J (Fin G) ℝ * (integral_matrix_over_ring ℝ γ)ᵀ * J (Fin G) ℝ) := by
    linear_combination (norm := noncomm_ring) J_squared (Fin G) ℝ * integral_matrix_over_ring ℝ γ⁻¹ + J (Fin G) ℝ * integral_matrix_preserves_symplectic_form_1 (R := ℝ) γ * integral_matrix_over_ring ℝ γ⁻¹
      - J (Fin G) ℝ * (integral_matrix_over_ring ℝ γ)ᵀ * J (Fin G) ℝ * integral_matrix_mul_inv (R := ℝ) γ
  exact normalized_inverse_cast_iff.1 (show has_normalized_inverse_data B (integral_matrix_over_ring ℝ γ⁻¹) from this ▸ normalized_inverse_neg (normalized_inverse_mul_symplectic_1 (normalized_inverse_symplectic (normalized_inverse_transpose (normalized_inverse_cast_iff.2 h)))))
theorem congruent_one_conjugate {γ : GermExpressionBound G} (α : GermExpressionBound G) (h : congruent_at_prime 4 γ.1 1) : congruent_at_prime 4 (α * γ * α⁻¹).1 1 := by
  have := relative_derivation_mul_right (relative_derivation_mul_left α.1 h) (α⁻¹).1
  rwa [mul_sub, sub_mul, mul_one, coe_mul_inv] at this
def subgroup_growth_condition {Γ : Type} [Group Γ] (K c ScaleDominates : ℕ) (y : Γ → HomogeneousDerivationPolynomial G ℤ) : Prop := ∀ l : ℕ, l.Prime → ¬ l ∣ ScaleDominates →
  ∀ φ : HomogeneousDerivationPolynomial G ℤ →+ ℤ, (∃ γ, φ (y γ) ≠ 0) → ∃ j : ℕ, IsFractionFieldImage K c fun γ => ∃ γ', ∃ s : ℤ, Isr_100 l (y γ - s • y γ') ∧
    (l : ℤ) ^ (j + 1) ∣ φ (y γ')
theorem integral_coordinate_specialization (frobenius_semilinear_generation : weighted_degree_sequence_condition.polynomial_relation_condition_16) (gp : integer_family_congruence_alternative) (G : ℕ) : ∃ c : ℕ, ∀ (Γ : Type) [Group Γ] (σ σ' : Γ →* GermExpressionBound G) (α α' : GermExpressionBound G) (A : Set Γ)
    (y : HomogeneousDerivationPolynomial G ℤ) (K : ℕ) (B : ℝ), Submonoid.closure A = ⊤ → (∀ γ, congruent_at_prime 4 (σ γ).1 1) → (∀ γ, congruent_at_prime 4 (σ' γ).1 1) → 2 ≤ B →
    has_normalized_inverse_data B (germ_derivation_polynomial α * y * germ_derivation_polynomial α'⁻¹) → weighted_degree_sequence_condition.HomogeneousMonomialCircuit (conjugate_germ_representation α σ) A B → weighted_degree_sequence_condition.HomogeneousMonomialCircuit (conjugate_germ_representation α' σ') A B → ∃ ScaleDominates : ℕ, 0 < ScaleDominates ∧
      (ScaleDominates : ℝ) ≤ B ^ (K + 2) ^ c ∧ subgroup_growth_condition K c ScaleDominates fun γ => germ_derivation_polynomial (σ γ) * y * germ_derivation_polynomial (σ' γ)⁻¹ := by
  obtain ⟨c₃, frobenius_semilinear_generation⟩ := frobenius_semilinear_generation G
  obtain ⟨c₄, gp⟩ := gp ((power_series_order_ideal G × power_series_order_ideal G) × (power_series_order_ideal G × power_series_order_ideal G))
  refine ⟨c₃ + 1 + c₄, fun Γ _ σ σ' α α' A y K B gen f f' hB hy s s' => ?_⟩
  obtain ⟨b, -⟩ := frobenius_semilinear_generation Γ _ _ A _ _ hB hy fun a ha => ⟨(s a ha).1, (s a ha).2, s' a ha⟩
  let e : HomogeneousDerivationPolynomial G ℤ →+ ((power_series_order_ideal G × power_series_order_ideal G) × (power_series_order_ideal G × power_series_order_ideal G) → ℤ) := AddMonoidHom.mk' (fun y q => y q.1 q.2) fun _ _ => rfl
  let e' : ((power_series_order_ideal G × power_series_order_ideal G) × (power_series_order_ideal G × power_series_order_ideal G) → ℤ) →+ HomogeneousDerivationPolynomial G ℤ :=
    AddMonoidHom.mk' (fun y => of fun a b => y (a, b)) fun _ _ => rfl
  have z : ∀ γ, germ_derivation_polynomial (conjugate_germ_representation α σ γ) * (germ_derivation_polynomial α * y * germ_derivation_polynomial α'⁻¹) * germ_derivation_polynomial (conjugate_germ_representation α' σ' γ)⁻¹ =
      germ_derivation_polynomial α * (germ_derivation_polynomial (σ γ) * y * germ_derivation_polynomial (σ' γ)⁻¹) * germ_derivation_polynomial α'⁻¹ := fun γ => by
    rw [conjugate_representation_apply, conjugate_representation_apply, _root_.conj_inv, germ_map_mul, germ_map_mul, germ_map_mul, germ_map_mul]
    linear_combination (norm := noncomm_ring) germ_derivation_polynomial α * germ_derivation_polynomial (σ γ) * germ_polynomial_inv_mul α * y * germ_derivation_polynomial α'⁻¹ * germ_derivation_polynomial α' * germ_derivation_polynomial (σ' γ)⁻¹ * germ_derivation_polynomial α'⁻¹
      + germ_derivation_polynomial α * germ_derivation_polynomial (σ γ) * y * germ_polynomial_inv_mul α' * germ_derivation_polynomial (σ' γ)⁻¹ * germ_derivation_polynomial α'⁻¹
  obtain ⟨ScaleDominates, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := gp Γ (fun γ => e (germ_derivation_polynomial (conjugate_germ_representation α σ γ) * (germ_derivation_polynomial α * y * germ_derivation_polynomial α'⁻¹) * germ_derivation_polynomial (conjugate_germ_representation α' σ' γ)⁻¹)) A K
    (B ^ (c₃ + 1)) gen (fun γ => by
      obtain ⟨M, h⟩ := congruent_twisted_action_condition (conjugate_germ_representation α σ) (conjugate_germ_representation α' σ') (fun γ => congruent_one_conjugate α (f γ)) (fun γ => congruent_one_conjugate α' (f' γ))
        (germ_derivation_polynomial α * y * germ_derivation_polynomial α'⁻¹) γ
      exact ⟨e.comp (M.comp e'), fun δ => congrArg e (h δ)⟩) (hB.trans (translated_subobject_le hB _)) fun k γ hw i =>
      ((b k γ hw).1 i.1 i.2).trans (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega)) _)
  have ite_101 : ∀ x, germ_derivation_polynomial α⁻¹ * (germ_derivation_polynomial α * x * germ_derivation_polynomial α'⁻¹) * germ_derivation_polynomial α' = x := fun x => by
    linear_combination (norm := noncomm_ring) germ_polynomial_inv_mul α * x * germ_derivation_polynomial α'⁻¹ * germ_derivation_polynomial α' + x * germ_polynomial_inv_mul α'
  refine ⟨ScaleDominates, n1, power_growth_estimate_of_le_pow.trans ?_, fun l hl hd φ ⟨γ, h⟩ => ?_⟩
  · rw [← pow_mul, pow_add (K + 2)]
    exact pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le)
  · simp only [z] at polynomial_bound_by_sixth_power
    have := polynomial_bound_by_sixth_power l hl hd (φ.comp (((AddMonoidHom.mulRight (germ_derivation_polynomial α')).comp (AddMonoidHom.mulLeft (germ_derivation_polynomial α⁻¹))).comp e'))
    obtain ⟨j, k⟩ := this.resolve_left fun k => h ((congrArg φ (ite_101 _)).symm.trans (k γ))
    refine ⟨j, fraction_field_image_mono_2 (fun γ ⟨γ', s, shifted_commutator_sandwich_eq_zero, mul_106⟩ => ⟨γ', s, fun i => ?_, mul_106.trans (congrArg φ (ite_101 _)).symm.dvd⟩) (by omega) k⟩
    have := relative_derivation_mul_right (relative_derivation_mul_left (germ_derivation_polynomial α) shifted_commutator_sandwich_eq_zero) (germ_derivation_polynomial α'⁻¹) i.1 i.2
    rwa [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc] at this
theorem exists_common_scale {Γ : Type} [Group Γ] {n K c : ℕ} {W : ℝ} (hW : 1 ≤ W) (P : Fin n → Prop) (y : Fin n → Γ → HomogeneousDerivationPolynomial G ℤ)
    (h : ∀ i, P i → ∃ ScaleDominates : ℕ, 0 < ScaleDominates ∧ (ScaleDominates : ℝ) ≤ W ∧ subgroup_growth_condition K c ScaleDominates (y i)) : ∃ ScaleDominates : ℕ, 0 < ScaleDominates ∧ (ScaleDominates : ℝ) ≤ W ^ n ∧
      ∀ (H : ℕ → HomogeneousDerivationPolynomial G ℤ → Prop), (∀ i, P i → ∃ φ : HomogeneousDerivationPolynomial G ℤ →+ ℤ, (∃ γ, φ (y i γ) ≠ 0) ∧ ∀ L z, H L z → (L : ℤ) ∣ φ z) →
        ∀ l : ℕ, l.Prime → ¬ l ∣ ScaleDominates → ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ i, P i →
          IsFractionFieldImage K c fun γ => ∃ γ', ∃ s : ℤ, Isr_100 l (y i γ - s • y i γ') ∧ H (l ^ n₀) (y i γ') := by
  have h' : ∀ i, ∃ ScaleDominates : ℕ, 0 < ScaleDominates ∧ (ScaleDominates : ℝ) ≤ W ∧ (P i → subgroup_growth_condition K c ScaleDominates (y i)) := fun i => by
    by_cases k : P i
    · exact (h i k).imp fun _ a => ⟨a.1, a.2.1, fun _ => a.2.2⟩
    · exact ⟨1, one_pos, by simpa using hW, fun a => (k a).elim⟩
  choose ScaleDominates a b d using h'
  refine ⟨∏ i, ScaleDominates i, Finset.prod_pos fun i _ => a i, ?_, fun H k l hl hd => ?_⟩
  · rw [Nat.cast_prod]
    calc _ ≤ ∏ _i : Fin n, W := by gcongr with i; exact b i
      _ = _ := by simp
  · choose! φ shifted_commutator_sandwich_eq_zero mul_106 using k
    choose! j hj using fun i p => d i p l hl (fun x => hd (x.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))) _ (shifted_commutator_sandwich_eq_zero i p)
    refine ⟨Finset.univ.sup j + 1, by omega, fun i p => fraction_field_image_mono_2 (fun γ ⟨γ', s, x, z⟩ => ⟨γ', s, x, ?_⟩) le_rfl (hj i p)⟩
    have := mul_106 i p _ _ z
    rw [Nat.cast_pow] at this
    exact (pow_dvd_pow _ (Nat.succ_le_succ (Finset.le_sup (Finset.mem_univ i)))).trans this
end
theorem mem_of_coordinate_extension {E : ℝ} (h : 2 ≤ E) : E * E ≤ E ^ 3 ∧ 2 * (E + 1) ≤ E ^ 3 := by
  have h1 : 2 * E ≤ E * E := by nlinarith
  have h2 : 2 * (E * E) ≤ E ^ 3 := by nlinarith
  exact ⟨by linarith, by linarith⟩
theorem laurent_compatible_of_mem {M : ℕ} {γ : GermExpressionBound (g + r)} (h : γ ∈ iterated_ratio_analytic_criterion g r M) : laurent_series_compatible γ := by
  induction h using Subgroup.closure_induction with
  | mem x hx => exact hx.1
  | one => exact laurent_series_compatible_one
  | mul x y _ _ a b => exact germ_condition_mul a b
  | inv x _ a => exact admissible_inv a

theorem valuation_bound_of_period_coordinates (F : DifferentialGeneratingSystem) (exi_119 : period_coordinate_list) : local_valuation_bound_of_extension_and_growth := fun _ frobenius_semilinear_generation _ _ gp e1 e2 sum_vanishes_iff_on_uniqueness_sets g r M c₀ d _ => by
  obtain ⟨c₁, sum_vanishes_iff_on_uniqueness_sets⟩ := sum_vanishes_iff_on_uniqueness_sets g r c₀ d
  obtain ⟨c₂, integral_coordinate_specialization⟩ := integral_coordinate_specialization frobenius_semilinear_generation gp (g + r)
  obtain ⟨c₃, e2⟩ := e2 g r
  obtain ⟨c₄, pb⟩ := exists_pow_bound 3 (c₁ + c₂ + 1)
  refine ⟨c₁ + c₂ + (c₁ + 2) * c₃ + c₄, fun X hX => ?_⟩
  obtain ⟨B, e1⟩ := e1 g r M (2 ^ X ^ c₁)
  refine ⟨B, fun e _ h S Γ ρ hd commuting_span_involution_bound => ?_⟩
  obtain ⟨s, y, n, β, eve_101, T, π, A, α, exists_factorial_unit_bound, D, gen, evr_100, blm_100, a, ha, s1, s2, ad⟩ := sum_vanishes_iff_on_uniqueness_sets X e h S Γ ρ hX hd commuting_span_involution_bound
  refine ⟨s, y, n, β, eve_101, T, exists_factorial_unit_bound, fun K κ t => ?_⟩
  have hX' : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hE : (2 : ℝ) ≤ 2 ^ X ^ c₁ := le_self_pow₀ (by norm_num) (by positivity)
  have specialize_rename_eq_aeval : (2 : ℝ) ^ X ^ c₁ ≤ (2 ^ X ^ c₁) ^ 3 := translated_subobject_le hE 2
  have lie_bracket_matrix_intertwine : ∀ j γ, congruent_at_prime 4 (ρ j γ).1 1 := fun j γ p q => by
    have := (commuting_span_involution_bound.grp γ).2.1 (embed_doubled_index j p) (embed_doubled_index j q)
    rw [(commuting_span_involution_bound.grp γ).1, ← block_comparison_one] at this
    change _ ∣ (exists_subst_hom_preserving_constant j j (lie_comparison_of_root_relations fun j => (ρ j γ).1) - exists_subst_hom_preserving_constant j j (lie_comparison_of_root_relations fun _ => 1) : upper_half_plane_relation (g + r) ℤ) p q at this
    rwa [block_diagonal_entry, block_diagonal_entry, if_pos rfl, if_pos rfl] at this
  have sh : ∀ j, weighted_degree_sequence_condition.HomogeneousMonomialCircuit (conjugate_germ_representation (α j) (ρ j)) A ((2 ^ X ^ c₁) ^ 3) := fun j γ k =>
    ⟨normalized_inverse_mono ((evr_100 j).2 γ (.inl k)).1 specialize_rename_eq_aeval, normalized_inverse_mono (arithmetic_action_invariant ((evr_100 j).2 γ (.inl k)).1) specialize_rename_eq_aeval⟩
  have hW : (1 : ℝ) ≤ ((2 ^ X ^ c₁) ^ 3) ^ (K + 2) ^ c₂ := one_le_pow₀ (by linarith)
  have exists_uniform_lattice_bound_1 : ((((2 : ℝ) ^ X ^ c₁) ^ 3) ^ (K + 2) ^ c₂) ^ n ≤ Real.exp ((X + K) ^ (c₁ + c₂ + (c₁ + 2) * c₃ + c₄)) := by
    have hK : (0 : ℝ) ≤ K := K.cast_nonneg
    have := exists_factorial_unit_bound.card
    simp only [← pow_mul]
    refine (pow_le_pow_left₀ (by norm_num) (show 2 ≤ Real.exp 1 by linarith [Real.add_one_le_exp 1]) _).trans ?_
    rw [← Real.exp_nat_mul, mul_one]
    refine Real.exp_le_exp.2 (le_trans ?_ ((pb _ (by linarith)).trans
      (pow_le_pow_right₀ (by linarith) (Nat.le_add_left c₄ _))))
    push_cast
    calc _ ≤ ((X : ℝ) + K) ^ c₁ * 3 * (X + K) ^ c₂ * (X + K) := by
          have h1 : (X : ℝ) ≤ X + K := by linarith
          have h2 : (K : ℝ) + 2 ≤ X + K := by linarith
          have h3 : (n : ℝ) ≤ X + K := by linarith
          gcongr
      _ = _ := by ring
  have hα := fun j => (evr_100 j).1
  rcases t with t | t
  · obtain ⟨ScaleDominates, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := exists_common_scale hW (fun i => monodromy_comparison_condition ρ (fun u => (β i u).1) (κ i) (T i) (.inl t : coordinate_transform_condition g r M)) _
      fun i ⟨st, b, l1, exists_square_decomposition_of_quartic⟩ => integral_coordinate_specialization Γ (ρ true) (ρ false) (α true) (α false) A (germ_derivation_polynomial (κ i)) K _ gen (lie_bracket_matrix_intertwine _) (lie_bracket_matrix_intertwine _)
        (hE.trans specialize_rename_eq_aeval) (by
          have := blm_100 i _ b (laurent_compatible_of_mem st.1) l1 exists_square_decomposition_of_quartic
          rw [← germ_map_mul, ← germ_map_mul]
          exact normalized_inverse_mono (normalized_inverse_data_kronecker this (normalized_inverse_transpose (arithmetic_action_invariant this))) (mem_of_coordinate_extension hE).1) (sh _) (sh _)
    refine ⟨ScaleDominates, n1, power_growth_estimate_of_le_pow.trans exists_uniform_lattice_bound_1, fun p hp 𝔲 u rk => or_iff_not_imp_left.2 fun no l hl hd => ?_⟩
    refine (polynomial_bound_by_sixth_power (fun L z => ∀ A, exists_derivation_over_algebraic_extension A ∈ arithmetic_lie_lift 𝔲 (affine_row_derivative false p.2.1) → ∃ B, exists_derivation_over_algebraic_extension B ∈ arithmetic_lie_lift 𝔲 (affine_row_derivative true p.2.1) ∧ congruent_at_prime L (cont_diff_at_complex_linear_apply z A) B)
      (fun i ⟨st, b, l1, exists_square_decomposition_of_quartic⟩ => ?_) l hl hd).imp fun n₀ k => ⟨k.1, fun i exists_integral_commutator_expansion => fraction_field_image_mono_2
        (fun γ ⟨γ', ⟨s, _, s1, s2⟩, hh⟩ => ⟨γ', 1, ?_, fun A hA => (hh A hA).imp fun B k => ⟨k.1, ?_⟩⟩) (by omega) (k.2 i exists_integral_commutator_expansion)⟩
    · by_contra ne
      have exists_alg_equiv_of_fixed_values : ∀ γ, SiegelGeometry.RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension (ρ true γ * κ i * (ρ false γ)⁻¹).1) (arithmetic_lie_lift 𝔲 (affine_row_derivative false p.2.1)) (arithmetic_lie_lift 𝔲 (affine_row_derivative true p.2.1)) :=
        fun γ => rational_local_data_of_transport (fun A hA => by_contra fun k => ne ((exists_period_approximation exi_119 hA (by rwa [eval_period_action_polynomial])).imp fun φ k =>
          ⟨⟨γ, by rw [← germ_map_mul, ← germ_map_mul]; exact k.1⟩, k.2⟩)) rk
      obtain ⟨π', D'⟩ := F.exists_congruent_matrix_lift D hα
      obtain ⟨δ, d1, -, -, analytic_complexity_bound⟩ := F.homogeneous_span_bound_of_nullstellensatz hα
      have hκ := laurent_compatible_of_mem st.1
      have m := D.mem _ ⟨p, hp, rfl⟩
      have c := F.arithmetic_lie_lift_equivariant (𝔲 := ⊥) (F.invariant_block_sum (D.mem a ha)).1 d1
      rw [analytic_complexity_bound a (D.mem a ha)] at c
      have cl : (fun j => cond j (arithmeticAction_1 (κ i).1 b) b) ∈ closure (linear_dependence_of_minpoly_degree_bound S) :=
        mem_closure_of_tendsto (f := fun x : ℝ => fun j => affine_row_derivative j (β i (x * I)).1) (b := atTop)
          (tendsto_pi_nhds.2 (by rintro (_ | _); exacts [l1.2, exists_square_decomposition_of_quartic.2]))
          ((eventually_gt_atTop 0).mono fun x hx => ⟨_, (exists_factorial_unit_bound.exists_integral_commutator_expansion i).2 _ (by simpa [holds_for_admissible_forms.matrix_point_compatibility] using hx), rfl⟩)
      have := e1 Γ _ π' _ 𝔲 (arithmeticAction_1 (α false).1 b) (α true * κ i * (α false)⁻¹) (X ^ c₁) t D' u
        (germ_condition_mul (germ_condition_mul (hα _) hκ) (admissible_inv (hα _))) (by exact_mod_cast blm_100 i _ b hκ l1 exists_square_decomposition_of_quartic) (F.arithmetic_action_invariant_transform l1.1 (hα _)).1
        (by
          convert F.action_mem_closure_image hα D.mem (by rintro (_ | _); exacts [l1.1, exists_square_decomposition_of_quartic.1]) cl using 1
          funext j; cases j
          · rfl
          · change arithmeticAction_1 _ (arithmeticAction_1 _ _) = arithmeticAction_1 _ (arithmeticAction_1 _ _)
            rw [← F.arithmetic_action_mul_of_compatible l1.1 (germ_condition_mul (germ_condition_mul (hα _) hκ) (admissible_inv (hα _))) (hα _), inv_mul_cancel_right,
              F.arithmetic_action_mul_of_compatible l1.1 (hα _) hκ]) _ ⟨a, ha, rfl⟩ ((F.trdeg_of_independent_coordinate_polynomials d1 c).1 _ s1) s2
        (by rintro _ ⟨P, hP, rfl⟩; exact (congrArg (is_admissible_matrix.SmallRangeSequence _) (analytic_complexity_bound P (D.mem P hP))).mp (((F.trdeg_of_independent_coordinate_polynomials d1 c).2 _).2 (ad P hP))) _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        (fun γ => by
          refine lie_target_unique (local_matrix_data_mul_1 (local_matrix_data_mul_1 (F.arithmetic_lie_lift_equivariant (m true) (hα true)) (exists_alg_equiv_of_fixed_values γ)) (conjugation_eq_of_commute (F.arithmetic_lie_lift_equivariant (m false) (hα false)))) ?_
          simp only [conjugate_representation_apply]; group) α hα
        (by rw [show (α true)⁻¹ * (α true * κ i * (α false)⁻¹) * α false = κ i by group]; exact st.1)
      simp only [aeval_preserves_congruence, F.inverse_arithmetic_action_apply (m _) (hα _)] at this
      obtain ⟨⟨𝔮, N, bracket_quadratic_form_le, definable_formula_exists_arrays⟩, eva_104⟩ := this
      exact no ⟨⟨𝔮, N, bracket_quadratic_form_le.trans (by rw [Nat.cast_pow]; exact pow_le_pow_right₀ (by linarith) (by omega)), definable_formula_exists_arrays⟩, eva_104⟩
    · rw [s1 rfl, one_smul] at s2
      simp only [one_smul, ← germ_map_mul]
      exact relative_derivation_sub_of_congr s2
    · have := relative_derivation_mul_right k.2 ((ρ true γ' * κ i * (ρ false γ')⁻¹)⁻¹).1
      simp only [measure_estimate_of_continuous_graph] at this
      rw [sub_mul, mul_assoc B, coe_mul_inv, mul_one] at this
      simp only [← germ_map_mul, derivation_action_eq_conjugation]
      exact this
  · obtain ⟨ScaleDominates, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := exists_common_scale hW (fun i => monodromy_comparison_condition ρ (fun u => (β i u).1) (κ i) (T i) (.inr t : coordinate_transform_condition g r M)) _
      fun i _ => integral_coordinate_specialization Γ (ρ true) (ρ true) (α true) (α true) A (is_term_add ((ρ true (T i)).1 - 1)) K _ gen (lie_bracket_matrix_intertwine _) (lie_bracket_matrix_intertwine _)
        (hE.trans specialize_rename_eq_aeval) (by
          rw [conjugate_term, mul_sub, sub_mul, mul_one, coe_mul_inv]
          exact normalized_inverse_mono (normalized_inverse_double (normalized_inverse_sub ((evr_100 true).2 _ (.inr ⟨i, rfl⟩)).1 bounded_one)) (mem_of_coordinate_extension hE).2) (sh _) (sh _)
    refine ⟨ScaleDominates, n1, power_growth_estimate_of_le_pow.trans exists_uniform_lattice_bound_1, fun p hp 𝔲 u rk => or_iff_not_imp_left.2 fun no l hl hd => ?_⟩
    simp only [conjugate_sub_one_identity] at polynomial_bound_by_sixth_power
    refine (polynomial_bound_by_sixth_power (fun L z => ∀ A, exists_derivation_over_algebraic_extension A ∈ arithmetic_lie_lift (valuation_subspace_2 r) (affine_row_derivative true p.2.1) → ∃ B, exists_derivation_over_algebraic_extension B ∈ arithmetic_lie_lift (valuation_subspace_2 r) (affine_row_derivative true p.2.1) ∧
      congruent_at_prime L (cont_diff_at_complex_linear_apply z A) B) (fun i exists_integral_commutator_expansion => ?_) l hl hd).imp fun n₀ k => ⟨k.1, fun i exists_integral_commutator_expansion => fraction_field_image_mono_2
        (fun γ ⟨γ', ⟨s, _, _, s2⟩, hh⟩ => ⟨γ', s, ?_, fun A hA => (hh A hA).imp fun B k => ⟨k.1, ?_⟩⟩) (by omega) (k.2 i exists_integral_commutator_expansion)⟩
    · by_contra ne
      obtain ⟨γ, N, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := e2 Γ ρ π _ (T i) _ D (exists_factorial_unit_bound.exists_universal_support_polynomial i true).1 (exists_factorial_unit_bound.exists_universal_support_polynomial i true).2 exists_integral_commutator_expansion a ha s1 ad _ ⟨p, hp, rfl⟩
        fun γ => mem_normalizer_iff_commutator.2 fun A hA => by_contra fun k => ne ((exists_period_approximation exi_119 (z := is_term_add ((ρ true (γ * T i * γ⁻¹)).1 - 1)) hA (by
          rwa [show Matrix.map _ (Int.cast : ℤ → ℚ) = _ from map_relation_transform (Int.castRingHom ℚ) _, ad_apply_eq_commutator])).imp
            fun φ k => ⟨⟨γ, k.1⟩, k.2⟩)
      refine no ⟨γ, N, bracket_quadratic_form_le, definable_formula_exists_arrays.trans (le_trans ?_ (pow_le_pow_right₀ (by linarith)
        (show (c₁ + 2) * c₃ ≤ _ by omega))), eva_104⟩
      have h5 : (1 : ℝ) ≤ X ^ c₁ := one_le_pow₀ (by linarith)
      have abv_100 : (4 : ℝ) ≤ X ^ 2 := by nlinarith
      rw [pow_mul, pow_add, Nat.cast_pow]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
    · rw [← terminal_map_smul, ← term_map_sub]; exact relative_derivation_transform s2
    · rw [ad_apply_eq_commutator]; exact k.2

end is_admissible_matrix.galois_equivariant_correspondence_growth.G
