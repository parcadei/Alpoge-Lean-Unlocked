import P.ExistsEquivariantCoordinateAlgebra_M00290
import P.BoundedMatrixComparison_M76950
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.has_bounded_valuation_representation
open Matrix Complex SiegelGeometry Filter Topology
open Real (posLog)
open MvPolynomial (aeval)
open Height
variable {g r M : ℕ}

theorem number_field_image_algebraic {k G : Type} [Field k] [NumberField k] [Field G] (K : Subfield G) (φ : k →+* G) (a : k) :
    IsAlgebraic K (φ a) := by
  haveI : CharZero G := (RingHom.charZero_iff φ.injective).1 inferInstance
  exact ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a).algHom φ.toRatAlgHom).tower_top K

theorem tendsto_normalized_padic_coeff_zero {S : NumberFieldUltrafilterData} {z : arithmetic_compatibility_of_three_comparisons S} :
    prime_weight_term S z ∈ S.o ↔ Tendsto (fun m => @padic_series_coeff _ (S.exists_extension_matrix_data m) (z m) / S.h m) S.𝒰 (𝓝 0) := mem_iff_height_tendsto_zero
theorem prime_weight_mem_polynomial_atlas {S : NumberFieldUltrafilterData} {z : arithmetic_compatibility_of_three_comparisons S} {C : ℝ} (h : ∀ m, @padic_series_coeff _ (S.exists_extension_matrix_data m) (z m) ≤ C * S.h m) : prime_weight_term S z ∈ S.Pol_101 :=
  ⟨z, C, rfl, .of_forall fun m => (div_le_iff₀ (S.pos m)).2 (h m)⟩

theorem dedekind_bound_of_eliminant (good : analytic_number_field_condition_1) (combine_algebra_blocks : admissible_weight) (par : polynomial_identity_condition_1) (exists_bounded_eliminant_of_invariant_family : analytic_specialization_hypothesis) : number_field_valuation_of_dedekind_lifting := by
  classical
  intro h0 sz u1 h_arg_10914 flow exists_glued_residue_data exists_uniform_evaluation_bound tan correspondence_growth pow_dvd_of_mem_sup_span _ g
  refine ThresholdIndexedPath.mono (ThresholdIndexedPath.eve_100 (ThresholdIndexedPath.eve_100 (sz g) (tan g)) (ThresholdIndexedPath.eve_100 (ThresholdIndexedPath.eve_100 (correspondence_growth g) (good g))
    (show ThresholdIndexedPath fun M => 4 ∣ M from ⟨4, by norm_num, fun _ _ h => h⟩))) ?_
  rintro M hM ⟨⟨⟨BoundedProjectionData, sz⟩, tan⟩, ⟨correspondence_growth, c, 𝒯, hg⟩, h4⟩ r 𝔲 D E _ V hV
  suffices H : ∀ θ, ∃ C : ℝ, ∀ p : BoundedMatrixComparison D E V θ, ht p.y ≤ C * (field_height_constant p.k + p.t + Module.finrank ℚ p.k) by
    choose C hC using H
    refine ⟨∑ θ, |C θ|, fun T hT k k₁ _ _ y t a1 a2 a3 le_one_sub_inv_mul ⟨s, c, evr_100, blm_100, def_100⟩ iterate_two_pow_le_ack iterate_ack_le_higher_ack => ?_⟩
    choose c' hc' using ((combine_algebra_blocks g r M _ 𝒯 hg).off T le_one_sub_inv_mul.1).2
    obtain ⟨p1, p2, projection_eq_of_bracket_eq_zero⟩ := height_constant_parameter_rank_nonneg k iterate_ack_le_higher_ack
    refine (hC (s, fun o => if is_admissible_matrix.co M T (o, c o) = 0 then c' o else c o, {j | is_admissible_matrix.co M T j = 0})
      ⟨T, k, k₁, inferInstance, inferInstance, y, t, hT, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack, evr_100, fun o => ?_, fun μ hμ => ?_,
        fun _ => Iff.rfl⟩).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (Finset.single_le_sum (fun θ _ => abs_nonneg (C θ)) (Finset.mem_univ _))) (by positivity))
    · dsimp only
      split_ifs with h
      exacts [hc' o, h]
    · dsimp only
      rw [if_neg blm_100, if_neg ((def_100 μ hμ).trans_ne blm_100), def_100 μ hμ]
  clear hg
  rintro ⟨s, c₀, Z⟩
  by_contra hn
  choose p hp using fun m : ℕ => not_forall.1 (not_exists.1 hn ((m : ℝ) + 1))
  clear hn
  have eva_104 := fun m => height_constant_parameter_rank_nonneg _ (p m).wt
  have q0 : ∀ m, 0 < field_height_constant (p m).k + (p m).t + Module.finrank ℚ (p m).k := fun m => by
    linarith [(eva_104 m).1, (eva_104 m).2.1, (eva_104 m).2.2]
  have total_degree_aeval_le_sq := fun a C a0 ha => tendsto_div_zero_of_mul_lt_denominator (a := a) (C := C) a0 ha q0 fun m => not_le.1 (hp m)
  let S : NumberFieldUltrafilterData := ⟨hyperfilter ℕ, fun m => (p m).k, fun m => (p m).exists_extension_matrix_data, fun m => ht (p m).y,
    fun m => (mul_pos (by positivity) (q0 m)).trans (not_le.1 (hp m)),
    total_degree_aeval_le_sq _ 1 (fun m => add_nonneg (eva_104 m).1 (eva_104 m).2.2.le) fun m => by linarith [(eva_104 m).2.1]⟩
  obtain ⟨k₀, k₁, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4⟩ := u1 S
  obtain ⟨e₁, he₁⟩ := exists_bounded_eliminant_of_invariant_family r 𝔲 s (p 0).bij
  obtain ⟨e₂, 𝒢, he₂, h𝒢⟩ := par g r M 𝔲 D E V c₀ hV
  have pp : ∀ χ, subset_polynomial 𝔲 (Sum.elim e₁ e₂ χ) := Sum.forall.2 ⟨fun μ => (he₁ μ).1, he₂⟩
  have hT : ∀ m, (p m).T ∈ theta_coordinate_value_pow_four_transform g r := fun m => (p m).homogeneous_system_of_integral_extension.1
  have integrable_fderiv_smul := fun m c => weighted_power_field_descent (fun e => (correspondence_growth r 𝔲 D).1 _ (hT m) _ e (p m).ζ (p m).rat) c pp
  have cn := fun m => coeff_none_eq_eval (M := M) (hT m).1
  obtain ⟨z, hz⟩ : ∃ z : is_admissible_complex_matrix g r M ⊕ (InvolutionPreservingRepresentation r ⊕ Fin D.n) → ∀ m, (p m).k,
      ∀ j m, (z j m : ℂ) = adjoin_image_eq_top_of_base_change c₀ (Sum.elim e₁ e₂) (p m).T j := ⟨fun j m => ⟨_, integrable_fderiv_smul m c₀ j⟩, fun _ _ => rfl⟩
  have smul_mixed_monomial_inl : ∀ o c m, (z (.inl (o, c)) m : ℂ) = is_admissible_matrix.co M (p m).T (o, c) / is_admissible_matrix.co M (p m).T (o, c₀ o) := fun o c m => by
    rw [hz, adjoin_image_eq_top_of_base_change, Sum.elim_inl]
  have graded_coordinate_value : ∀ c m, (z (.inl (none, c)) m : ℂ) = tangent_minor_cross_identity M (c₀ none) (local_component_lifting (p m).T) c := fun c m => by
    rw [smul_mixed_monomial_inl, cn, cn, tangent_minor_cross_identity]
  have exists_injective_matrix_extension : ∀ c, prime_weight_term S (z (.inl (none, c))) ∈ k₀ := fun c => by
    refine u1.ge (tendsto_normalized_padic_coeff_zero.2 (total_degree_aeval_le_sq (fun m => padic_series_coeff (z (.inl (none, c)) m)) |BoundedProjectionData| (fun m => padic_series_coeff_nonneg _) fun m => ?_))
    obtain ⟨y, hy⟩ : ∃ y : FiniteRelationWitnesses g M × FiniteRelationWitnesses g M → (p m).k,
        ∀ c, (y c : ℂ) = number_field_evaluation_estimate M (local_component_lifting (p m).T) c.1 / number_field_evaluation_estimate M (local_component_lifting (p m).T) c.2 :=
      ⟨fun c => ⟨number_field_evaluation_estimate M (local_component_lifting (p m).T) c.1 / number_field_evaluation_estimate M (local_component_lifting (p m).T) c.2, by
        have := integrable_fderiv_smul m (fun _ => c.2) (.inl (none, c.1))
        rwa [adjoin_image_eq_top_of_base_change, Sum.elim_inl, cn, cn] at this⟩, fun _ => rfl⟩
    rw [show z (.inl (none, c)) m = y (c, c₀ none) from Subtype.ext (by rw [graded_coordinate_value, hy, tangent_minor_cross_identity])]
    exact (coefficient_le_height y _).trans ((sz _ (hT m).2 _ y (p m).ζ hy).trans (mul_le_mul (le_abs_self _)
      (by linarith [(eva_104 m).2.1]) (add_nonneg (eva_104 m).1 (eva_104 m).2.2.le) (abs_nonneg _)))
  have algebraic_relation_of_cofinite_specializations : ∀ a (h : ∀ m, a ∈ (p m).k), prime_weight_term S (fun m => ⟨a, h m⟩) ∈ k₀ := fun a h => u4 _
    (number_field_image_algebraic k₀ (((bilinear_mem_span_of_mem_span S.𝒰).comp (Pi.constRingHom ℕ ℂ)).comp (algebraMap (p 0).k ℂ)) ⟨a, h 0⟩)
  have first_factor_relation_of_product : ∀ m o, tendsto_padic_of_pow_dvd_sub M (local_component_lifting (p m).T) (c₀ o) (nonpos_of_binary_coordinates (p m).T o) ≠ 0 := fun m o =>
    left_ne_zero_of_mul (coefficient_eq_mul_exp (M := M) (hT m).1 o _ ▸ (p m).ne o)
  obtain ⟨n, hn⟩ := exists_uniform_evaluation_bound g M h4 hM
  choose v v1 v2 using fun m => triv (p m).k
  choose A _ hA using fun m o => hn (local_component_lifting (p m).T) (hT m).2 (p m).k (c₀ none) (c₀ o) (nonpos_of_binary_coordinates (p m).T o)
    (fun c => z (.inl (none, c)) m) (fun c => z (.inl (o, c)) m) (v m) 0 (p m).ζ (cn m _ ▸ (p m).ne none) (first_factor_relation_of_product m o)
    (fun c => ⟨graded_coordinate_value c m, by rw [smul_mixed_monomial_inl, coefficient_eq_mul_exp (hT m).1, coefficient_eq_mul_exp (hT m).1, mul_div_mul_right _ _ (number_field_prime_condition_16.ex_pow_succ_ne_zero _)], v1 m _⟩)
    le_rfl (v2 m)
  choose 𝒟 W blo_104 using exists_glued_residue_data g M h4 hM {c | (none, c) ∈ Z} (c₀ none)
  let IsHypersurfacePresentation : ModularDivisibilityData S (analytic_index_space r) (FiniteRelationWitnesses g M) (InvolutionPreservingRepresentation r ⊕ Fin D.n) := ⟨k₀, fun o c => z (.inl (o, c)), fun χ => z (.inr χ), Sum.elim e₁ e₂,
    c₀, fun m => ⟨_, (p m).ζ⟩, fun c => z (.inl (none, c)), fun o b c m => A m o b c, W, fun m => Gal_100 M 𝔲 (p m).T,
    fun m => (p m).t, fun m => finite_relation_condition (c₀ none) (p m).T (p m).k⟩
  have L : ProjectiveBoxChart IsHypersurfacePresentation (fun m => (p m).T) 𝒟 := ⟨hT, fun m => (p m).ne, fun o c => hz (.inl (o, c)), fun χ => hz (.inr χ),
    fun χ => (pp χ).1,
    fun _ => rfl, graded_coordinate_value, hA, fun m c₁ => blo_104 c₁ _ (hT m).2 (Set.ext fun c => (cn m c ▸ (p m).homogeneous_pullback_vanishing (none, c) :))
      fun h => (p m).ne none (((p m).homogeneous_pullback_vanishing _).2 h), algebraic_relation_of_cofinite_specializations _ fun m => (p m).ζ, exists_injective_matrix_extension⟩
  have hg := fun m => coordinate_field_lift (c₀ := c₀) h0 (p m).homogeneous_system_of_integral_extension.2.2 (p m).ne (fun χ => (pp χ).1) (z · m) (hz · m)
  have ge : ∀ j, IsHypersurfacePresentation.gen j = prime_weight_term S (z j) := Sum.forall.2 ⟨fun _ => rfl, fun _ => rfl⟩
  haveI : Nonempty (FiniteRelationWitnesses g M) := ⟨c₀ none⟩
  refine L.fin (L.projective_chart_valuation_estimate tan exists_uniform_evaluation_bound h4 hM u1 u4 (fun a ha => mem_subfield_of_algebraic_sequence.le ((IntermediateField.adjoin_le_iff
    (T := k₁.toIntermediateField fun x => triple_sub_one_mul_eq_zero x.2)).2 ?_ ha)) ?_
    ⟨fun m => (p m).wt, total_degree_aeval_le_sq _ 1 (fun m => (eva_104 m).2.1) fun m => by linarith [(eva_104 m).1, (eva_104 m).2.2]⟩
    (fun j m m' h h' => h (((p m).homogeneous_pullback_vanishing j).2 (((p m').homogeneous_pullback_vanishing j).1 h'))) (fun _ => rfl) (fun _ => rfl) pp) h0 h_arg_10914 pow_dvd_of_mem_sup_span flow tan
    E.toSubfield (fun a ha => algebraic_relation_of_cofinite_specializations a fun m => (p m).le ha) fun m Δ Y a1 a2 a3 le_one_sub_inv_mul =>
      (h𝒢 _ (p m).mem (p m).ne).2 Δ Y a1 a2 a3 (p m).analytic_at_orbit_coordinates (fun f hf => ?_) _ _ pp
  · rintro _ ⟨j, rfl⟩
    rw [ge]
    exact mem_subfield_of_algebraic_sequence.ge (prime_weight_mem_polynomial_atlas fun m => (hg m).1 j)
  · by_contra hc
    have t1 : ∀ j, Tendsto (fun m => padic_series_coeff (z j m) / ht (p m).y) (hyperfilter ℕ) (𝓝 0) := fun j => by
      have a1 : IsHypersurfacePresentation.gen j ∈ k₀ := not_not.1 (not_exists.1 hc j)
      rw [ge] at a1
      have a2 := (tendsto_normalized_padic_coeff_zero (S := S) (z := z j)).1 (u1.le a1)
      exact a2
    have t0 := ((tendsto_finset_sum Finset.univ fun j _ => t1 j).const_mul 4).const_mul
      (Fintype.card (is_admissible_complex_matrix g r M × is_admissible_complex_matrix g r M) : ℝ)
    rw [Finset.sum_const_zero, mul_zero, mul_zero] at t0
    refine absurd (ge_of_tendsto' t0 fun m => ?_) (not_le.2 zero_lt_one)
    refine ((one_le_div (show 0 < ht (p m).y from S.pos m)).2 ((hg m).2 ?_)).trans (le_of_eq ?_)
    · rintro (_ | μ)
      · exact .inl rfl
      by_cases hμ : μ ∈ s
      · exact .inl ((p m).nm μ hμ)
      refine .inr ⟨.inl μ, (he₁ μ).2.1 hμ, ?_⟩
      rintro (_ | μ') h
      · exact .inr rfl
      by_cases hμ' : μ' ∈ s
      · exact .inr ((p m).nm μ' hμ')
      · exact .inl ((he₁ μ).2.2 μ' hμ' fun e => h (congrArg some e))
    · rw [mul_div_assoc, mul_div_assoc, height_eq_of_complex_coordinates_eq (z · m), Finset.sum_div]
  · have e : ∀ T : WittCoordinateLift (g + r), adjoin_image_eq_top_of_base_change c₀ (Sum.elim e₁ e₂) T ∘ Sum.map id .inr = adjoin_image_eq_top_of_base_change c₀ e₂ T := fun T =>
      funext (Sum.forall.2 ⟨fun _ => rfl, fun _ => rfl⟩)
    refine (le_one_sub_inv_mul (MvPolynomial.rename (Sum.map id .inr) f) fun m => ?_).mono fun s h => ?_
    · exact (MvPolynomial.aeval_rename _ _ _).trans ((congrArg (aeval · f) (e _)).trans
        ((h𝒢 _ (p m).mem (p m).ne).1 f hf))
    · exact (congrArg (aeval · f) (e _)).symm.trans ((MvPolynomial.aeval_rename _ _ _).symm.trans h)

end is_admissible_matrix.galois_equivariant_correspondence_growth.has_bounded_valuation_representation
