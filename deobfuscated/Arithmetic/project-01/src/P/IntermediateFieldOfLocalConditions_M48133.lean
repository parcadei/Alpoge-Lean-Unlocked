import P.PolynomialSizeBounds_M82975
import P.ExistsExponentialCountingParameters_M85387

set_option autoImplicit false
open MvPolynomial NumberField
namespace SmoothHypersurfaces_1
open ValuedPolynomialMaps
theorem intermediate_field_of_local_conditions : arithmetic_action_intermediate_valuation → substitution_and_coefficient_derivation_laws → valuation_restriction_condition_88 → PointSubgroupData → log_height_ratio_bound_by_discriminant → polynomial_size_dedekind_prime_condition → local_dedekind_condition → bounded_weighted_eval_of_theta_compatibility := by
  intro eval_product_coeff_relation exists_subst_hom_preserving_constant gi fb exists_support_pairing sh sp n d K _ _ x d3 top
  obtain ⟨e⟩ := eval_product_coeff_relation n d
  obtain ⟨ψ, g_of_lefschetz_and_symmetric_operators⟩ : ∃ ψ : Fin e.s → MvPolynomial (bounded_family_indices n d) ℚ, ∀ (F : Type) [Field F] [CharZero F] (O : ValuationSubring F) (y : bounded_family_indices n d → F), O.valuation (d : F) = 1 →
      (iterated_derivative_bound O (weighted_eval_linear y) ↔ (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1) := ⟨fun l => val (weighted_eval_linear X) (e.φ l), fun F _ _ O y h => by
    refine (gi n d e F O (weighted_eval_linear y) (hom y) h).trans (and_congr smooth_mollifier_commutator_deriv_bound (exists_congr fun l => Eq.congr_left (congrArg _ ?_)))
    refine Eq.trans (congrArg (val · _) ?_) (((exists_subst_hom_preserving_constant n _ (weighted_eval_linear X)).2.2.2.2.2.1 F (aeval y : MvPolynomial _ ℚ →ₐ[ℚ] F).toRingHom).2.2.2.1 _)
    exact ((map_sum _ _ _).trans (Finset.sum_congr rfl fun α _ => (map_monomial _ _ _).trans (congrArg _ (aeval_X y α)))).symm⟩
  have valuation_bound_weighted_family : ∀ {F : Type} [Field F] {a : F}, a ≠ 0 → (⊤ : ValuationSubring F).valuation a = 1 := fun h => valuation_eq_one_iff_mem_and_inv.2 ⟨h, trivial, trivial⟩
  have d0 : d ≠ 0 := by omega
  by_cases z : ∃ l, aeval x (ψ l) ≠ 0
  swap
  · refine ⟨1, by simp, fun r => ⟨0, fun F _ _ N y _ is_compatible_lie_extension go h _ => ?_⟩⟩
    obtain ⟨l, u⟩ := ((g_of_lefschetz_and_symmetric_operators F ⊤ y (valuation_bound_weighted_family (Nat.cast_ne_zero.2 d0))).1 (go ⊤ (valuation_bound_weighted_family (Nat.cast_ne_zero.2 is_compatible_lie_extension.ne')))).2
    exact (z ⟨l, mt (h _) (valuation_eq_one_iff_mem_and_inv.1 u).1⟩).elim
  have tt : ∀ O : ValuationSubring K, Over ℚ O → ((∃ T ∈ (fun l => insert (aeval x (ψ l))⁻¹ (Set.range x)) '' {l | aeval x (ψ l) ≠ 0}, T ⊆ O) ↔
      (∀ i, x i ∈ O) ∧ ∃ l, O.valuation (aeval x (ψ l)) = 1) := fun O o => by
    simp only [Set.exists_mem_image, Set.insert_subset_iff, Set.range_subset_iff, valuation_eq_one_iff_mem_and_inv]
    exact ⟨fun ⟨l, a, b, c⟩ => ⟨c, l, a, pow_mul_mem_of_span_mul_le o c _, b⟩, fun ⟨c, l, a, _, b⟩ => ⟨l, a, b, c⟩⟩
  obtain ⟨F₀, upper_half_plane_twist, cont_diff_at_smul_fderiv_apply⟩ := (g_of_lefschetz_and_symmetric_operators K ⊤ x (valuation_bound_weighted_family (Nat.cast_ne_zero.2 d0))).2 ⟨fun _ => trivial, z.imp fun _ => valuation_bound_weighted_family⟩
  replace cont_diff_at_smul_fderiv_apply := ((exists_subst_hom_preserving_constant n _ F₀).2.2.2.2.2.1 K (⊤ : ValuationSubring K).subtype).2.2.2.2 cont_diff_at_smul_fderiv_apply
  rw [upper_half_plane_twist] at cont_diff_at_smul_fderiv_apply
  obtain ⟨p, m, τ, f, g, ind, pair_eq_code_of_equality, al, fr⟩ := fb n d ℚ K (weighted_eval_linear x) _ d3 (hom x) cont_diff_at_smul_fderiv_apply ((Set.toFinite _).image _) fun T u O o v => ⟨weighted_eval_linear x, 1,
    (g_of_lefschetz_and_symmetric_operators K O x (valuation_eq_one_iff_mem_and_inv.2 ⟨Nat.cast_ne_zero.2 d0, natCast_mem O d, by simpa using o (d : ℚ)⁻¹⟩)).2 ((tt O o).1 ⟨T, u, v⟩), (exists_subst_hom_preserving_constant n _ _).1.symm⟩
  obtain ⟨u₀, w, u0, hw, h1⟩ := exists_support_pairing K _ e.s p m x ψ τ f top z ind pair_eq_code_of_equality fun O o => by
    simpa only [tt O o] using fr O o
  choose Q hQ using fun α => den (k := ℚ) (al α)
  obtain ⟨u, u1, h2⟩ := sp n d p K x τ g Q u₀ w top hw hQ
  refine ⟨u * u₀, by rw [map_mul]; exact mul_ne_zero u1 u0, fun r => ?_⟩
  obtain ⟨a, h1⟩ := h1 r
  obtain ⟨b, h2⟩ := h2 r
  obtain ⟨c, eval_eq_zero_of_aeval_eq_zero_of_indep, h3⟩ := exists_exponential_counting_parameters a (Nat.pos_of_ne_zero d0) b
  refine ⟨c, fun F _ _ N y hr is_compatible_lie_extension go h ne => ?_⟩
  obtain ⟨H, H1, l1, exists_square_decomposition_of_quartic⟩ := h3 N |(discr F : ℝ)| is_compatible_lie_extension (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have local_congruence_of_intertwining : ∀ {L : Type} [Field L] {A B : ℝ} {t : L}, A ≤ B → Pol_100 A t → Pol_100 B t := fun l s => ⟨s.1.imp fun _ k => ⟨k.1, k.2.1.trans l, k.2.2⟩, fun ι => (s.2 ι).trans l⟩
  obtain ⟨L, _, _, _, g', rk, s⟩ := h2 F y H hr H1 h ne fun j => local_congruence_of_intertwining (l1 _ (h1 F y (N * d) hr (Nat.mul_pos is_compatible_lie_extension (Nat.pos_of_ne_zero d0)) h
    (right_ne_zero_of_mul (map_mul (aeval y) u u₀ ▸ ne)) (fun O v => (g_of_lefschetz_and_symmetric_operators F O y (homogeneous_eval_ne_zero_and_place (mul_comm N d ▸ v))).1 (go O (homogeneous_eval_ne_zero_and_place v))) j)) (sh F _).1
  exact ⟨L, _, ‹_›, _, g', rk.trans eval_eq_zero_of_aeval_eq_zero_of_indep, fun α => local_congruence_of_intertwining exists_square_decomposition_of_quartic (s α)⟩
end SmoothHypersurfaces_1
