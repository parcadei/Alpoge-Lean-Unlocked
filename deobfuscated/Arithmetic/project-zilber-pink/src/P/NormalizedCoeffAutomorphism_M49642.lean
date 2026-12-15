import P.ValuationNeighborhoodCondition_M17130
import P.PowerBasisDifferentBound_M94213
import P.RiemannThetaAddition_M01083
set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.CompatibleRealComplexCoordinates
open Matrix Complex Filter Topology SiegelGeometry.weighted_degree_sequence_condition SiegelGeometry.number_field_prime_condition_16 SiegelGeometry.scaled_corrections_mem_valuation_subring
open MvPolynomial (eval C X aeval monomial)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem eval_smul_of_homogeneous {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (h : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) :
    eval (s • x) P = s ^ k * eval x P := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [h.degree_eq_sum_deg_support hm, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  ring

theorem nor_100 (a2 : F.complex_automorphism_orbit_laws) {K : Subfield ℂ} (hK : Countable K) {c : ℂ}
    (h : ∀ σ : ℂ ≃+* ℂ, (∀ y ∈ K, σ y = y) → σ c = c) : c ∈ K := by
  obtain ⟨-, a, b⟩ := a2 K hK
  have al := a c ((Set.countable_singleton c).mono (by rintro _ ⟨σ, u, rfl⟩; exact h σ u))
  have x : ∀ i, IsAlgebraic K (![1, c] i) := Fin.forall_fin_two.2 ⟨isAlgebraic_one, al⟩
  obtain ⟨d, σ, s1, -, ⟨L, _, l1, exists_square_decomposition_of_quartic⟩, s2⟩ := b (Fin 2) ![1, c] (by simp) fun i j => (x j).mul (x i).inv
  have : d ≤ 1 := Fin.subsingleton_iff_le_one.1 ⟨fun i j => s2 i j ⟨1, one_ne_zero, funext
    (Fin.forall_fin_two.2 ⟨by simp, by simp [h _ (s1 i), h _ (s1 j)]⟩)⟩⟩
  obtain rfl := IntermediateField.finrank_eq_one_iff.1 (le_antisymm (l1.trans this) Module.finrank_pos)
  obtain ⟨y, e⟩ := IntermediateField.mem_bot.1 (exists_square_decomposition_of_quartic 0 1)
  exact (e.trans (div_one c)).subst (motive := (· ∈ K)) y.2

theorem valuation_extension_of_height_bound (a2 : F.complex_automorphism_orbit_laws) : valuation_extension_condition_22 := by
  classical
  intro A κ _ Y θ K hK H k P
  induction hn : P.support.card using Nat.strong_induction_on generalizing P with | _ n ih =>
  intro h z
  subst hn
  have lt : ∀ {Q R : MvPolynomial κ ℂ} {m}, Q.support ⊆ P.support → R.support ⊆ P.support → m ∈ P.support →
      Q.coeff m = R.coeff m → (Q - R).support ⊂ P.support := fun a b c d => (Finset.ssubset_iff_of_subset
    ((MvPolynomial.support_sub _ _ _).trans (Finset.union_subset a b))).2 ⟨_, c, by simp [d]⟩
  have hs : ∀ {Q : MvPolynomial κ ℂ} (c : ℂ), Q.IsHomogeneous k → (c • Q).IsHomogeneous k := fun c =>
    (MvPolynomial.homogeneousSubmodule κ ℂ k).smul_mem c
  obtain rfl | ne := eq_or_ne P 0
  · exact zero_mem _
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.1 ne
  obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data, normal_level_polynomial_bound⟩ : ∃ Q : MvPolynomial κ ℂ, P.coeff m • Q = P ∧ Q.coeff m = 1 ∧ Q.support ⊆ P.support ∧
      Q.IsHomogeneous k ∧ ∀ τ ∈ Y, eval (θ τ) Q = 0 := ⟨(P.coeff m)⁻¹ • P, smul_inv_smul₀ hm P, by simp [hm],
    MvPolynomial.support_smul, hs _ h, fun τ a => by simp [z τ a]⟩
  by_cases! c : ∀ σ : ℂ ≃+* ℂ, (∀ y ∈ K, σ y = y) → MvPolynomial.map σ.toRingHom Q - Q = 0
  · exact bracket_quadratic_form_le ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨definable_exists_finite_coefficient_data, fun m => nor_100 a2 hK fun σ a =>
      (MvPolynomial.coeff_map σ.toRingHom Q m).symm.trans (congrArg (·.coeff m) (sub_eq_zero.1 (c σ a))), normal_level_polynomial_bound⟩)
  obtain ⟨σ, a, c⟩ := c
  have r1 := lt ((MvPolynomial.support_map_subset σ.toRingHom Q).trans eva_104) eva_104 (MvPolynomial.mem_support_iff.2 hm)
    (by simp [MvPolynomial.coeff_map, definable_formula_exists_arrays])
  have r2 := (definable_exists_finite_coefficient_data.map σ.toRingHom).sub definable_exists_finite_coefficient_data
  have add_le_mul_add_div : ∀ τ ∈ Y, eval (θ τ) (MvPolynomial.map σ.toRingHom Q - Q) = 0 := fun τ b => by
    obtain ⟨p, -, u, s, v, w⟩ := H σ.symm (fun y x => σ.symm_apply_eq.2 (a y x).symm) τ b
    have := normal_level_polynomial_bound p u
    rw [w, eval_smul_of_homogeneous definable_exists_finite_coefficient_data, mul_eq_zero, or_iff_right (pow_ne_zero k v)] at this
    rw [map_sub, normal_level_polynomial_bound τ b, sub_zero, ← map_zero σ.toRingHom, ← this, MvPolynomial.map_eval]
    congr 2; funext i; simp
  generalize MvPolynomial.map σ.toRingHom Q - Q = R at *
  obtain ⟨j, hj⟩ := MvPolynomial.ne_zero_iff.1 c
  rw [← sub_add_cancel P ((P.coeff j / R.coeff j) • R)]
  exact add_mem (ih _ (Finset.card_lt_card (lt subset_rfl (MvPolynomial.support_smul.trans r1.1)
    (r1.1 (MvPolynomial.mem_support_iff.2 hj)) (by simp [hj]))) _ rfl (h.sub (hs _ r2)) fun τ b => by simp [z τ b, add_le_mul_add_div τ b])
    (Submodule.smul_mem _ _ (ih _ (Finset.card_lt_card r1) R rfl r2 add_le_mul_add_div))

theorem ex_pow_eq_imaginary_unit (a : ℂ) (n : ℕ) : ex a ^ n = ex (n * a) := by rw [← zpow_natCast, ← ex_zpow, Int.cast_natCast]
theorem double_pair_locus_eq_fourth_power {M : ℕ} : dou_100 M = ex (1 / (8 * M ^ 2)) ^ 4 := by
  rw [dou_100, ex_pow_eq_imaginary_unit]; congr 1; push_cast; ring

theorem polynomial_condition_of_adjoint_relation (dq : valuation_extension_condition_22) (t0 : adjoint_relation_of_local_coordinates) : finite_equations_for_tangent_minor_image := by
  rintro g M ⟨-, ⟨𝒯, ⟨M0, -, -, c, -, -, -, -, -, -, B⟩, hT⟩, g1, -⟩ c₀
  have hz := double_pair_locus_eq_fourth_power (M := M)
  generalize ex (1 / (8 * M ^ 2)) = ζ at *
  let φ : MvPolynomial (Option (FiniteRelationWitnesses g M)) ℤ →+* MvPolynomial (FiniteRelationWitnesses g M) ℂ := (aeval fun o => o.elim (C ζ) X : _ →ₐ[ℤ] _).toRingHom
  have e : ∀ x f, aeval (fun o : Option (FiniteRelationWitnesses g M) => o.elim ζ x) f = eval x (φ f) := fun x =>
    RingHom.congr_fun (MvPolynomial.ringHom_ext' (f := (aeval fun o : Option (FiniteRelationWitnesses g M) => o.elim ζ x : _ →ₐ[ℤ] ℂ).toRingHom)
      (g := (eval x).comp φ) (RingHom.ext_int _ _) fun o => by cases o <;> simp [φ])
  obtain ⟨𝓔, hE⟩ := IsNoetherian.noetherian (⨅ τ ∈ {τ ∈ exi_130 g | number_field_evaluation_estimate M τ c₀ ≠ 0}, RingHom.ker ((eval (tangent_minor_cross_identity M c₀ τ)).comp φ))
  replace hE : ∀ f, f ∈ Ideal.span (𝓔 : Set _) ↔ ∀ τ ∈ exi_130 g, number_field_evaluation_estimate M τ c₀ ≠ 0 → eval (tangent_minor_cross_identity M c₀ τ) (φ f) = 0 := fun f => by
    rw [Ideal.span, hE]; simp
  simp only [e]
  refine ⟨𝓔, fun τ a b f c => (hE f).1 (Ideal.subset_span c) τ a b, fun x hx ⟨T, t1, t2⟩ => ?_⟩
  replace hx : ∀ F ∈ φ.range, (∀ τ ∈ exi_130 g, number_field_evaluation_estimate M τ c₀ ≠ 0 → eval (tangent_minor_cross_identity M c₀ τ) F = 0) → eval x F = 0 := by
    rintro _ ⟨f, rfl⟩ a
    exact (Ideal.span_le (I := RingHom.ker ((eval x).comp φ))).2 hx ((hE f).2 a)
  have index_weight : ∀ c, X c ∈ φ.range := fun c => ⟨X (some c), by simp [φ]⟩
  have xC : ∀ a ∈ Subring.closure {ζ}, C a ∈ φ.range := (Subring.closure_le (t := φ.range.comap C)).2
    (Set.singleton_subset_iff.2 ⟨X none, by simp [φ]⟩)
  have one : x c₀ - 1 = 0 := by simpa using hx _ (sub_mem (index_weight c₀) (one_mem _)) fun τ _ b => by simp [tangent_minor_cross_identity, b]
  obtain ⟨τ, a, s, -, rfl⟩ := B.image x ⟨T, (hT T).2 t1, Finset.prod_ne_zero_iff.2 t2⟩ fun k P h z => by
    refine (Submodule.span_le (p := (RingHom.ker (eval x)).restrictScalars ℂ)).2 ?_
      (dq _ _ (exi_130 g) (number_field_evaluation_estimate M) (Subfield.closure {ζ}) (Cardinal.mk_le_aleph0_iff.1
        ((Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl))) (fun σ u p v =>
          ((t0 g M M0 g1).1 σ (by rw [hz, map_pow, u ζ (Subfield.subset_closure rfl)]) p v).imp
            fun _ w => w.elim fun _ w => w.2) k P h z)
    rintro Q ⟨bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩
    have mono : ∀ m, ∃ b ≠ 0, C b ∈ φ.range ∧ C b * monomial m (Q.coeff m) ∈ φ.range := fun m => by
      obtain ⟨u, hu, v, wed_100, w⟩ := Subfield.mem_closure_iff.1 (definable_formula_exists_arrays m)
      obtain rfl | v0 := eq_or_ne v 0
      · exact ⟨1, one_ne_zero, one_mem _, by rw [← w, div_zero, map_zero, mul_zero]; exact zero_mem _⟩
      refine ⟨v, v0, xC v wed_100, ?_⟩
      rw [MvPolynomial.monomial_eq, ← mul_assoc, ← map_mul, ← w, mul_div_cancel₀ _ v0]
      exact mul_mem (xC u hu) (prod_mem fun i _ => pow_mem (index_weight i) _)
    obtain ⟨b, exi_122, -, evr_100⟩ := Finset.sum_induction (s := Q.support) (fun m => monomial m (Q.coeff m))
      (fun F => ∃ b ≠ 0, C b ∈ φ.range ∧ C b * F ∈ φ.range) (fun F G ⟨a, a0, a1, a2⟩ ⟨b, exi_122, evr_100, blm_100⟩ =>
        ⟨a * b, mul_ne_zero a0 exi_122, by
          rw [map_mul, mul_add, mul_assoc _ _ G, mul_comm (C a) (C b), mul_assoc]
          exact ⟨mul_mem evr_100 a1, add_mem (mul_mem evr_100 a2) (mul_mem a1 blm_100)⟩⟩)
      ⟨1, one_ne_zero, one_mem _, by rw [mul_zero]; exact zero_mem _⟩ fun m _ => mono m
    rw [← Q.as_sum] at evr_100
    have := hx _ evr_100 fun τ a _ => by
      rw [map_mul, show tangent_minor_cross_identity M c₀ τ = (number_field_evaluation_estimate M τ c₀)⁻¹ • number_field_evaluation_estimate M τ from funext fun _ => div_eq_inv_mul _ _, eval_smul_of_homogeneous bracket_quadratic_form_le,
        eva_104 τ a, mul_zero, mul_zero]
    rw [map_mul, MvPolynomial.eval_C] at this
    exact (mul_eq_zero.1 this).resolve_left exi_122
  replace one : s * number_field_evaluation_estimate M τ c₀ = 1 := sub_eq_zero.1 one
  exact ⟨τ, a, right_ne_zero_of_mul_eq_one one, funext fun c => by
    rw [tangent_minor_cross_identity, div_eq_inv_mul, ← eq_inv_of_mul_eq_one_left one]; rfl⟩

theorem exists_mul_vec_eq_add_of_congruent {N : ℕ} {A : upper_half_plane_relation g ℤ} (h : congruent_at_prime N A 1) (a : IntegralLieBracketBasis g) : ∃ n, A *ᵥ a = a + (N : ℤ) • n := by
  choose B hB using h
  exact ⟨of B *ᵥ a, by rw [← smul_mulVec, ← show A - 1 = (N : ℤ) • of B from Matrix.ext hB, sub_mulVec, one_mulVec]; abel⟩
theorem rational_intertwiner_translate (τ : WittCoordinateLift g) (a n : IntegralLieBracketBasis g) {N : ℕ} (h : 0 < N) : (exists_rational_intertwiner_of_weight_vanishing τ fun i => ((a + ((2 * N : ℕ) : ℤ) • n) i : ℚ) / N) =
    ex (map_aeval_eq_zero_of_ker_le n a / N) * exists_rational_intertwiner_of_weight_vanishing τ fun i => (a i : ℚ) / N := by
  have := rational_shift_invariance τ a ((2 : ℤ) • n) (Int.natCast_ne_zero.2 h.ne')
  rw [smul_smul, Int.cast_natCast, mul_comm (N : ℤ)] at this
  refine this.trans (congrArg (· * _) (ex_eq_of_sub_even (2 * exists_combined_theta_data n) ?_))
  have : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  simp only [exists_combined_theta_data, map_aeval_eq_zero_of_ker_le, smul_dotProduct, Pi.smul_apply, smul_eq_mul, mul_mul_mul_comm (2 : ℤ) _ 2, ← Finset.mul_sum]
  push_cast; field_simp; ring
def pre_100 {M : ℕ} (c : FiniteRelationWitnesses g M) : IntegralLieBracketBasis g := fun i => ((c i : ℕ) : ℤ)
theorem theta_value_eq_scaled_eval {M : ℕ} (τ : WittCoordinateLift g) (c : FiniteRelationWitnesses g M) : number_field_evaluation_estimate M τ c = exists_rational_intertwiner_of_weight_vanishing τ fun i => (pre_100 c i : ℚ) / M := by simp [number_field_evaluation_estimate, pre_100]
theorem scaled_matrix_action (l : ℕ) (τ : WittCoordinateLift g) (a : IntegralLieBracketBasis g) : theta_coefficient_1 (2 * l) τ a = exists_rational_intertwiner_of_weight_vanishing τ fun i => (a i : ℚ) / (4 * l : ℕ) := by
  rw [theta_coefficient_1]; congr 1; funext i; push_cast; ring

theorem valuation_extension_of_height_1 (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (level_subgroup_of_matrix_and_polynomial : height_condition) : valuation_extension_condition_9 := by
  rintro g M ⟨-, ⟨𝒯, lv, -⟩, g1, -⟩ σ c₀ τ hτ τ' hτ' h0 hz hr
  have ⟨M0, analytic_index_list_1, _, c, _, _, _, _, _, _, B⟩ := lv
  have valuation_intertwining_error_le : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  have p2 : 0 < 2 * M ^ 2 := by positivity
  obtain ⟨τ₁, u, mk, k, shifted_commutator_sandwich_eq_zero, mul_106⟩ := g1 σ τ hτ
  obtain ⟨r, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := exp_ad_and_neg_eq (mul_106.symm.trans (show σ (dou_100 M) = dou_100 M by rw [double_pair_locus_eq_fourth_power, map_pow, hz]))
  have scaled_product_le_scaled_sq : k - 1 = (2 * M ^ 2 : ℕ) * r := by
    apply Int.cast_injective (α := ℂ); push_cast; field_simp at ad_mul_vec_eq_inclusion_mul_ad_mul_projection; linear_combination ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  have eventually_one_le_weighted_norm_sq : congruent_at_prime (2 * M ^ 2) (u (2 * M ^ 2)) 1 := by
    rw [shifted_commutator_sandwich_eq_zero]; rintro (i | i) (j | j) <;> simp only [Matrix.sub_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply, Sum.inl.injEq, Sum.inr.injEq] <;> (try split_ifs) <;> simp_all
  obtain ⟨κ, h_ne_zero_319, hκ⟩ := mk.val
  have n1 : ∀ c, σ (number_field_evaluation_estimate M τ c) = κ * number_field_evaluation_estimate M τ₁ c := fun c => by
    obtain ⟨n, hn⟩ := exists_mul_vec_eq_add_of_congruent eventually_one_le_weighted_norm_sq (pre_100 c)
    rw [theta_value_eq_scaled_eval, hκ M _ p2 dvd_rfl, hn, show ((2 * M ^ 2 : ℕ) : ℤ) = (2 * M : ℕ) * M by push_cast; ring, mul_smul,
      rational_intertwiner_translate _ _ _ M0, ← theta_value_eq_scaled_eval, map_aeval_eq_zero_of_ker_le, smul_dotProduct, smul_eq_mul, Int.cast_mul, Int.cast_natCast, mul_div_cancel_left₀ _ valuation_intertwining_error_le,
      quadratic_exp_invariant_int_shift, one_mul]
  have map_zeta_ratio_inv_action : number_field_evaluation_estimate M τ₁ c₀ ≠ 0 := right_ne_zero_of_mul (n1 c₀ ▸ (map_ne_zero σ).2 h0)
  have determinant_product_equations_of_fintype : number_field_evaluation_estimate M τ' c₀ ≠ 0 := fun z => by simpa [tangent_minor_cross_identity, h0, z] using hr c₀
  obtain ⟨γ, hγ, rfl⟩ := B.sep τ₁ mk.tgt τ' hτ' ⟨_, div_ne_zero determinant_product_equations_of_fintype map_zeta_ratio_inv_action, funext fun c => by
    have := hr c
    rw [tangent_minor_cross_identity, tangent_minor_cross_identity, map_div₀, n1, n1, mul_div_mul_left _ _ h_ne_zero_319] at this
    rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, this, div_mul_cancel₀ _ determinant_product_equations_of_fintype]⟩
  obtain ⟨ε, e1, e2⟩ := exists_equivalent_action exists_square_decomposition_of_quartic γ (B.symplectic_phase_eq γ hγ)
  rw [← e2 _ mk.tgt] at determinant_product_equations_of_fintype ⊢
  have dot_product_singleton_words := galois_level_compatibility_translate level_subgroup_of_matrix_and_polynomial mk ε (.inl (congruent_of_dvd (analytic_index_list_1.mul_left 2) e1))
  have d : 2 * M ∣ 2 * M ^ 2 := mul_dvd_mul_left 2 (dvd_pow_self M two_ne_zero)
  have c2 : congruent_at_prime (2 * M) (ε.1 * u (2 * M ^ 2)) 1 := mul_one (1 : upper_half_plane_relation g ℤ) ▸ congruent_intertwiner_mul e1 (congruent_of_dvd d eventually_one_le_weighted_norm_sq)
  refine ⟨_, dot_product_singleton_words, congruent_at_prime_trans (dot_product_singleton_words.cyclotomic_exponents_compatible _ _ p2 d) c2, ?_⟩
  obtain ⟨κ, h_ne_zero_319, hκ⟩ := dot_product_singleton_words.val
  obtain ⟨n, hn⟩ := exists_mul_vec_eq_add_of_congruent c2 (pre_100 c₀)
  obtain ⟨k, s, hk⟩ : ∃ (k : ℕ) (s : ℤ), k + map_aeval_eq_zero_of_ker_le n (pre_100 c₀) = M * s := ⟨(-map_aeval_eq_zero_of_ker_le n (pre_100 c₀) % M).toNat, -(-map_aeval_eq_zero_of_ker_le n (pre_100 c₀) / M), by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.emod_def]; ring⟩
  refine ⟨8 * M * k, fun l N is_compatible_lie_extension hN a => ?_⟩
  rw [bounded_doubled_coordinates, bounded_doubled_coordinates, map_div₀, scaled_matrix_action, scaled_matrix_action, hκ _ N is_compatible_lie_extension (by convert hN using 1; ring), theta_value_eq_scaled_eval τ, hκ M _ p2 dvd_rfl, hn,
    rational_intertwiner_translate _ _ _ M0, ← theta_value_eq_scaled_eval, mul_div_mul_left _ _ h_ne_zero_319, div_mul_eq_div_div_swap, div_eq_iff (ex_pow_succ_ne_zero _), mul_right_comm,
    ex_pow_eq_imaginary_unit, ← determinant_product_equations_add, ex_eq_of_sub_even (b := 0) s, ex_zero_2, one_mul]
  have := congrArg (Int.cast : ℤ → ℂ) hk
  push_cast at this ⊢
  field_simp
  linear_combination this

theorem valuative_descent_of_analytic_independence (m : holds_for_admissible_forms.analytic_independence_condition_2) : valuative_descent_condition := fun g y => (m g y).1.1

end SiegelGeometry.CompatibleRealComplexCoordinates
