import P.InseparableResidueComparison_M45289
import P.WeightedIrreducibilityBounds_M48444
import P.ExistsAdjoinCoeffsOfValuationCover_M19837
import P.ExistsAnalyticInverseAdd_M14224
set_option autoImplicit false

noncomputable section
open MvPolynomial NumberField Module SmoothHypersurfaces_1 SmoothHypersurfaces_1.EffectiveForm_1
open Fintype (card)
namespace ProjectiveVarieties_1.E
namespace valuation_absolute_value_bound_2
open PolynomialValuation_3 (height_estimate_of_quartic_duplication exists_combined_theta_data valuation_bound_weighted_family)
attribute [local irreducible] relation_monomials
variable {s N d e : ℕ} (c : ℕ) (ζ : Fin e → RelationTerm s N → Fin (d + 1))
def analytic_comparison_of_trace (d : ℕ) : Fin e ⊕ (Fin c → Fin e) × (Fin c → Fin N) → ℕ := Sum.elim (fun _ => d) fun _ => c * (d - 1)
section
variable {A B : Type} [CommRing A] [CommRing B] (F : matrix_coordinate_polynomial s N A)
def supported_monomial_degree_bound : Matrix (Fin N × Fin N) (Fin e) A := .of fun r t => eval (fun q => ((ζ t q : ℕ) : A)) (valuation_bound_weighted_family F r)
def power_series_lift_of_generators := exists_combined_theta_data c fun t => height_estimate_of_quartic_duplication F fun q => ((ζ t q : ℕ) : A)
theorem exists_map_of_embedding_families (ψ : A →+* B) : supported_monomial_degree_bound ζ (map ψ F) = (supported_monomial_degree_bound ζ F).map ψ ∧ ∀ n, exists_homogeneous_decomposition_2 (power_series_lift_of_generators c ζ (map ψ F)) n e = (exists_homogeneous_decomposition_2 (power_series_lift_of_generators c ζ F) n e).map ψ := by
  have z : ∀ t, (ψ ∘ fun q => ((ζ t q : ℕ) : A)) = fun q => ((ζ t q : ℕ) : B) := fun t => funext fun q => map_natCast ψ _
  refine ⟨Matrix.ext fun r t => ?_, fun n => Matrix.ext fun α p => ?_⟩
  · rw [Matrix.map_apply, supported_monomial_degree_bound, supported_monomial_degree_bound, Matrix.of_apply, Matrix.of_apply, ← PolynomialValuation_3.eval_map_weighted_family, z]
  · simp only [Matrix.map_apply, exists_homogeneous_decomposition_2, Matrix.of_apply, power_series_lift_of_generators, ← coeff_map, map_mul, map_monomial, map_one, PolynomialValuation_3.map_combined_theta_data, PolynomialValuation_3.map_quartic_duplication, z]
variable {F}
theorem hom (o : ReductionAndAtlasHypotheses) (h : matrix_polynomial_degree_bound d F) (j) : (power_series_lift_of_generators c ζ F j).IsHomogeneous (analytic_comparison_of_trace c d j) := by
  have a : ∀ z, (height_estimate_of_quartic_duplication F z).IsHomogeneous d := fun z => (mem_homogeneousSubmodule d _).1 (Submodule.span_le.2 (Set.range_subset_iff.2 fun β =>
    (mem_homogeneousSubmodule d _).2 (((o.exists_ratio_generators s N d).2 A F h).1 β)) (PolynomialValuation_3.evaluation_mem_span_generators h z))
  obtain j | j := j
  · rw [power_series_lift_of_generators, exists_combined_theta_data, analytic_comparison_of_trace, Sum.elim_inl, Sum.elim_inl]
    exact a _
  · rw [power_series_lift_of_generators, exists_combined_theta_data, analytic_comparison_of_trace, Sum.elim_inr, Sum.elim_inr]
    exact (o.gen N A _ _).2.2.1 d c (fun _ => a _) _ _
end
section
variable {k : Type} [Field k] {F : matrix_coordinate_polynomial s N k} (transfer_invariant_valuation_predicate : FiniteSetWithZeroAndFinset) (exists_injective_matrix_extension : ζ.Surjective) (pair_eq_code_of_equality : (d.factorial : k) ≠ 0) (h : matrix_polynomial_degree_bound d F)
include transfer_invariant_valuation_predicate exists_injective_matrix_extension pair_eq_code_of_equality h
theorem finite_scale_reduction {I : _} (n : (weighted_partial_coeff_matrix I F).det ≠ 0) (y : Fin N × Fin N → k) (z : ∀ t, ∑ r, supported_monomial_degree_bound ζ F r t * y r = 0) : y = 0 := by
  have e : transform_matrix_polynomial (.of fun i j => y (i, j)) F = ∑ r : Fin N × Fin N, C (y r) * valuation_bound_weighted_family F r := by
    simp only [transform_matrix_polynomial, valuation_bound_weighted_family, Finset.mul_sum, ← Fintype.sum_prod_type', Matrix.of_apply]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right]
  have q := (transfer_invariant_valuation_predicate s N d k _ pair_eq_code_of_equality (multiadditive_extension h (.of fun i j => y (i, j)))).1 (exists_injective_matrix_extension.forall.2 fun t => by
    simp only [e, map_sum, map_mul, eval_C, mul_comm (y _)]
    exact z t)
  exact Matrix.eq_zero_of_mulVec_eq_zero n (funext fun r => (differential_field_condition_11.co (.of fun i j => y (i, j)) F I r).symm.trans (by rw [q]; rfl))
theorem lifted_generator_not_evaluable (r : polynomial_map_family_condition c (exists_ratio_generators d F)) (K : Type) [Field K] (φ : k →+* K) (x : Fin N → K) : ¬ power_series_evaluation_condition (gen (power_series_lift_of_generators c ζ F)) φ x := fun o => by
  have a : ∀ β, exists_ratio_generators d F β ∈ Submodule.span k (Set.range fun t => height_estimate_of_quartic_duplication F fun q => ((ζ t q : ℕ) : k)) := fun β =>
    Submodule.span_mono (Set.range_subset_iff.2 (exists_injective_matrix_extension.forall.2 fun t => Set.mem_range.2 ⟨t, by rw [slice_intersection_dimension_bound, height_estimate_of_quartic_duplication]⟩)) ((transfer_invariant_valuation_predicate s N d k F pair_eq_code_of_equality h).2 β)
  choose w hw using fun β => (Submodule.mem_span_range_iff_exists_fun k).1 (a β)
  have m : ∀ j, power_series_lift_of_generators c ζ F j ∈ gen (power_series_lift_of_generators c ζ F) := fun j => Ideal.subset_span ⟨j, rfl⟩
  obtain ⟨ι, κ, n⟩ := r K φ x ⟨o.1, fun f hf => o.2 f ((Ideal.span_le.2 (Set.range_subset_iff.2 fun β => hw β ▸
    sum_mem fun t _ => Submodule.smul_of_tower_mem _ _ (m (.inl t))) : _ ≤ gen (power_series_lift_of_generators c ζ F)) hf)⟩
  have := PolynomialValuation_3.two_sided_phase_product_identity (gen (power_series_lift_of_generators c ζ F)) (fun a t => C (w (ι a) t)) (fun t b => pderiv (κ b) (height_estimate_of_quartic_duplication F fun q => ((ζ t q : ℕ) : k))) fun ι => m (.inr (ι, κ))
  simp only [C_mul', ← Derivation.map_smul, ← map_sum, hw] at this
  exact n (o.2 _ this)
end
theorem prod_pow_le_of_coordinate_bounds {K : Type} [Field K] {F : matrix_coordinate_polynomial s N K} {b u : ℕ} {T : ℝ} (t : 2 ≤ T) (h : determinant_product_equations b T u F) (u1 : 1 ≤ u) (a1 : card (RelationTerm s N) ≤ u) (a2 : c ≤ u) (a3 : c.factorial ≤ u)
    (le_one_sub_inv_mul : d ≤ u) (iterate_two_pow_le_ack : s + 1 ≤ u) (iterate_ack_le_higher_ack : e ≤ u) : (∀ r j, WeightedIrreducibilityBounds b T (24 * u ^ 4) (supported_monomial_degree_bound ζ F r j)) ∧ ∀ α p, WeightedIrreducibilityBounds b T (24 * u ^ 4) (exists_homogeneous_decomposition_2 (power_series_lift_of_generators c ζ F) (fun j => e - analytic_comparison_of_trace c d j) e α p) := by
  obtain ⟨p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := auxiliary_quartic_bounds u1 a1 a2 a3
  have z : ∀ j q, WeightedIrreducibilityBounds b T u ((ζ j q : ℕ) : K) := fun j q => WeightedIrreducibilityBounds.linear_differential_operator_identity t ((ζ j q).is_le.trans le_one_sub_inv_mul)
  have l := fun j => h.fg_adjoin_and_is_transcendence_basis t (m := u) (G := fun q => if q.1 = 0 then X q.2 else C ((ζ j q : ℕ) : K)) fun q => by
    split_ifs
    exacts [determinant_product_equations.X t _ u1, determinant_product_equations.compare_compatible_matrix_images (α := 0) (fun _ => Nat.zero_le _) (z j q)]
  have l' : ∀ j, determinant_product_equations b T (11 * u ^ 4) (power_series_lift_of_generators c ζ F j) := Sum.forall.2 ⟨fun j => (l j).up t p2, fun j => (determinant_product_equations.det t fun i m => (l (j.1 i)).aev_100 t (j.2 m)).up t projection_eq_of_bracket_eq_zero⟩
  exact ⟨fun r j => ((determinant_product_equations.pol_100 t (m := u) (((Fintype.card_fin _).trans_le iterate_two_pow_le_ack).trans Nat.lt_two_pow_self.le) fun i => (determinant_product_equations.X t _ u1).mul (h.aev_100 t _)).ev t (z j)).up t transpose_mul_form_eq_form_mul,
    fun α p => (((determinant_product_equations.compare_compatible_matrix_images (k := u) (fun v => (monomial_exponent_le_degree p.2 v).trans ((Nat.sub_le _ _).trans iterate_ack_le_higher_ack)) (WeightedIrreducibilityBounds.tendsto_of_flat_valuation_transfer t)).mul (l' p.1)).eval_two_relation_of_algebraic_coefficients t _).up t (by omega)⟩
theorem exists_computable_bound (k : primrec_computable_arithmetic_closure) {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) : ∃ c, Computable c ∧ ∀ σ, ∃ e u p m, e = f (σ * σ + σ) + (σ + 1) ^ (σ * σ + σ) + (σ * σ + σ) ∧
    u = e + σ.factorial ∧ p = (e + 1) ^ σ ∧ m = e + e + p + (e + p * p) * p ∧ c σ = g m * (1 + 1) + (0 + (u * (24 * u ^ 4) + 1)) + 1 + (e + e + 1 + m * m + m * m) := by
  have add := fun {f g} a b => ((k f g).2 a b).1
  have mul := fun {f g} a b => ((k f g).2 a b).2.1
  have pow := fun {f g} a b => ((k f g).2 a b).2.2.1
  have i : Computable fun σ : ℕ => σ := Computable.id
  have n := @Computable.const ℕ ℕ _ _
  have a := add (mul i i) i
  have e := add (add (hf.comp a) (pow (add i (n 1)) a)) a
  have u := add e ((k _ _).2 i i).2.2.2
  have p := pow (add e (n 1)) i
  have m := add (add (add e e) p) (mul (add e (mul p p)) p)
  exact ⟨_, add (add (add (mul (hg.comp m) (n (1 + 1))) (add (n 0) (add (mul u (mul (n 24) (pow u (n 4)))) (n 1)))) (n 1))
    (add (add (add (add e e) (n 1)) (mul m m)) (mul m m)), fun σ => ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl⟩⟩
end valuation_absolute_value_bound_2
open valuation_absolute_value_bound_2 in
theorem discrete_bound_of_finite_ball : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → intermediate_field_valuation_condition_11 → right_inverse_with_bounded_entries → FiniteSetWithZeroAndFinset → dedekind_domain_condition := by
  rintro o option_elim_comp_1 ⟨f, hf, exists_common_pullback_ring⟩ ⟨g, hg, is_semisimple_ad_of_commuting⟩ transfer_invariant_valuation_predicate
  obtain ⟨C₀, hC, k⟩ := exists_computable_bound option_elim_comp_1.primitive_recursive hf hg
  refine ⟨C₀, hC, fun σ s N n d a b K _ _ F sz _ exists_iterate_stable_prime_subset M H M0 H1 sF go => ?_⟩
  obtain ⟨e, u, p, m, he, hu, hp, hm, hc⟩ := k σ
  have cN : N - (n + 1) ≤ σ := by omega
  generalize N - (n + 1) = c at go cN ⊢
  generalize C₀ σ = C' at hc ⊢
  have v1 : card (RelationTerm s N) ≤ σ * σ + σ := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← add_one_mul]
    exact Nat.mul_le_mul (by omega) (by omega)
  have v2 : (d + 1) ^ card (RelationTerm s N) ≤ (σ + 1) ^ (σ * σ + σ) := (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) v1)
  have v3 : 0 < (σ + 1) ^ (σ * σ + σ) := by positivity
  have le_mul_pow_succ_of_div_le : c.factorial ≤ σ.factorial := Nat.factorial_le cN
  have integer_height_one_prime : ∀ j : Fin e ⊕ (Fin c → Fin e) × (Fin c → Fin N), analytic_comparison_of_trace c d j ≤ σ * σ + σ := Sum.forall.2 ⟨fun _ => (by omega : d ≤ _),
    fun _ => (Nat.mul_le_mul cN (by omega : d - 1 ≤ σ)).trans le_self_add⟩
  have v6 : ∀ x ≤ e + 1, ∀ y ≤ σ, x ^ y ≤ p := fun x a y b => hp ▸ (Nat.pow_le_pow_left a _).trans (Nat.pow_le_pow_right (by omega) b)
  have h_le_5573 : ∀ x ≤ e, card (MonomialPhaseOperator N x) ≤ p := fun x a => (scalar_tower_polynomial_comparison _ fun α h => monomial_exponent_le_degree ⟨α, h⟩).trans (v6 _ (by omega) _ (by rw [Fintype.card_fin]; omega))
  have h_loc_2371 : ∀ α ∈ F.support, ∀ v, α v ≤ d := fun α h v =>
    (Finset.single_le_sum (f := fun i => α (v.1, i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v.2)).trans_eq (differential_field_condition_11.mem_relation_monomials_iff.1 (exists_iterate_stable_prime_subset.multiadditive_extension h) v.1)
  have h_loc_5733 := (scalar_tower_polynomial_comparison _ h_loc_2371).trans v2
  have tez_100 : card (Fin N × Fin N) + card (Fin e) ≤ m := by
    have : N * N ≤ σ * σ := Nat.mul_le_mul (by omega) (by omega)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    omega
  have twm_100 : card (MonomialPhaseOperator N e) + card (Σ j : Fin e ⊕ (Fin c → Fin e) × (Fin c → Fin N), MonomialPhaseOperator N (e - analytic_comparison_of_trace c d j)) ≤ m := by
    rw [Fintype.card_sigma, hm]
    refine add_le_add ((h_le_5573 e le_rfl).trans le_add_self) ((Finset.sum_le_card_nsmul _ _ _ fun j _ => h_le_5573 _ (Nat.sub_le _ _)).trans (Nat.mul_le_mul_right p ?_))
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    exact add_le_add le_rfl (Nat.mul_le_mul (v6 _ (by omega) _ cN) (v6 _ (by omega) _ cN))
  obtain ⟨ε⟩ := Function.Embedding.nonempty_of_card_le (α := RelationTerm s N → Fin (d + 1)) (β := Fin e) (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; omega)
  obtain ⟨ζ, exists_injective_matrix_extension⟩ : ∃ ζ : Fin e → RelationTerm s N → Fin (d + 1), ζ.Surjective := ⟨_, Function.invFun_surjective ε.injective⟩
  obtain ⟨t, β, exi_122, derivation_pairing, ex⟩ := exists_valuation_adapted_coordinates (u := u) H1 (by omega) (by omega) (fun α h v => (h_loc_2371 α h v).trans (by omega)) sF
  obtain ⟨s1, s2⟩ := prod_pow_le_of_coordinate_bounds c ζ t ex (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have un : ∀ O : ValuationSubring K, O.valuation ((M * d.factorial : ℕ) : K) = 1 → O.valuation (M : K) = 1 ∧ (d.factorial : IsLocalRing.ResidueField O) ≠ 0 := fun O h => by
    have q : IsUnit ((M : O) * (d.factorial : O)) := (O.valuation_eq_one_iff _).2 (by simpa using h)
    exact ⟨by simpa using (O.valuation_eq_one_iff _).1 (isUnit_of_mul_isUnit_left q), by simpa using ((isUnit_of_mul_isUnit_right q).map (IsLocalRing.residue O)).ne_zero⟩
  have mu : ∀ (O : ValuationSubring K) (F₀ : matrix_coordinate_polynomial s N O), map O.subtype F₀ = F → matrix_polynomial_degree_bound d (map (IsLocalRing.residue O) F₀) := fun O F₀ q =>
    (support_map_subset _ _).trans ((support_map_of_injective F₀ O.subtype_injective).ge.trans (q ▸ exists_iterate_stable_prime_subset.multiadditive_extension :))
  have T1 : 1 ≤ ((2 * H) ^ u) ^ (24 * u ^ 4) := one_le_pow₀ (by linarith)
  have FreeGradedGenerators := Nat.mul_pos M0 d.factorial_pos
  obtain ⟨B₁, e1, r1⟩ := is_semisimple_ad_of_commuting m _ _ K (supported_monomial_degree_bound ζ F) _ _ tez_100 FreeGradedGenerators T1 (fun i j => (s1 i j).size exi_122 derivation_pairing) fun O h => by
    obtain ⟨F₀, q, -, I, n⟩ := go O (un O h).1
    rw [← q, (exists_map_of_embedding_families c ζ F₀ _).1]
    refine exists_common_exceptional_integer O _ ?_
    rw [← (exists_map_of_embedding_families c ζ F₀ _).1]
    refine finite_scale_reduction ζ transfer_invariant_valuation_predicate exists_injective_matrix_extension (un O h).2 (mu O F₀ q) (I := I) ?_
    rw [((o.matrix_action_on_polynomial s N O F₀).2.2.2.2.2.1 _ _).2.2.1]
    exact (RingHom.map_det _ _).symm.trans_ne (n.map (IsLocalRing.residue O)).ne_zero
  obtain ⟨B₂, e2, r2⟩ := is_semisimple_ad_of_commuting m _ _ K (exists_homogeneous_decomposition_2 (power_series_lift_of_generators c ζ F) (fun j => e - analytic_comparison_of_trace c d j) e) _ _ twm_100 FreeGradedGenerators T1 (fun i j => (s2 i j).size exi_122 derivation_pairing) fun O h => by
    obtain ⟨F₀, q, rk, -⟩ := go O (un O h).1
    rw [← q, (exists_map_of_embedding_families c ζ F₀ _).2]
    refine exists_common_exceptional_integer O _ ?_
    rw [← (exists_map_of_embedding_families c ζ F₀ _).2]
    have hm := hom c ζ o (mu O F₀ q)
    obtain ⟨⟨τ, -, hτ⟩, -⟩ := o.exists_ratio_generators s N d
    replace rk := (((o.gen N O _ _).2.2.2 _ (IsLocalRing.residue O)).2.2.1 c).1 rk
    rw [show eval_eq_zero_of_aeval_eq_zero_of_indep (IsLocalRing.residue O) (exists_ratio_generators d F₀) = exists_ratio_generators d (map (IsLocalRing.residue O) F₀) from funext fun β => MvPolynomial.ext _ _ fun α => by
      rw [eval_eq_zero_of_aeval_eq_zero_of_indep, hτ, coeff_map, coeff_map, hτ]] at rk
    exact exists_germ_transform _ _ fun α => (((o.gen N _ _ _).2.1 _ hm).2.2 _ (exists_common_pullback_ring _ N (by omega) _ _ _ _ (fun j => ⟨hm j, integer_height_one_prime j⟩) (lifted_generator_not_evaluable c ζ transfer_invariant_valuation_predicate exists_injective_matrix_extension (un O h).2 (mu O F₀ q) rk) e (by omega) _
      (isHomogeneous_monomial _ (local_congruence_of_intertwining.1 α.2))) e (isHomogeneous_monomial _ (local_congruence_of_intertwining.1 α.2))).imp fun _ x => ⟨fun j => (x.1 j).1, x.2⟩
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := smooth_exterior_expression (c := C') (Sum.elim (Sum.elim (fun α : F.support => F.coeff α) fun i : Fin (d + 1) => ((i : ℕ) : K))
    (Sum.elim (Function.uncurry B₁) (Function.uncurry B₂))) (by
      have x1 := Nat.mul_le_mul (le_add_self.trans tez_100) (le_self_add.trans tez_100)
      have deformed_anticommutator := Nat.mul_le_mul (le_add_self.trans twm_100) (le_self_add.trans twm_100)
      rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod (Sigma _), Fintype.card_fin (d + 1)]
      omega)
  refine ⟨e, by omega, y, ⟨fun α => or_iff_not_imp_left.2 fun q => mixed_anticommutator_eq_scaled_delta (.inl (.inl ⟨α, mem_support_iff.2 q⟩)), fun t q => ((ζ t q : ℕ) : K), fun r t => B₁ t r,
    fun t => ⟨fun q => .inr (mixed_anticommutator_eq_scaled_delta (.inl (.inr (ζ t q)))), fun r => .inr (mixed_anticommutator_eq_scaled_delta (.inr (.inl (t, r))))⟩, PolynomialValuation_3.weighted_evaluation_sum_delta.2 fun r r' => ?_, fun l => ⟨_, fun j => ⟨(exists_ring_realization_of_stabilizer _).totalDegree_le.trans
      (Nat.sub_le _ _), fun γ => (intermediate_field_of_polynomial_hypotheses _ γ).imp_right fun ⟨β, q⟩ => q ▸ mixed_anticommutator_eq_scaled_delta (.inr (.inr (⟨j, β⟩, _)))⟩, X_pow_eq_monomial.trans (exists_local_modular_solution _ _ (fun j => ⟨hom c ζ o exists_iterate_stable_prime_subset.multiadditive_extension j,
        Nat.sub_add_cancel ((integer_height_one_prime j).trans (by omega))⟩) e2 ⟨.single l e, local_congruence_of_intertwining.2 (Finsupp.degree_single _ _)⟩)⟩⟩, fun i => ?_⟩
  · simpa only [Matrix.mul_apply, Matrix.one_apply, supported_monomial_degree_bound, Matrix.of_apply, mul_comm, eq_comm] using congrFun (congrFun e1 r') r
  have D1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  generalize |(discr K : ℝ)| = D at r1 r2 D1 ⊢
  have extend_with_witnesses := one_le_mul_of_one_le_of_one_le H1 D1
  have G2 := one_le_mul_of_one_le_of_one_le T1 D1
  have assemble_complex_blocks := le_mul_of_one_le_right (zero_le_one.trans H1) D1
  have level_subgroup := le_mul_of_one_le_left (zero_le_one.trans D1) H1
  have R : 1 ≤ finrank ℚ K := finrank_pos
  have l1 : ((2 * H) ^ u) ^ (24 * u ^ 4) * D ≤ norm_sq_mul_pow_le_sum_of_squares (0 + (u * (24 * u ^ 4) + 1)) (finrank ℚ K) (H * D) := by
    refine le_trans ?_ (option_elim_comp_1.log_exp_condition 0 0 _ 0 _ _ 0 R extend_with_witnesses).2.2.2.2.1
    rw [norm_sq_mul_pow_le_sum_of_squares, pow_zero, pow_one, ← pow_mul, pow_succ (2 * (H * D))]
    exact mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) _) (by linarith) (by linarith) (by positivity)
  have exists_square_decomposition_of_quartic := (((option_elim_comp_1.log_exp_condition (g m) _ _ _ 0 _ _ R G2).2.2.1 le_rfl le_rfl l1).trans ((option_elim_comp_1.log_exp_condition (g m) _ _ _ 1 _ 0 R extend_with_witnesses).2.2.2.2.2.2.1 (one_mul _).ge).1).trans
    ((option_elim_comp_1.log_exp_condition _ C' _ _ 0 _ _ R extend_with_witnesses).2.2.1 (by omega) le_rfl le_rfl)
  have exi_119 := ((le_mul_of_one_le_right (zero_le_one.trans T1) D1).trans (option_elim_comp_1.log_exp_condition (g m) 0 _ 0 0 _ 0 R G2).1).trans exists_square_decomposition_of_quartic
  have exists_affine_fourth_power_repr := (auxiliary_quartic_bounds (u := u) (by omega) le_rfl le_rfl le_rfl).1
  have mul_le_small_rpow : ∀ j ≤ d, Pol_100 (norm_sq_mul_pow_le_sum_of_squares C' (finrank ℚ K) (H * D)) (j : K) ∧ uniform_polynomial_criterion (M * d.factorial) fun O : ValuationSubring K => (j : K) ∈ O := fun j h =>
    ⟨adjoint_translation_formula.mono ((WeightedIrreducibilityBounds.linear_differential_operator_identity t (by omega)).size exi_122 derivation_pairing) exi_119, fun O _ => natCast_mem O j⟩
  obtain q | ⟨(α | j) | x | x, q⟩ := y2 i
  · rw [q, ← Nat.cast_zero]
    exact mul_le_small_rpow 0 d.zero_le
  all_goals rw [← q]
  · exact ⟨adjoint_translation_formula.mono (sF α) (assemble_complex_blocks.trans (option_elim_comp_1.log_exp_condition C' 0 _ 0 0 _ 0 R extend_with_witnesses).1), fun O h => (go O (un O h).1).elim fun F₀ x =>
      Set.mem_of_eq_of_mem ((congrArg (·.coeff α.1) x.1).symm.trans (coeff_map _ _ _)) (F₀.coeff α.1).2⟩
  · exact mul_le_small_rpow j j.is_le
  · exact ⟨adjoint_translation_formula.mono (r1 _ _).1 exists_square_decomposition_of_quartic, (r1 _ _).2⟩
  · exact ⟨adjoint_translation_formula.mono (r2 _ _).1 exists_square_decomposition_of_quartic, (r2 _ _).2⟩
end ProjectiveVarieties_1.E
