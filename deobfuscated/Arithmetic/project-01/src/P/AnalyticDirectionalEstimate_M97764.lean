import P.InseparableResidueComparison_M45289
import P.IsIntegralOfPrimeLocalTests_M49583

set_option autoImplicit false

open MvPolynomial NumberField Module SmoothHypersurfaces_1 SmoothHypersurfaces_1.EffectiveForm_1

namespace ProjectiveVarieties_1.E
attribute [local irreducible] relation_monomials matrix_action_on_polynomial sum_relation_monomials

theorem ProjectiveHeightPolynomials.exists_polynomial_relations_of_integral (o : ReductionAndAtlasHypotheses) {s N n d a b : ℕ} {K : Type} [Field K] [CharZero K] {F : matrix_coordinate_polynomial s N K} (h : cone_transform_condition n d a b F) :
    ∃ G : Fin (s + 1) → is_polynomial_map N K, (∀ j, (G j).IsHomogeneous d) ∧ gen G = gen (exists_ratio_generators d F) ∧ cone_transform_condition n d a b (analytic_germ_comparison_1 G) ∧
      ∀ j α, (G j).coeff α = 0 ∨ ∃ γ ∈ F.support, (G j).coeff α = F.coeff γ := by
  obtain ⟨G₀, e₀, h₀⟩ := o.polynomial_continuity_7 s N n d a b K F h
  obtain ⟨⟨e, -, he⟩, tb⟩ := o.exists_ratio_generators s N d
  obtain ⟨G, g1, g2⟩ := ProjectiveHeightPolynomials.generic_point_degree_comparison (exists_ratio_generators d F) h.rank
  have hom : ∀ j, (G j).IsHomogeneous d := fun j => by
    rcases g1 j with z | ⟨β, z⟩
    · rw [z]
      exact isHomogeneous_zero _ _ _
    · rw [← z]
      exact (tb K F h.multiadditive_extension).1 β
  obtain ⟨α, hα⟩ := ne_zero_iff.1 h.ne
  have m : ∀ j, G₀ j ∈ Submodule.span K (Set.range G) := fun j => by
    have := (o.analytic_germ_comparison_1 s N d K G₀ fun j => ((h₀ _).1 (Submodule.subset_span ⟨j, rfl⟩)).2).2.2.2.1 α j
    rw [← e₀, Submodule.smul_mem_iff _ hα] at this
    exact Submodule.span_le.2 (Set.range_subset_iff.2 g2) this
  choose M hM using fun j => (Submodule.mem_span_range_iff_exists_fun K).1 (m j)
  have e1 := (o.analytic_germ_comparison_1 s N d K G hom).2.2.2.2.2.1 (Matrix.of M)
  rw [show (fun j => ∑ i, Matrix.of M j i • G i) = G₀ from funext hM, ← e₀] at e1
  have d0 : (Matrix.of M).det ≠ 0 := fun z => h.ne (by rw [e1, z, map_zero, zero_mul])
  refine ⟨G, hom, le_antisymm (Ideal.span_le.2 (Set.range_subset_iff.2 fun j => ?_))
    (Ideal.span_le.2 (Set.range_subset_iff.2 fun β => Submodule.span_subset_span K _ _ (g2 β))), ?_, fun j β => ?_⟩
  · rcases g1 j with z | z
    · rw [z]
      exact zero_mem _
    · exact Ideal.subset_span z
  · have := (((o.finite_field_condition_2 s N n d a b K F).1 h).2.1 (Units.mk0 _ (inv_ne_zero d0))).1
    rwa [Units.val_mk0, e1, ← mul_assoc, ← map_mul, inv_mul_cancel₀ d0, map_one, one_mul] at this
  · refine or_iff_not_imp_left.2 fun n0 => ?_
    rcases g1 j with z | ⟨γ, z⟩
    · exact (n0 (by rw [z]; rfl)).elim
    · rw [← z, he] at n0 ⊢
      exact ⟨_, mem_support_iff.2 n0, rfl⟩

theorem ProjectiveHeightPolynomials.ana_100 {s N d σ : ℕ} {K : Type} [Field K] {F : matrix_coordinate_polynomial s N K} (h : matrix_polynomial_degree_bound d F) (l : s + N + d ≤ σ) : F.support.card ≤ 2 ^ ((σ + 1) * σ) := by
  refine (Finset.card_le_card h).trans ?_
  unfold relation_monomials
  refine (Finset.card_filter_le _ _).trans ((ProjectiveHeightPolynomials.card _).trans (Nat.pow_le_pow_right two_pos ?_))
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← mul_add]
  exact Nat.mul_le_mul (by omega) (by omega)

theorem integral_bound_of_primitive_code : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → cone_transform_iff_weighted_fiber_estimates → has_primitive_code modular_divisibility_pair_condition → local_extension_condition_3 := by
  intro o e gi definable_of_prime_presentations
  obtain ⟨c, cc, hc⟩ := definable_of_prime_presentations (fun _ _ => 0) (Computable.const 0)
  have k := fun {f g : ℕ → ℕ} => (e.primitive_recursive f g).2
  have c1 : Computable fun σ => 2 ^ ((σ + 1) * σ) := (k (.const 2) (k Computable.succ .id).2.1).2.2.1
  have c2 : Computable fun σ => c (σ + 2 ^ ((σ + 1) * σ)) := cc.comp (k .id c1).1
  refine ⟨fun σ => c (σ + 2 ^ ((σ + 1) * σ)) * (2 ^ ((σ + 1) * σ) + 1) ^ c (σ + 2 ^ ((σ + 1) * σ)) + c (σ + 2 ^ ((σ + 1) * σ)) + 3,
    (k (k (k c2 (k (k c1 (.const 1)).1 c2).2.2.1).2.1 c2).1 (.const 3)).1, fun σ s N n d a b K _ _ F le _ ge φ H H1 hF => ?_⟩
  have T1 := ProjectiveHeightPolynomials.ana_100 ge.multiadditive_extension (σ := σ) (by omega)
  replace hc := hc (σ + 2 ^ ((σ + 1) * σ))
  beta_reduce
  generalize c (σ + 2 ^ ((σ + 1) * σ)) = c₁ at hc ⊢
  generalize 2 ^ ((σ + 1) * σ) = T at hc T1 ⊢
  obtain ⟨G₁, hom, adjoin_image_eq_top_of_base_change, exists_iterate_stable_prime_subset, co⟩ := ProjectiveHeightPolynomials.exists_polynomial_relations_of_integral o ge
  obtain ⟨x, hx⟩ : ∃ x : (RelationTerm s N →₀ ℕ) → 𝓞 K, ∀ α, algebraMap (𝓞 K) K (x α) = F.coeff α := ⟨fun α => ⟨_, (hF α).1⟩, fun _ => rfl⟩
  choose G hG using fun j => ProjectiveHeightPolynomials.lift (algebraMap (𝓞 K) K) (p := G₁ j) fun α => (co j α).elim (fun z => ⟨0, (map_zero _).trans z.symm⟩)
    fun ⟨γ, _, z⟩ => ⟨x γ, (hx γ).trans z.symm⟩
  have e1 : eval_eq_zero_of_aeval_eq_zero_of_indep (φ.comp (algebraMap (𝓞 K) K)) G = eval_eq_zero_of_aeval_eq_zero_of_indep φ G₁ := funext fun j => (map_map _ _ _).symm.trans (congrArg (map φ) (hG j))
  have hom' : ∀ j, (eval_eq_zero_of_aeval_eq_zero_of_indep φ G₁ j).IsHomogeneous d := fun j => (hom j).map φ
  have ap := (gi s N n d a b _ hom').1 (by
    rw [← (o.analytic_germ_comparison_1 s N d K G₁ hom).2.2.2.2.2.2.1 ℂ φ]
    exact ((o.finite_field_condition_2 s N n d a b K _).2 ℂ φ).2 exists_iterate_stable_prime_subset)
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ : ∃ y : Fin F.support.card → 𝓞 K, (∀ i, ∃ α, y i = x α) ∧ ∀ α ∈ F.support, ∃ i, y i = x α :=
    ⟨fun i => x (F.support.equivFin.symm i), fun i => ⟨_, rfl⟩, fun α m => ⟨F.support.equivFin ⟨α, m⟩, by simp only [Equiv.symm_apply_apply]⟩⟩
  have ev : ∀ (ι : K →+* ℂ) (P : MvPolynomial _ ℤ), aeval (fun i => ι (y i)) P = ι (aeval y P : 𝓞 K) := fun ι P =>
    comp_aeval_apply y (ι.comp (algebraMap (𝓞 K) K)).toIntAlgHom P |>.symm
  obtain ⟨l, lc, pt⟩ := hc ⟨s, N, n, d, a, b, 0, _, eval_eq_zero_of_aeval_eq_zero_of_indep φ G₁, fun i => φ (y i), 0⟩
    ⟨(by omega : s + N + n + d + a + b + 0 + F.support.card ≤ σ + T), fun j => (hom' j).totalDegree_le.trans (by omega)⟩
  have cf : ∀ j, GeneratedFunctionAlgebra (exists_uniform_residue_bound fun i => φ (y i)) d (eval_eq_zero_of_aeval_eq_zero_of_indep φ G₁ j) := fun j => ⟨(hom' j).totalDegree_le, fun α => by
    rw [eval_eq_zero_of_aeval_eq_zero_of_indep, coeff_map]
    rcases co j α with z | ⟨β, m, z⟩
    · exact .inl (by rw [z, map_zero])
    · obtain ⟨i, t⟩ := y2 β m
      exact .inr ⟨i, by rw [z, ← hx, ← t]⟩⟩
  have scaled_matrix_product_expansion : polynomial_map_bounds_at n a b l (eval_eq_zero_of_aeval_eq_zero_of_indep φ G₁) fun i => φ (y i) := pt (fun e _ => ap e) cf
  obtain ⟨u, u0, ⟨P, auxiliary_coordinate_polynomial, rfl⟩, ⟨e', -, γ, trace_mul_nilpotent_eq_zero⟩, pc⟩ := scaled_matrix_product_expansion
  obtain ⟨α, hα⟩ := ne_zero_iff.1 ge.ne
  obtain ⟨-, tez_100, twm_100⟩ := (e.polynomial_family_condition_14 _ P c₁).2.2 (((e.polynomial_family_condition_14 _ P l).2.2 auxiliary_coordinate_polynomial).1 c₁ lc)
  have hy : ∀ (ι : K →+* ℂ) β, ‖ι (x β)‖ ≤ H := fun ι β => (congrArg (fun w => ‖ι w‖) (hx β)).trans_le ((hF β).2 ι)
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  obtain ⟨D, padic_field_derivation, D1, z, hz⟩ := ProjectiveHeightPolynomials.isi_100 (x := aeval y P * x α) (B := norm_sq_mul_pow_le_sum_of_squares (c₁ * (T + 1) ^ c₁ + (0 + (c₁ + 1)) + 1) (finrank ℚ K) H)
    (mul_ne_zero (fun z => u0 ((ev φ P).trans (by rw [z]; exact map_zero (φ.comp (algebraMap (𝓞 K) K))))) fun z => hα (by rw [← hx, z, map_zero])) fun ι => by
      have a0 : ∀ i, ‖ι (y i)‖ ≤ H := fun i => (mixed_anticommutator_eq_scaled_delta i).elim fun β t => by rw [t]; exact hy ι β
      have a1 := ProjectiveHeightPolynomials.eigenvalue_valuation_eq_of_integral_left_mul (z := fun i => ι (y i)) (m := c₁ * (T + 1) ^ c₁) H1 a0 tez_100 (twm_100.trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ ((Fintype.card_fin _).trans_le T1)) _)))
      have evr_100 := e.log_exp_condition 0 0 _ 0 (c₁ + 1) H H r1 H1
      have blm_100 := e.log_exp_condition (c₁ * (T + 1) ^ c₁) (0 + (c₁ + 1)) _ 0 (c₁ * (T + 1) ^ c₁) H H r1 H1
      have H0 := zero_le_one.trans H1
      rw [ev] at a1
      refine ((congrArg norm (map_mul (ι.comp (algebraMap (𝓞 K) K)) _ _)).trans (norm_mul _ _)).trans_le
        ((mul_le_mul a1 (hy ι α) (norm_nonneg _) ((norm_nonneg _).trans a1)).trans (le_trans ?_ blm_100.2.2.2.1))
      rw [mul_assoc, ← pow_succ]
      exact mul_le_mul blm_100.2.1 ((pow_le_pow_left₀ H0 evr_100.1 _).trans evr_100.2.2.2.2.1) (pow_nonneg H0 _) (H0.trans blm_100.1)
  have hD : (D : K) = algebraMap (𝓞 K) K (aeval y P) * F.coeff α * algebraMap (𝓞 K) K z := by rw [← hx, ← map_mul, ← map_mul, ← hz, map_natCast]
  rw [← e1] at trace_mul_nilpotent_eq_zero pc
  refine ⟨D, l, e', G, γ, _, padic_field_derivation, D1.trans ((e.log_exp_condition _ 0 _ 0 0 H H r1 H1).2.2.2.2.2.1.trans_eq (congrArg (norm_sq_mul_pow_le_sum_of_squares · _ H) (by omega))), (ap 0).1.2,
    fun j => .of_map (FaithfulSMul.algebraMap_injective (𝓞 K) K) (by rw [hG]; exact hom j), (congrArg gen (funext hG)).trans adjoin_image_eq_top_of_base_change, ⟨α, hα, ?_⟩,
    ?_, trace_mul_nilpotent_eq_zero, pc⟩
  · rw [hD, mul_right_comm, mul_div_cancel_right₀ _ hα, ← map_mul]
    exact RingOfIntegers.isIntegral_coe _
  · rintro t ⟨Q, -, q⟩
    refine ⟨x α * z * aeval y Q, ?_⟩
    have q' := (ev φ Q).symm.trans (q.trans (congrArg (· * t) (ev φ P)))
    change φ (algebraMap (𝓞 K) K _) = _
    rw [← map_natCast φ, hD]
    simp only [map_mul, hx]
    linear_combination (φ (F.coeff α) * φ (algebraMap (𝓞 K) K z)) * q'

end ProjectiveVarieties_1.E
