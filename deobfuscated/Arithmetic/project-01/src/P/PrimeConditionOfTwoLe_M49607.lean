import P.IntegralThetaFamily_M09421
import P.MemAdjointIffLatticePair_M02552
import P.PowMulMemOfSpanMulLe_M15561
import P.UltrametricThetaTorsionCriterion_M07700
import P.ExistsBoundedConjugateCocharacter_M03077
import P.WeightedSumOnCountFibre_M19919
import P.SpecializationComparison_M72377
import P.ExistsSmulEqOfNeZero_M17088
import P.ExistsAlgebraicLiftEx_M23316
import P.MemRangeOfFixedByAut_M50096

namespace NumberFieldEmbeddings_1

open Eff_100 ComplexArithmetic.K is_dependent_over_set

variable {g k r : ℕ} {Γ : Subgroup (RingAut ℂ)}

theorem exists_preimage_of_fixed_by_automorphisms {p : ℕ} [Fact p.Prime] (ι : Alg_100 →+* PadicAlgCl p) {e : Alg_100 →+* ℂ} (L : Equ_100)
    [NumberField L] {x : ℂ} (h : ∀ (σ : RingAut ℂ) (s : compatible_group_actions L), (∀ z, σ (e z) = e (s.1 z)) → padic_automorphism_condition ι 1 s.1 → σ x = x) :
    ∃ y, e y = x ∧ ∃ w : L, ‖ι y‖ = ‖ι w‖ := by
  obtain ⟨n, y, hy⟩ := mem_range_of_fixed_by_aut_1 1 e.fieldRange fun σ o => h σ 1 (fun z => o _ ⟨z, rfl⟩) fun z _ => by simp
  rw [one_pow, pow_one] at hy
  have := DualLieFrames.T.countable_algebraic_numbers_1
  refine ⟨y, hy, int_106.Int_102.base_intermediate_field L p ι y fun s hs => e.injective ?_⟩
  obtain ⟨σ, hσ⟩ := exists_action_comp_embedding e (e.comp s.1.toRingHom)
  exact (hσ y).symm.trans (hy ▸ h σ s hσ hs)

theorem ComplexTorusAction.torus_norm_fixed_of_torsion_fixed (X : ComplexTorusAction g k Γ) {σ : Γ} {m : ℕ} (m₀ : m ≠ 0)
    (fix : ∀ y, (2 * (2 ^ 2 * k ^ 2 * m) ^ 2) • y = 0 → X.action σ y = y) {a b : auxiliary_index_type (Fin g)} (ha : m • a ∈ NondegenerateAdjointRepresentation _)
    (hb : m • b ∈ NondegenerateAdjointRepresentation _) : σ.1 (EvenAutomorphicFunctionConditions X.Ω (chain_of_injective_reindexing a) / EvenAutomorphicFunctionConditions X.Ω (chain_of_injective_reindexing b)) = EvenAutomorphicFunctionConditions X.Ω (chain_of_injective_reindexing a) / EvenAutomorphicFunctionConditions X.Ω (chain_of_injective_reindexing b) := by
  have k₀ := X.ne_zero
  have n₀ : 2 ^ 2 * k ^ 2 * m ≠ 0 := by positivity
  have dual : subgroup_level_condition X.lattice 2 0 := fun _ _ => ⟨0, by simp [auxiliary_polynomial_substitution_1]⟩
  obtain ⟨d, d₀, hd⟩ := even_torsion_translate_relation (X := X) (σ := σ) two_ne_zero even_two fun y hy => fix y (by
    rw [mul_pow _ m, ← mul_assoc, mul_comm, mul_smul, hy, smul_zero])
  have value {a : auxiliary_index_type (Fin g)} (ha : m • a ∈ NondegenerateAdjointRepresentation _) : σ.1 (EvenAutomorphicFunctionConditions X.Ω (chain_of_injective_reindexing a)) = d * EvenAutomorphicFunctionConditions X.Ω (chain_of_injective_reindexing a) := by
    obtain ⟨c, rfl⟩ := PlaneCurveParametrizationData.exists_smul_eq_of_ne_zero two_ne_zero a
    have mem : (2 ^ 2 * k ^ 2 * m) • c ∈ X.lattice := smul_mem_of_dvd_1 (m := k * (m * 2))
      (by simpa only [mul_smul] using X.exponent _ ha) ⟨2 * k, by ring⟩
    simpa [exists_torsion_scalar_translate, trdeg_of_independent_coordinate_polynomials, sym, indexing_zero, AdjointGeneratingTriple.ex_zero_2, reindex_nsmul_1, -nsmul_eq_mul] using action_apply_reindexed (a' := c)
      ((theta_function_space _ _ _).smul_mem d (period_condition_torsion_translate even_two dual)) (hd 0 dual) n₀ mem (fix _ (by
        rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, sq, mul_left_comm, mul_smul,
          nsmul_inv_smul (mul_ne_zero two_ne_zero n₀)]))
  rw [map_div₀, value ha, value hb, mul_div_mul_left _ _ d₀]

private theorem fixed_of_coprime_torsion_factors {C : Type} [AddCommGroup C] {u : AddMonoid.End C} {A : ℕ} (A₀ : A ≠ 0)
    (h₁ : ∀ y, A • y = 0 → u y = y) (h₂ : ∀ (j : ℕ) y, r ^ j • y = 0 → u y = y) (j : ℕ) (y : C)
    (h : (A * r ^ j) • y = 0) : u y = y := by
  obtain ⟨i, c, hc, d, hd⟩ := DualLieFrames.T.UnivariateReduction.weighted_sum_on_count_fibre (r := r) A A₀
  obtain ⟨s, t, one⟩ := Nat.isCoprime_iff_coprime.2 (hc.pow_right (i + j))
  have split : y = s • c • y + t • r ^ (i + j) • y := by
    rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, one, one_smul]
  rw [split, map_add, map_zsmul, map_zsmul, h₂ (i + j) (c • y) (by
    rw [smul_smul, show r ^ (i + j) * c = d * (A * r ^ j) by
      rw [pow_add]; linear_combination r ^ j * hd, mul_smul, h, smul_zero]), h₁ _ (by
    rw [smul_smul, show A * r ^ (i + j) = r ^ i * (A * r ^ j) by ring, mul_smul, h, smul_zero])]

theorem prime_condition_of_two_le (hr : 2 ≤ r) : geometric_rank_reduction r := fun K _ e g k X p _ ι nd derivation_of_leibniz_1 cont => by
  have k₀ := X.ne_zero
  have r₀ : r ≠ 0 := by omega
  obtain ⟨a₀, c₀⟩ := not_forall.1 (mt (eq_zero_of_vanishes_on_chain X.exi_130 X.exi_130.integral_of_derivation_valuation_bounds) fun z =>
    torsion_translate_ne_zero X.exi_130 one_ne_zero 0 (funext fun a => by simp [exists_torsion_scalar_translate, trdeg_of_independent_coordinate_polynomials, z]))
  obtain ⟨m, m₀, hm⟩ := exists_nonzero_multiple_mem a₀
  have key (N : ℕ) (N₀ : N ≠ 0) : ∃ (L : Equ_100) (_ : NumberField L), ∀ a j, (N * r ^ j) • a ∈ NondegenerateAdjointRepresentation _ →
      ∃ y, e y = EvenAutomorphicFunctionConditions X.Ω (chain_of_injective_reindexing a) / EvenAutomorphicFunctionConditions X.Ω (chain_of_injective_reindexing a₀) ∧ ∃ w : L, ‖ι y‖ = ‖ι w‖ := by
    have A₀ : 2 * (2 ^ 2 * k ^ 2 * (m * N)) ^ 2 ≠ 0 := by positivity
    obtain ⟨S, fix⟩ := cont _ A₀
    have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (S : Set Alg_100)) := IntermediateField.finiteDimensional_adjoin
      fun x _ => ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
    have : NumberField (K ⊔ .adjoin ℚ S : Equ_100) := ⟨⟩
    refine ⟨_, this, fun a j ha => exists_preimage_of_fixed_by_automorphisms ι _ fun σ s h f => X.torus_norm_fixed_of_torsion_fixed (m := m * (N * r ^ j))
      (σ := ⟨σ, Set.forall_mem_image.2 fun z hz => by rw [h, s.2 z (le_sup_left (a := K) hz)]⟩) (by positivity)
      (fun y hy => fixed_of_coprime_torsion_factors A₀ (fix _ fun z hz => ?_) (derivation_of_leibniz_1 _ _ h f) (2 * j) y
        ((congrArg (· • y) (by ring)).trans hy))
      (smul_mem_of_dvd_1 ha (dvd_mul_left _ _)) (smul_mem_of_dvd_1 hm (dvd_mul_right _ _))⟩
    rw [h, s.2 z (le_sup_right (a := K) (IntermediateField.subset_adjoin _ _ hz))]
  choose θ hθ using fun a => show ∃ y, e y = EvenAutomorphicFunctionConditions X.Ω (chain_of_injective_reindexing a) / EvenAutomorphicFunctionConditions X.Ω (chain_of_injective_reindexing a₀) by
    obtain ⟨N, N₀, hN⟩ := exists_nonzero_multiple_mem a
    obtain ⟨L, -, h⟩ := key N N₀
    exact (h a 0 (by rwa [pow_zero, mul_one])).imp fun _ => And.left
  have value (a) : EvenAutomorphicFunctionConditions X.Ω (chain_of_injective_reindexing a) = EvenAutomorphicFunctionConditions X.Ω (chain_of_injective_reindexing a₀) * e (θ a) := by rw [hθ, mul_div_cancel₀ _ c₀]
  obtain ⟨E, hE⟩ := finite_place_sum.K.exists_algebraic_lift_ex e
  have affine_map_intertwines : EvenThetaCharacter r (fun t => ι (E t)) fun a => ι (θ a) :=
    EvenThetaCharacter.matrix_bound_of_split_map e.injective ι c₀ (by simpa only [hE, ← value] using automorphic_norm_of_orbit_approximation X.exi_130 r₀)
  obtain ⟨a₁, z₁, top⟩ := affine_map_intertwines.ultrametric_theta_torsion_criterion hr (PlaneCurveParametrizationData.padic_norm_nat_eq_one nd) (polynomial_subspace_of_embedding X.exi_130 hr e value ι) fun N N₀ => by
    obtain ⟨L, _, h⟩ := key N N₀
    refine (IntegralPolynomials_4.scaled_ball_mean_le_integral ι L).imp fun ρ hρ => ⟨hρ.1, fun a j ha => or_iff_not_imp_left.2 fun z => ?_⟩
    obtain ⟨y, hy, w, hw⟩ := h a j ha
    obtain rfl : y = θ a := e.injective (hy.trans (hθ a).symm)
    exact hw ▸ hρ.2 w fun o => z (by simpa [o] using hw)
  have pos := norm_pos_iff.2 z₁
  have ratio (a) : (EvenAutomorphicFunctionConditions X.Ω (chain_of_injective_reindexing a₁))⁻¹ * EvenAutomorphicFunctionConditions X.Ω (chain_of_injective_reindexing a) = e (θ a / θ a₁) := by
    rw [value a, value a₁, inv_mul_eq_div, mul_div_mul_left _ _ c₀, map_div₀]
  refine ⟨(EvenAutomorphicFunctionConditions X.Ω (chain_of_injective_reindexing a₁))⁻¹, ⟨(r : Alg_100)⁻¹, mem_finite_place_subring_iff.2 (by simp [PlaneCurveParametrizationData.padic_norm_nat_eq_one nd]), by simp⟩,
    fun t => ⟨E t, mem_finite_place_subring_iff.2 (MultivariatePolynomialMaps.norm_theta_character affine_map_intertwines t).le, hE t⟩, fun a => ⟨one_ne_zero, fun b => ⟨_, mem_finite_place_subring_iff.2 ?_,
      ((div_one _).trans (ratio _)).symm⟩, ?_⟩⟩
  · rw [map_div₀, norm_div]
    exact div_le_one_of_le₀ (top _).1 pos.le
  obtain ⟨b, hb, eq⟩ := (top a).2
  obtain ⟨c, hc⟩ := PolynomialSystems.exists_relation_mod_adjoint r₀ hb
  have := congrArg norm (affine_map_intertwines.eve_101 (a + exists_coordinate_slice_degree_lt_three c) _ hc)
  rw [add_add_sub_cancel, norm_mul, MultivariatePolynomialMaps.norm_theta_character affine_map_intertwines, one_mul, eq] at this
  have one : ‖ι (θ (a + exists_coordinate_slice_degree_lt_three c) / θ a₁)‖ = 1 := by rw [map_div₀, norm_div, ← this, div_self pos.ne']
  refine ⟨c, fun z => ?_, (θ (a + exists_coordinate_slice_degree_lt_three c) / θ a₁)⁻¹, mem_finite_place_subring_iff.2 ?_, by simp only [ratio, map_inv₀, one_div]⟩
  · simp [(map_eq_zero e).1 ((ratio _).symm.trans z)] at one
  · rw [map_inv₀, norm_inv, one, inv_one]

end NumberFieldEmbeddings_1
