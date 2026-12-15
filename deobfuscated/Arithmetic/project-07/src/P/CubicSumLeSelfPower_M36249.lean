module
public import P.DedekindIntegralityCondition_M09629
import P.DerivationMvPolynomialAeval_M25989
import P.ExistsExpandOfLinearCoeffZero_M69170
import P.MapAevalSimpleGenerator_M36901
import P.ResidueConstantUnique_M72050

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open Polynomial IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

open w_arith.tower_pairing_criterion w_arith.tower_pairing_criterion.pullback_asymptotic_bound in
private theorem minpoly_bound_of_degree_le {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K]
    {G : F[X][X]} {t y : K} {n : ℕ} (hC : IsCurveFunctionField F K) (hM : Corollaries_1.Curves_1.IntegralProjectiveFamily G t y)
    (exists_weighted_homogeneous_monic_relation : DegreeLe_1 G n) : prime_matrix_condition_of_siegel_geometry F K ≤ n * (2 * n ^ 2 + 1) := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have ht : Transcendental F t := hM.transcendental
  have : FiniteDimensional F⟮t⟯ K := finite_dimensional_adjoin_coordinates_2 hM
  have : Algebra.IsSeparable F⟮t⟯ K := Algebra.IsSeparable.of_integral _ _
  have hK : RegularFunctionField F K := regular_function_field_of_projective_family hC hM
  have exc_101 : t ≠ 0 := fun h ↦ ht (h ▸ isAlgebraic_zero)
  have h_inj_30 := transcendental_iff_injective.1 ht
  have hne_106 : G ≠ 0 := ne_zero_of_natDegree_gt hM.natDegree_pos
  have h_ne_zero_311 : G.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hne_106
  have hmem : ∀ p : F[X], aeval t p ∈ F⟮t⟯ := fun p ↦
    IntermediateField.algebra_adjoin_le_adjoin F _
      (Polynomial.aeval_mem_adjoin_singleton F (x := t) (p := p))
  have h_ne_zero_767 : aeval t G.leadingCoeff ≠ 0 := fun h ↦ h_ne_zero_311 (h_inj_30 (h.trans (map_zero _).symm))
  set z := aeval t G.leadingCoeff * y with hz
  have hzint : IsIntegral (Algebra.adjoin F ({t} : Set K)) z := leading_coeff_mul_root_integral ht G hM.root
  have hgen : IntermediateField.adjoin F⟮t⟯ ({z} : Set K) = ⊤ :=
    adjoin_mul_eq_top (hmem _) h_ne_zero_767 (adjoin_eq_top_of_projective_family hM)
  set δ := aeval z (derivative (minpoly F⟮t⟯ z)) with hδ
  have prime_bound_le : δ ≠ 0 :=
    (Algebra.IsSeparable.isSeparable F⟮t⟯ z).aeval_derivative_ne_zero (minpoly.aeval F⟮t⟯ z)
  have h_le_5837 : (minpoly F⟮t⟯ z).natDegree = G.natDegree := by
    rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral z), hgen,
      IntermediateField.finrank_top', hM.natDegree_eq]
  obtain ⟨lt, h_lt_299, hlt⟩ := exists_ltwo_coordinate hK ht
  have h_loc_22650 : ∀ w ∈ Corollaries_1.Curves_1.joint_arithmetic_bounds F K, δ ^ 2 * lt w ∈ valuation_neighborhood_1 F K t :=
    fun w hw O hO h_mem_1748 ↦ differential_integral_generator ht hzint hgen lt h_lt_299 hw hO h_mem_1748
  have hu : Transcendental F t⁻¹ := fun h ↦ ht (by simpa using h.inv)
  have heq : F⟮t⁻¹⟯ = F⟮t⟯ := le_antisymm
    (IntermediateField.adjoin_simple_le_iff.2
      (inv_mem (IntermediateField.mem_adjoin_simple_self F t)))
    (IntermediateField.adjoin_simple_le_iff.2
      (by simpa using inv_mem (IntermediateField.mem_adjoin_simple_self F t⁻¹)))
  have : FiniteDimensional F⟮t⁻¹⟯ K := by rw [heq]; infer_instance
  obtain ⟨root_system_element, h_arg_7593, -⟩ := exists_ltwo_coordinate hK hu
  have h_loc_9617 : root_system_element (KaehlerDifferential.D F K t) = -t ^ 2 := by
    have h0 : (0 : Ω[K⁄F]) =
        t • KaehlerDifferential.D F K t⁻¹ + t⁻¹ • KaehlerDifferential.D F K t := by
      rw [← Derivation.leibniz, mul_inv_cancel₀ exc_101, Derivation.map_one_eq_zero]
    have h1 := congrArg root_system_element h0
    rw [map_zero, map_add, map_smul, map_smul, h_arg_7593, smul_eq_mul, smul_eq_mul] at h1
    have h2 : t⁻¹ * root_system_element (KaehlerDifferential.D F K t) = -t := by linear_combination -h1
    calc root_system_element (KaehlerDifferential.D F K t)
        = t * (t⁻¹ * root_system_element (KaehlerDifferential.D F K t)) := by field_simp
      _ = -t ^ 2 := by rw [h2]; ring
  have hlu : ∀ w, root_system_element w = -t ^ 2 * lt w := by
    intro w
    conv_lhs => rw [hlt w]
    rw [map_smul, h_loc_9617, smul_eq_mul, mul_comm]
  have h_loc_12276 : IntermediateField.AdjoinSimple.gen F t ≠ 0 := fun h ↦
    exc_101 (by simpa using congrArg ((↑) : F⟮t⟯ → K) h)
  set c : F⟮t⟯ := (IntermediateField.AdjoinSimple.gen F t ^ n)⁻¹ with hc
  have h_le_8713 : (c : K) = (t ^ n)⁻¹ := by simp [c]
  have hc0 : c ≠ 0 := inv_ne_zero (pow_ne_zero _ h_loc_12276)
  set θ := c • z with hθ
  have h_loc_3681 : θ = (t ^ n)⁻¹ * z := by rw [hθ, Algebra.smul_def, ← h_le_8713]; rfl
  have h_loc_4791 : IsIntegral (Algebra.adjoin F ({t⁻¹} : Set K)) θ := by
    have h := leading_coeff_mul_root_integral hu (reflect_bivariate_coeffs n G)
      (by rw [eval_reflected_coeffs_inv exc_101 exists_weighted_homogeneous_monic_relation.2, hM.root, zero_div])
    rw [leading_coeff_reflected_coeffs hne_106,
      aeval_inv_reflect (p := G.leadingCoeff) exc_101 (exists_weighted_homogeneous_monic_relation.2 G.natDegree)] at h
    rw [h_loc_3681, hz]
    convert h using 1
    field_simp
  have h_loc_16042 : IntermediateField.adjoin F⟮t⟯ ({θ} : Set K) = ⊤ := by
    rw [h_loc_3681]
    exact adjoin_mul_eq_top (inv_mem (pow_mem (IntermediateField.mem_adjoin_simple_self F t) n))
      (inv_ne_zero (pow_ne_zero _ exc_101)) hgen
  set δ' := aeval θ (derivative (minpoly F⟮t⟯ θ)) with prime_measure_eq_3
  have hrel : δ = (t ^ n) ^ (G.natDegree - 1) * δ' := by
    have h1 : minpoly F⟮t⟯ θ = (minpoly F⟮t⟯ z).scaleRoots c :=
      IsIntegrallyClosed.minpoly_smul hc0 (Algebra.IsIntegral.isIntegral z)
    have h2 := smul_aeval_derivative_scale_roots (minpoly F⟮t⟯ z) c z
    rw [← h1, h_le_5837] at h2
    simp only [Algebra.smul_def, map_pow] at h2
    change (c : K) * δ' = (c : K) ^ G.natDegree * δ at h2
    rw [h_le_8713] at h2
    obtain ⟨e, he⟩ : ∃ e, G.natDegree = e + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos hM.natDegree_pos).symm⟩
    rw [he, pow_succ] at h2
    rw [he, Nat.add_sub_cancel]
    have hT : t ^ n ≠ 0 := pow_ne_zero _ exc_101
    have h3 : δ' = ((t ^ n)⁻¹) ^ e * δ := mul_left_cancel₀ (inv_ne_zero hT) (by rw [h2]; ring)
    rw [h3, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hT, one_pow, one_mul]
  set M := 2 * n ^ 2 with hM2
  have hinf : ∀ w ∈ Corollaries_1.Curves_1.joint_arithmetic_bounds F K, δ ^ 2 * lt w * (t ^ M)⁻¹ ∈ valuation_parameter_set F K t := by
    intro w hw O hO h_mem_1748
    have h_loc_13940 : t⁻¹ ∈ O := (O.mem_or_inv_mem t).resolve_left h_mem_1748
    have h := integral_generator_extension hu heq h_loc_4791 h_loc_16042 root_system_element h_arg_7593 hw hO h_loc_13940
    have hle : 2 * n * (G.natDegree - 1) ≤ M := by
      calc 2 * n * (G.natDegree - 1) ≤ 2 * n * n := Nat.mul_le_mul_left _ (by have := exists_weighted_homogeneous_monic_relation.1; omega)
        _ = M := by rw [hM2]; ring
    obtain ⟨j, hj⟩ : ∃ j, 2 * n * (G.natDegree - 1) + j = M + 2 :=
      ⟨M + 2 - 2 * n * (G.natDegree - 1), by omega⟩
    have ten_101 : t ^ M * t ^ 2 = ((t ^ n) ^ (G.natDegree - 1)) ^ 2 * t ^ j := by
      rw [← pow_add, ← hj, pow_add, ← pow_mul, ← pow_mul]
      congr 2
      ring
    have hinv : ((t ^ n) ^ (G.natDegree - 1)) ^ 2 * (t ^ M)⁻¹ = t ^ 2 * (t ^ j)⁻¹ := by
      calc ((t ^ n) ^ (G.natDegree - 1)) ^ 2 * (t ^ M)⁻¹
          = ((t ^ n) ^ (G.natDegree - 1)) ^ 2 * t ^ j * (t ^ j)⁻¹ * (t ^ M)⁻¹ := by field_simp
        _ = t ^ M * t ^ 2 * (t ^ j)⁻¹ * (t ^ M)⁻¹ := by rw [ten_101]
        _ = t ^ 2 * (t ^ j)⁻¹ := by field_simp
    have key : δ ^ 2 * lt w * (t ^ M)⁻¹ = δ' ^ 2 * root_system_element w * -(t⁻¹ ^ j) := by
      rw [hlu, hrel, inv_pow]
      calc ((t ^ n) ^ (G.natDegree - 1) * δ') ^ 2 * lt w * (t ^ M)⁻¹
          = δ' ^ 2 * lt w * (((t ^ n) ^ (G.natDegree - 1)) ^ 2 * (t ^ M)⁻¹) := by ring
        _ = δ' ^ 2 * (-t ^ 2 * lt w) * -(t ^ j)⁻¹ := by rw [hinv]; ring
    rw [key]
    exact mul_mem h (neg_mem (pow_mem h_loc_13940 j))
  obtain ⟨m₁, e, he1, intertwine_transformed_operator, h_loc_4200⟩ := intermediate_valuation_holds F K hK t ht
  obtain ⟨m₂, f, hf1, hf2, h_loc_17662⟩ := valuation_extension_holds_2 F K hK t ht
  have hm₁ : Module.finrank F⟮t⟯ K = m₁ := by
    rw [Module.finrank_eq_card_basis (Module.Basis.mk he1 intertwine_transformed_operator.ge), Fintype.card_fin]
  have hm₂ : Module.finrank F⟮t⟯ K = m₂ := by
    rw [Module.finrank_eq_card_basis (Module.Basis.mk hf1 hf2.ge), Fintype.card_fin]
  obtain rfl : m₂ = m₁ := hm₂.symm.trans hm₁
  obtain ⟨ω, d, h_loc_10644⟩ := exists_adapted_basis_holds series_determinant_degree_bound_holds F K hK t ht m₂ e f he1 intertwine_transformed_operator h_loc_4200 hf1 hf2 h_loc_17662
  obtain ⟨ω', d', l₀, hnb⟩ := valuation_restriction_condition_holds_4 valuation_compatibility_holds F K hK t ht m₂ ω d h_loc_10644
  let b : Module.Basis (Fin m₂) F⟮t⟯ K := Module.Basis.mk hnb.indep hnb.span.ge
  have hb : ∀ l, b l = ω' l := fun l ↦ Module.Basis.mk_apply _ _ _
  have hd' : ∀ l, 0 ≤ d' l := fun l ↦ by
    by_cases h : l = l₀
    · rw [h, hnb.zero]
    · exact (hnb.pos l h).le
  set g := IntermediateField.AdjoinSimple.gen F t with hg
  have h_loc_8429 : (g : K) = t := IntermediateField.AdjoinSimple.coe_gen F t
  have hcoe : ∀ q : F[X], ((aeval g q : F⟮t⟯) : K) = aeval t q := fun q ↦ by
    rw [← IntermediateField.algebraMap_apply, ← aeval_algebraMap_apply,
      IntermediateField.algebraMap_apply, h_loc_8429]
  have h_loc_18213 : ∀ x ∈ valuation_neighborhood_1 F K t, x * (t ^ M)⁻¹ ∈ valuation_parameter_set F K t →
      ∀ l, ∃ q ∈ Polynomial.degreeLT F (M + 1), aeval g q = b.repr x l := by
    intro x hx hx' l
    obtain ⟨p, hp⟩ := (hnb.fin x).1 hx
    obtain ⟨a, b', analytic_polynomial_condition_of_special_linear, hab, h_loc_22637⟩ := (hnb.inf _).1 hx'
    have h_lt_49 : ∀ l, t ^ (-d' l) = (t ^ (d' l).toNat)⁻¹ := fun l ↦ by
      rw [zpow_neg, ← zpow_natCast, Int.toNat_of_nonneg (hd' l)]
    simp only [h_lt_49] at h_loc_22637
    have h_loc_10914 : b.repr x l = aeval g (p l) := by
      have : x = ∑ l, aeval g (p l) • b l := by
        rw [hp]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [hb, Algebra.smul_def, IntermediateField.algebraMap_apply, hcoe]
      rw [this, b.repr_sum_self]
    have hsum : ∑ l, (aeval g (p l) * (g ^ M)⁻¹ - aeval g (a l) / aeval g (b' l) * (g ^ (d' l).toNat)⁻¹) •
        ω' l = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [sub_eq_zero]
      have e1 : ∑ l, (aeval g (p l) * (g ^ M)⁻¹) • ω' l = x * (t ^ M)⁻¹ := by
        rw [hp, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Algebra.smul_def, IntermediateField.algebraMap_apply]
        push_cast
        rw [hcoe, h_loc_8429]
        ring
      have e2 : ∑ l, (aeval g (a l) / aeval g (b' l) * (g ^ (d' l).toNat)⁻¹) • ω' l =
          x * (t ^ M)⁻¹ := by
        rw [h_loc_22637]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Algebra.smul_def, IntermediateField.algebraMap_apply]
        push_cast
        rw [hcoe, hcoe, h_loc_8429]
        ring
      rw [e1, e2]
    have co_mul_vec_eq_map_of_real_mul_vec := congrArg ((↑) : F⟮t⟯ → K) (Fintype.linearIndependent_iff.1 hnb.indep _ hsum l)
    push_cast at co_mul_vec_eq_map_of_real_mul_vec
    rw [hcoe, hcoe, hcoe, h_loc_8429] at co_mul_vec_eq_map_of_real_mul_vec
    have hbt : aeval t (b' l) ≠ 0 := fun h ↦ analytic_polynomial_condition_of_special_linear l (h_inj_30 (h.trans (map_zero _).symm))
    have exists_mvpolynomial_of_bivariate : p l * b' l * X ^ (d' l).toNat = a l * X ^ M := by
      apply h_inj_30
      simp only [map_mul, map_pow, aeval_X]
      field_simp at co_mul_vec_eq_map_of_real_mul_vec
      linear_combination co_mul_vec_eq_map_of_real_mul_vec
    suffices hle : (p l).natDegree ≤ M from ⟨p l, Polynomial.mem_degreeLT.2 ((degree_le_natDegree).trans_lt
      (by exact_mod_cast Nat.lt_succ_of_le hle)), h_loc_10914.symm⟩
    by_cases hp0 : p l = 0
    · rw [hp0, natDegree_zero]; exact Nat.zero_le _
    have ha0 : a l ≠ 0 := by
      rintro h
      rw [h, zero_mul] at exists_mvpolynomial_of_bivariate
      exact mul_ne_zero (mul_ne_zero hp0 (analytic_polynomial_condition_of_special_linear l)) (pow_ne_zero _ X_ne_zero) exists_mvpolynomial_of_bivariate
    have h1 := congrArg natDegree exists_mvpolynomial_of_bivariate
    rw [natDegree_mul (mul_ne_zero hp0 (analytic_polynomial_condition_of_special_linear l)) (pow_ne_zero _ X_ne_zero), natDegree_mul hp0 (analytic_polynomial_condition_of_special_linear l),
      natDegree_mul ha0 (pow_ne_zero _ X_ne_zero), natDegree_X_pow, natDegree_X_pow] at h1
    have := hab l
    omega
  have : Module.Finite F (Polynomial.degreeLT F (M + 1)) :=
    Module.Finite.equiv (Polynomial.degreeLTEquiv F (M + 1)).symm
  let V : Submodule F (Fin m₂ → F⟮t⟯) := LinearMap.range (LinearMap.pi fun l : Fin m₂ ↦
    ((aeval g).toLinearMap.comp (Polynomial.degreeLT F (M + 1)).subtype).comp (LinearMap.proj l))
  have h_finite_29 : Module.finrank F V ≤ m₂ * (M + 1) := by
    refine (LinearMap.finrank_range_le _).trans_eq ?_
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      (Polynomial.degreeLTEquiv F (M + 1)).finrank_eq, Module.finrank_fin_fun]
  let Ψ : Ω[K⁄F] →ₗ[F] (Fin m₂ → F⟮t⟯) :=
    { toFun := fun w l ↦ b.repr (δ ^ 2 * lt w) l
      map_add' := fun w w' ↦ by funext l; simp [mul_add]
      map_smul' := fun r w ↦ by
        funext l
        simp only [LinearMap.map_smul_of_tower, RingHom.id_apply, Pi.smul_apply, mul_smul_comm]
        rw [← algebraMap_smul (A := F⟮t⟯) r (δ ^ 2 * lt w), map_smul, Finsupp.smul_apply,
          algebraMap_smul] }
  have hΨ : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have h1 : b.repr (δ ^ 2 * lt w) = 0 := Finsupp.ext fun l ↦ congrFun hw l
    rw [LinearEquiv.map_eq_zero_iff, mul_eq_zero] at h1
    rw [hlt w, h1.resolve_left (pow_ne_zero _ prime_bound_le), zero_smul]
  have hrange : ∀ w ∈ Corollaries_1.Curves_1.joint_arithmetic_bounds F K, Ψ w ∈ V := by
    intro w hw
    choose q hq hq' using h_loc_18213 _ (h_loc_22650 w hw) (hinf w hw)
    exact ⟨fun l ↦ ⟨q l, hq l⟩, funext fun l ↦ hq' l⟩
  let Φ : Corollaries_1.Curves_1.joint_arithmetic_bounds F K →ₗ[F] V :=
    (Ψ.domRestrict _).codRestrict V fun w ↦ hrange w w.2
  have hΦ : Function.Injective Φ := fun w w' h ↦ Subtype.ext (hΨ (congrArg Subtype.val h))
  calc Corollaries_1.Curves_1.prime_matrix_condition_of_siegel_geometry F K = Module.finrank F (Corollaries_1.Curves_1.joint_arithmetic_bounds F K) := rfl
    _ ≤ Module.finrank F V := LinearMap.finrank_le_finrank_of_injective hΦ
    _ ≤ m₂ * (M + 1) := h_finite_29
    _ ≤ n * (2 * n ^ 2 + 1) := by
      refine Nat.mul_le_mul_right _ ?_
      rw [← hm₁, ← hM.natDegree_eq]
      exact exists_weighted_homogeneous_monic_relation.1

private theorem cubic_sum_le_self_power (n : ℕ) : n * (2 * n ^ 2 + 1) ≤ (n + 2) ^ (n + 2) := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> norm_num
  · calc n * (2 * n ^ 2 + 1) ≤ (n + 2) ^ 4 := by
          nlinarith [Nat.zero_le (n ^ 4), Nat.zero_le (n ^ 3)]
      _ ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem log_parameter_lower_bound {G G' : ℕ → ℕ} (hL : w_arith.V.EffectiveForm_1.Lift G G') (n : ℕ) :
    n ^ 2 * (2 * n - 1) ≤ G' n ∧ n * (2 * n ^ 2 + 1) ≤ G' n := by
  have local_valuation_transfer_of_variable_family : id ≤ G := fun x =>
    calc x ≤ x + 2 := Nat.le_add_right x 2
      _ ≤ (x + 2) ^ (x + 2) := Nat.le_self_pow (by omega) _
      _ ≤ G x := hL.1.2 x
  have hG : n * (2 * n ^ 2 + 1) ≤ G' n :=
    calc n * (2 * n ^ 2 + 1) ≤ (n + 2) ^ (n + 2) := cubic_sum_le_self_power n
      _ ≤ G n := hL.1.2 n
      _ ≤ G^[98] (G n) := Function.id_le_iterate_of_id_le local_valuation_transfer_of_variable_family 98 (G n)
      _ = G^[99] n := (Function.iterate_succ_apply G 98 n).symm
      _ ≤ G' n := hL.2 n
  refine ⟨le_trans ?_ hG, hG⟩
  calc n ^ 2 * (2 * n - 1) ≤ n ^ 2 * (2 * n) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = n * (2 * n ^ 2) := by ring
    _ ≤ n * (2 * n ^ 2 + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)

theorem adjoin_intermediate_field_condition : relative_extension_condition := by
  intro _ G G' hL k K _ _ _ _ P t y n hC hM hD
  obtain ⟨h_loc_13305, hgen⟩ := log_parameter_lower_bound hL n
  refine ⟨fun hP => ?_, (minpoly_bound_of_degree_le hC hM hD).trans hgen⟩
  calc {p : k × k | P.evalEval p.1 p.2 = 0}.encard
      ≤ ({p : k × k | P.evalEval p.1 p.2 = 0 ∧ (derivative P).evalEval p.1 p.2 ≠ 0} ∪
          {p : k × k | P.evalEval p.1 p.2 = 0 ∧ (derivative P).evalEval p.1 p.2 = 0}).encard := by
        refine Set.encard_le_encard fun p hp => ?_
        by_cases h : (derivative P).evalEval p.1 p.2 = 0
        · exact Or.inr ⟨hp, h⟩
        · exact Or.inl ⟨hp, h⟩
    _ ≤ _ := Set.encard_union_le _ _
    _ ≤ (poi_100 k K).encard + ((n ^ 2 * (2 * n - 1) : ℕ) : ℕ∞) :=
        add_le_add
          (w_arith.tower_pairing_criterion.polynomial_root_condition.primitive_curve_critical_points
            w_arith.tower_pairing_criterion.plane_curve_place_lifting_holds hC hM hP)
          (by push_cast; exact w_arith.tower_pairing_criterion.critical_point_bound_holds k K P t y n hM hD hP)
    _ ≤ _ := add_le_add le_rfl (Nat.cast_le.2 h_loc_13305)

end Corollaries_1.Curves_1
