import P.DirectionalDerivativeLinearCombination_M74400
import P.IntegralSubsetMonomialsMatrixTransform_M83930
import P.DerivationMvPolynomialAeval_M95116
import P.MapPartialDerivativeRelation_M15128
import P.LogarithmicExpressionLe_M11404
import P.BoundedOfVariableOrConstant_M61971
import P.ExistsAlgClosedValuationExtension_M58325
import P.EffectiveFormBoundMono_M13607

noncomputable section

namespace w_arith.ExtensionMatrices

open AbcStatement_1 NumberField Height MvPolynomial Module Matrix w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.Variants_1.residue_model_polynomial_vector_condition
open w_arith.Variants_1.residue_model_polynomial_vector_condition.Field.SiegelGeneratorStep
open w_arith.V.EffectiveHeightBounds.Moc_101.height_discriminant_specialization_criterion (coeff_auxiliary_monomial bounded_auxiliary_monomial_coeff aeval_coefficient_monomial monomial_action_formula polynomial_bounded_mono_2)
open w_arith.V.EffectiveHeightBounds.Moc_101.number_field_polynomial_log_condition (polynomial_size_bounds_mono_2 algebraic_size_derivation_bound sized_family_estimate alg_111)
open Fintype (card)

theorem number_field_intermediate_field_criterion_4 : number_field_extension_condition_94 := by
  classical
  intro h_loc_17611 h_loc_3018 h_loc_4299 G G' hL sz eigenvalue_valuation_eq_of_integral_left_mul h_ne_zero_976 hLE h_loc_6647 h_le_1198 X g J ι F _ _ _ x α hX hι hd hx0 hα
  have hG : Num_100 G := hL.1
  obtain ⟨hXs, -, g', hg', h_loc_11949, h_loc_9104⟩ := id hX
  have blo_104 : (G' g' : ℝ) ≤ J := h_loc_11949.1
  have eva_108 : ¬ Exceptional_1 (G' g) (X.z.val ∘ X.y) := fun h => h_loc_9104 (Or.inl h)
  have hle_126 : ∀ k g₀, k ≤ 96 → g ≤ g₀ → g₀ ≤ G^[k] g → X.Wro_100 G g₀ J := fun k g₀ hk h1 h2 =>
    h_loc_17611 G G' X g g₀ k J hG h1 h2 (fun b _ => (hG.iterate_le_size_add_mul (by omega) le_rfl).trans (hL.2 b)) hX
  have h0 : g ≤ G^[0] g := le_rfl
  have level_ne_one : G g ≤ G^[1] g := hG.apply_le_iterate_succ h0
  have exc_100 : G (G g) ≤ G^[2] g := hG.apply_le_iterate_succ level_ne_one
  have h_loc_12444 : G (G (G g)) ≤ G^[3] g := hG.apply_le_iterate_succ exc_100
  have h_lt_43 : G (G (G (G g))) ≤ G^[4] g := hG.apply_le_iterate_succ h_loc_12444
  have h_le_7478 : ∀ b, b ≤ G b := fun b => (hG.weight_lt_of_boundary_bound b).le
  have h2g : 2 * g + 2 ≤ G g := by
    have h := hG.2 g
    have h' : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have continuous_matrix_eq := h_le_7478 (G g)
  have differential_eq := h_le_7478 (G (G g))
  obtain ⟨A, h_mem_1290, h_loc_17789, h_loc_5482⟩ := h_loc_3018 X g hXs
  set Y : AnalyticLocalSection := A.exists_chart_for_parameter_fiber
  have log_height_le_of_size_bound : ∀ e f, Alg_102 e Y.y f ↔ Alg_102 e X.y f := fun e f => by
    simpa using (h_loc_5482 X.K id e).2 f
  have h_iff_58 : ∀ e, Exceptional_1 e (X.z.val ∘ Y.y) ↔ Exceptional_1 e (X.z.val ∘ X.y) := fun e => (h_loc_5482 ℚ X.z.val e).1
  have hms : X.m + X.s ≤ 2 * g := by
    have h := h_mem_1290.card_le
    change _ + _ + _ + (X.m + X.s) ≤ 2 * g at h
    omega
  have h_le_6899 : ∀ e, 2 * g ≤ e → Y.Pol_100 e := fun e he => polynomial_size_bounds_mono_2 h_mem_1290 he
  let f : ι → MvPolynomial (Y.ι ⊕ Unit) ℤ := fun l => coeff_auxiliary_monomial (finrank ℚ F + 1) fun k => Sum.inr (α l k)
  have exists_weighted_homogeneous_monic_relation : ∀ l, (minpoly ℚ (x l)).natDegree < finrank ℚ F + 1 := fun l =>
    (minpoly.natDegree_le (x l)).trans_lt (by omega)
  have hfx : ∀ l (t : F), aeval (Sum.elim (fun k => ((X.z.val (Y.w k) : ℚ) : F)) fun _ => t) (f l) =
        Polynomial.aeval t (minpoly ℚ (x l)) ∧
      aeval (Sum.elim (fun k => ((X.z.val (Y.w k) : ℚ) : F)) fun _ => t) (pderiv (.inr ()) (f l)) =
        Polynomial.aeval t (Polynomial.derivative (minpoly ℚ (x l))) := fun l t =>
    aeval_coefficient_monomial (minpoly ℚ (x l)) (finrank ℚ F + 1) (exists_weighted_homogeneous_monic_relation l) (fun k => Sum.inr (α l k)) _ (fun k => by
      change ((X.z.val (X.w (α l k)) : ℚ) : F) = _
      rw [hα]) t
  have hsep : ∀ l (t : F), Polynomial.aeval t (minpoly ℚ (x l)) = 0 →
      Polynomial.aeval t (Polynomial.derivative (minpoly ℚ (x l))) ≠ 0 := fun l t h =>
    Polynomial.Separable.aeval_derivative_ne_zero (Algebra.IsSeparable.isSeparable ℚ (x l)) h
  obtain ⟨K₁, _, _, _, 𝒯, x', z, over_object, hD, hx', com_102, hgen⟩ := h_ne_zero_976 Y (G g) ι F x f (h_le_6899 _ (by omega))
    (fun l => polynomial_bounded_mono_2 (by omega) (bounded_auxiliary_monomial_coeff _ _))
    (fun l => ⟨(hfx l (x l)).1.trans (minpoly.aeval ℚ (x l)), by
      rw [(hfx l (x l)).2]
      exact hsep l _ (minpoly.aeval ℚ (x l))⟩) (by omega)
  have h_le_8356 : ∀ e, G g ≤ e → e ≤ G^[97] g → point_complexity_bound e (algebraMap Y.K K₁ ∘ Y.y) z := fun e h1 h2 =>
    (hgen e h1).resolve_left fun h =>
      eva_108 (AlgebraicComputation.exceptional_mono_1 ((h_iff_58 _).1 h) (hL.le (hG.apply_le_iterate_succ h2) (by norm_num)))
  have h_loc_9687 : AlgebraicIndependent ℚ (algebraMap Y.K K₁ ∘ Y.y) :=
    h_mem_1290.indep.map' (f := (algebraMap Y.K K₁).toRatAlgHom) (algebraMap Y.K K₁).injective
  let E₁ : FinitelyIndexedField := ⟨K₁, Fin 0 ⊕ Fin (X.m + X.s), algebraMap Y.K K₁ ∘ Y.y, h_loc_9687⟩
  have h_loc_8429 : point_complexity_bound (G^[4] g) E₁.y z :=
    h_le_8356 _ (hG.up level_ne_one (by norm_num)) (hG.iterate_le_size_add_mul (by norm_num) le_rfl)
  have h_loc_12987 : ∀ p e, e ≤ G^[4] g → Alg_102 e E₁.y p → p ∈ z.A := fun p e he hp =>
    h_loc_8429 p (alg_111 hp he)
  have hxA : ∀ l, x' l ∈ z.A := fun l => h_loc_12987 _ _ (hG.up exc_100 (by norm_num)) (hx' l).1
  have h_le_6348 : point_complexity_bound (G^[7] g) X.y X.z :=
    ((eigenvalue_valuation_eq_of_integral_left_mul X (G^[7] g) J).1 (hle_126 7 _ (by norm_num) (hG.le_iterate_of_growth 7 g) le_rfl)).2.2.2
  have h_mem_2435 : ∀ p e, e ≤ G^[7] g → Alg_102 e Y.y p → p ∈ X.z.A := fun p e he hp =>
    h_le_6348 p (alg_111 ((log_height_le_of_size_bound e p).1 hp) he)
  have h_loc_7484 : ∀ j, Alg_102 (G g) Y.y (Y.w j) := fun j => alg_111 (h_mem_1290.size.2.1 j) (by omega)
  have h_mem_2486 : ∀ b j, Y.D b (Y.w j) ∈ X.z.A := fun b j =>
    h_mem_2435 _ _ (hG.up h_loc_12444 (by norm_num)) (algebraic_size_derivation_bound sz hG (h_le_6899 _ (by omega)) b (h_loc_7484 j))
  obtain ⟨Φ, N, lie_103, h_le_6503, h_loc_15553, h_loc_3015, parabolic_lie_automorphism_exp_of_nilpotent_ad⟩ := hLE Y (G (G g)) K₁ 𝒯 (h_le_6899 _ (by omega)) over_object
  have h_le_8090 : N ≤ G^[3] g := h_le_6503.trans h_loc_12444
  have h_le_8323 : Φ.card ≤ G^[3] g := h_loc_15553.1.trans h_loc_12444
  have h_loc_4600 : ∀ φ : Φ, Alg_102 (G^[3] g) X.y φ := fun φ =>
    alg_111 ((log_height_le_of_size_bound _ _).1 (h_loc_15553.2 φ φ.2)) h_loc_12444
  have h_loc_11534 : ∀ φ : Φ, (φ : X.K) ∈ X.z.A := fun φ =>
    h_le_6348 φ (alg_111 (h_loc_4600 φ) (hG.iterate_le_size_add_mul (by norm_num) le_rfl))
  have h_loc_19147 : ∀ (φ : Φ) a, Y.D a φ / φ ∈ X.z.A := fun φ a =>
    h_mem_2435 _ _ (hG.iterate_le_iterate_add_1 4 h_loc_12444) (sized_family_estimate sz hG (h_le_6899 _ (by omega)) a (h_loc_15553.2 φ φ.2))
  have h_le_2285 : X.ArithmeticScaleConditions (G^[3] g) (G (G^[3] g)) J :=
    AlgebraicComputation.AnalyticLocalSection.iterated_growth_comparison X h_loc_17611 eigenvalue_valuation_eq_of_integral_left_mul hG (hG.le_iterate_of_growth 3 g) le_rfl
      (fun b _ => (hG.iterate_le_size_add_mul (by norm_num) le_rfl).trans (hL.2 b)) hX
  have hfq : ∀ φ : Φ, X.z.val φ ≠ 0 := fun φ => ((eigenvalue_valuation_eq_of_integral_left_mul X (G^[3] g) J).2 h_le_2285 φ (h_loc_4600 φ)).1 (h_loc_3015 φ φ.2)
  set E : Finset Nat.Primes := (Finset.range (N + 1)).subtype Nat.Prime
  obtain ⟨e, dif_105, h_loc_23654⟩ := h_loc_6647 X A E Φ (G^[3] g) J (hle_126 3 _ (by norm_num) (hG.le_iterate_of_growth 3 g) le_rfl)
    ⟨h_le_8323, fun φ hφ => h_loc_4600 ⟨φ, hφ⟩⟩ h_loc_3015
  have hv1 : ∀ φ : Φ, z.val (algebraMap Y.K K₁ φ) = ((X.z.val φ : ℚ) : F) := fun φ => (com_102 _ (h_loc_11534 φ)).2
  have polynomial_span_condition_holds : ∀ (φ : Φ) a, z.val (𝒯.D a (algebraMap Y.K K₁ φ) / algebraMap Y.K K₁ φ) =
      ((X.row A.aev_100 φ a : ℚ) : F) := by
    intro φ a
    rw [hD, ← map_div₀]
    exact (com_102 _ (h_loc_19147 φ a)).2
  have h_loc_12948 : ∀ l, weighted_order_bound.Moc_101.weighted_moment_condition N (x l) (fun a => z.val (𝒯.D a (x' l) / x' l))
      (fun φ : Φ => ((X.z.val φ : ℚ) : F)) fun φ a => ((X.row A.aev_100 φ a : ℚ) : F) := fun l => by
    have h := parabolic_lie_automorphism_exp_of_nilpotent_ad F z (h_le_8356 _ (continuous_matrix_eq.trans differential_eq) (hG.up h_loc_12444 (by norm_num))) (x' l) (hx' l).1
    rw [(hx' l).2] at h
    simpa only [hv1, polynomial_span_condition_holds] using h
  have h_loc_18716 := h_loc_4299 F ι Φ (Fin (X.m + X.s)) N E (paired_integrals_eq_diagonal E + J / (G^[3] g + 1)) x
    (fun l a => z.val (𝒯.D a (x' l) / x' l)) (fun φ : Φ => X.z.val φ) (fun φ : Φ => X.row A.aev_100 φ) e
    lie_103 hx0 hfq (fun q hq => Finset.mem_subtype.2 (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd lie_103 hq))))
    h_loc_23654 h_loc_12948
  haveI := 𝒯.is_algebraic_of_is_integral_adjoin
  haveI : FaithfulSMul Y.K K₁ :=
    (faithfulSMul_iff_algebraMap_injective Y.K K₁).2 (algebraMap Y.K K₁).injective
  have h_loc_8834 : IsTranscendenceBasis ℚ Y.y := by
    refine (isTranscendenceBasis_equiv' ((Equiv.emptySum (Fin 0) (Fin (X.m + X.s))).trans finSumFinEquiv.symm)
      ?_).2 h_loc_17789
    funext i
    rcases i with k | b
    · exact k.elim0
    · rfl
  have h_loc_11805 : IsTranscendenceBasis ℚ E₁.y := h_loc_8834.algebraMap_comp
  let D' : E₁.τ → Derivation ℚ E₁.K E₁.K := Sum.elim (fun k => k.elim0) 𝒯.D
  have h_loc_16134 : ∀ i j, D' i (E₁.y j) = if i = j then 1 else 0 := by
    rintro (i | a) (j | b)
    · exact i.elim0
    · exact i.elim0
    · exact j.elim0
    · have h := 𝒯.dual a b
      rw [over_object.2] at h
      simpa [D', E₁, AnalyticLocalSection.y] using h
  have h_le_3059 : card E₁.τ ≤ G (G g) := by
    change card (Fin 0 ⊕ Fin (X.m + X.s)) ≤ _
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  obtain ⟨exh_100, htan, hlo_136⟩ := h_le_1198 E₁ (G (G g)) ι F x' D' z h_loc_11805 h_loc_16134
    ⟨h_le_3059, by omega, fun l => (hx' l).1⟩ (h_le_8356 _ (continuous_matrix_eq.trans differential_eq) (hG.up h_loc_12444 (by norm_num)))
  have hzx : z.val ∘ x' = x := funext fun l => (hx' l).2
  rw [hzx] at htan hlo_136
  have h_mem_470 : ∀ b l, 𝒯.D b (x' l) ∈ z.A := by
    intro b l
    have hint : ∀ m : ℤ, m.natAbs ≤ 2 ^ G (G g) → Alg_102 (G (G (G g))) E₁.y (m : K₁) := fun m hm =>
      (sz.1 E₁ (G (G g)) (x' l) (x' l) (hx' l).1 (hx' l).1).2.2.2.2.2 m hm
    have extended_function_family : E₁.Inv_100 (G (G (G g))) fun i => 𝒯.D b (E₁.y i) := by
      refine ⟨h_le_3059.trans differential_eq, h_le_3059.trans differential_eq, fun i => ?_⟩
      show Alg_102 _ E₁.y (𝒯.D b (E₁.y i))
      have h := h_loc_16134 (.inr b) i
      change 𝒯.D b (E₁.y i) = _ at h
      rw [h]
      split_ifs
      · exact_mod_cast hint 1 (by simp [Nat.one_le_two_pow])
      · exact_mod_cast hint 0 (by simp)
    exact h_loc_12987 _ _ h_lt_43 (sz.2.2.2.2.2.2.2.1 E₁ _ (𝒯.D b) (x' l) extended_function_family (alg_111 (hx' l).1 differential_eq))
  have hrel : ∀ b l l'', minpoly ℚ (x l'') = minpoly ℚ (x l) →
      ∑ j, aeval (Sum.elim (fun j => ((X.z.val (Y.w j) : ℚ) : F)) fun _ => x l'') (pderiv (.inl j) (f l)) *
          ((X.z.val (Y.D b (Y.w j)) : ℚ) : F) +
        aeval (Sum.elim (fun j => ((X.z.val (Y.w j) : ℚ) : F)) fun _ => x l'') (pderiv (.inr ()) (f l)) *
          z.val (𝒯.D b (x' l'')) = 0 := by
    intro b l l'' stable_subspace_of_commuting_span
    set valuation_bound_weighted_family : Y.ι ⊕ Unit → F := Sum.elim (fun j => ((X.z.val (Y.w j) : ℚ) : F)) fun _ => x l''
    let t₁ : Y.ι ⊕ Unit → K₁ := Sum.elim (fun j => algebraMap Y.K K₁ (Y.w j)) fun _ => x' l''
    have ht₁ : ∀ i, t₁ i ∈ z.A ∧ z.val (t₁ i) = valuation_bound_weighted_family i := by
      rintro (j | u)
      · exact com_102 _ (Y.mem.2.1 j)
      · exact ⟨hxA l'', (hx' l'').2⟩
    have polynomial_criterion_of_level_bounds : ∀ i, Alg_102 (G (G g)) E₁.y (t₁ i) := by
      rintro (j | u)
      · exact subfield_condition.alg_108 (algebraMap Y.K K₁) (alg_111 (h_loc_7484 j) (h_le_7478 _))
      · exact (hx' l'').1
    have hP : Alg_102 (G (G (G g))) E₁.y (aeval t₁ (f l)) :=
      (sz.2.1 E₁ (G (G g)) (Y.ι ⊕ Unit)).1 t₁ _ polynomial_criterion_of_level_bounds
        ⟨f l, 1, polynomial_bounded_mono_2 (by omega) (bounded_auxiliary_monomial_coeff _ _), subfield_condition.bounded_of_variable_or_constant _, by simp, by simp⟩
    have hPi := (sz.1 E₁ _ _ _ hP hP).2.2.2.1
    have height_cons_one_le_sum := PolynomialExpansion_3.specialize_mv_polynomial z t₁ valuation_bound_weighted_family ht₁ (f l)
    have house_zero_2 : aeval t₁ (f l) = 0 :=
      monomial_action_formula z height_cons_one_le_sum.1 (h_loc_12987 _ _ h_lt_43 hPi) (by
        rw [height_cons_one_le_sum.2, (hfx l (x l'')).1, ← stable_subspace_of_commuting_span]
        exact minpoly.aeval ℚ (x l''))
    have has_deriv_at_radial_eval := subfield_condition.derivation_mv_polynomial_aeval (𝒯.D b) t₁ (f l)
    rw [house_zero_2, map_zero] at has_deriv_at_radial_eval
    have h_le_1245 : ∀ i, 𝒯.D b (t₁ i) ∈ z.A ∧ z.val (𝒯.D b (t₁ i)) =
        Sum.elim (fun j => ((X.z.val (Y.D b (Y.w j)) : ℚ) : F)) (fun _ => z.val (𝒯.D b (x' l''))) i := by
      rintro (j | u)
      · change 𝒯.D b (algebraMap Y.K K₁ (Y.w j)) ∈ z.A ∧ z.val (𝒯.D b (algebraMap Y.K K₁ (Y.w j))) = _
        rw [hD]
        exact com_102 _ (h_mem_2486 b j)
      · exact ⟨h_mem_470 b l'', rfl⟩
    have h0 : z.val (∑ i, aeval t₁ (pderiv i (f l)) * 𝒯.D b (t₁ i)) =
        ∑ i, z.val (aeval t₁ (pderiv i (f l))) * z.val (𝒯.D b (t₁ i)) :=
      subfield_condition.valuation_sum_mul z _ _ (fun i => (PolynomialExpansion_3.specialize_mv_polynomial z t₁ valuation_bound_weighted_family ht₁ _).1) fun i => (h_le_1245 i).1
    rw [← has_deriv_at_radial_eval, EffectiveHeightBounds.Moc_101.height_discriminant_specialization_criterion.place_val_zero] at h0
    simp only [fun i => (PolynomialExpansion_3.specialize_mv_polynomial z t₁ valuation_bound_weighted_family ht₁ (pderiv i (f l))).2, fun i => (h_le_1245 i).2,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique, PUnit.default_eq_unit] at h0
    linear_combination -h0
  have wed_100 : ∀ (φ : F →+* F) l l', φ (x l) = x l' → ∀ b, φ (z.val (𝒯.D b (x' l))) = z.val (𝒯.D b (x' l')) := by
    intro φ l l' h b
    have stable_subspace_of_commuting_span : minpoly ℚ (x l') = minpoly ℚ (x l) := by
      rw [← h]
      exact minpoly.algHom_eq φ.toRatAlgHom φ.injective (x l)
    refine subfield_condition.map_partial_derivative_relation φ (f l) (fun j => X.z.val (Y.w j)) (fun j => X.z.val (Y.D b (Y.w j))) h
      (hrel b l l rfl) (hrel b l l' stable_subspace_of_commuting_span) ?_
    rw [(hfx l (x l')).2]
    exact hsep l _ (by rw [← stable_subspace_of_commuting_span]; exact minpoly.aeval ℚ (x l'))
  have hℓ : ∀ l b, x l * z.val (𝒯.D b (x' l) / x' l) = z.val (𝒯.D b (x' l)) := by
    intro l b
    have h := exh_100 (.inr b) l
    change z.val (𝒯.D b (x' l) / x' l) = z.val (𝒯.D b (x' l)) / z.val (x' l) at h
    rw [h, (hx' l).2]
    field_simp [hx0 l]
  have hu : (fun a l => (N : F) * ∑ b, (e a b : F) * (x l * z.val (𝒯.D b (x' l) / x' l))) =
      fun a l => ∑ b, (((N : ℚ) * e a b : ℚ) : F) * z.val (𝒯.D b (x' l)) := by
    funext a l
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hℓ]
    push_cast
    ring
  have h_le_3517 : projective_point_field_condition (paired_integrals_eq_diagonal E + J / (G^[3] g + 1) + 2 * N + card Φ) x
      fun a l => ∑ b, (((N : ℚ) * e a b : ℚ) : F) * z.val (𝒯.D b (x' l)) := by
    rw [← hu]
    exact h_loc_18716
  have hM : (Matrix.of fun a b => (((N : ℚ) * e a b : ℚ) : F)).det ≠ 0 := by
    have h : (Matrix.of fun a b => (((N : ℚ) * e a b : ℚ) : F)) = (Rat.castHom F).mapMatrix ((N : ℚ) • e) := by
      ext a b
      simp
    rw [h, ← RingHom.map_det, Matrix.det_smul]
    simp [dif_105, lie_103.ne']
  have h_le_2433 : card Φ ≤ G^[3] g := by rw [Fintype.card_coe]; exact h_le_8323
  have log_height_nat_cast_le_finrank_mul := subfield_condition.quadratic_size_le_lift hL hg' h_le_8090 h_le_2433
  have hA : ((g + 1) * (g + 2) : ℝ) * ((N + 1) * N + 2 * N + card Φ) ≤ J := by
    have h : (((g + 1) * (g + 2) * ((N + 1) * N + 2 * N + card Φ) : ℕ) : ℝ) ≤ G' g' := by exact_mod_cast log_height_nat_cast_le_finrank_mul
    push_cast at h
    linarith
  have h_loc_2028 := subfield_condition.add_fraction_le_fraction (J := J) (A := (N + 1) * N + 2 * N + card Φ) (g₂ := G^[3] g)
    (by have := hG.add_le_iterate_succ_of_le_iterate_2 3 g; omega) (by positivity) hA
  have h_loc_18941 : paired_integrals_eq_diagonal E ≤ (N + 1) * N := subfield_condition.logarithmic_expression_le N
  refine ⟨X.m + X.s, hL.le (i := 1) (by simp only [Function.iterate_one]; omega) (by norm_num),
    fun a l => ∑ b, (((N : ℚ) * e a b : ℚ) : F) * z.val (𝒯.D b (x' l)), fun a => ?_, ?_, ?_, ?_⟩
  · exact subfield_condition.coordinate_pair_condition_linear_combination _ fun b => subfield_condition.coordinate_pair_condition_antitone (htan (.inr b)) (by omega)
  · have h := subfield_condition.integral_subset_monomials_matrix_transform (g := g) (e := G' g) (Matrix.of fun a b => (((N : ℚ) * e a b : ℚ) : F)) hM hlo_136
      (by omega) (hL.le h_loc_12444 (by norm_num))
    simpa only [Matrix.of_apply, D', Sum.elim_inr] using h
  · exact subfield_condition.polynomial_condition_of_equivariant_combinations (fun a b => (N : ℚ) * e a b) wed_100
  · exact subfield_condition.projective_point_field_condition_mono_1 h_le_3517 (by linarith)

end w_arith.ExtensionMatrices
