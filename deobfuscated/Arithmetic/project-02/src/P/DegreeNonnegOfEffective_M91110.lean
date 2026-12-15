import P.ValuationEqExpNegOrder_M32220
import P.ExistsRationalShiftDiagonal_M83051

namespace w_arith.IntermediateFieldIndependence_2

open scoped Classical TensorProduct

namespace ValuationSubspace

variable {k F k' F' : Type} [Field k] [Field F] [Field k'] [Field F'] [Algebra k F]
  [Algebra k' F'] [Algebra F F']

private noncomputable def unique_place_extension
    (h : ∀ P : Place_1 k F, ∃! P' : Place_1 k' F', P'.R.comap (algebraMap F F') = P.R)
    (P : Place_1 k F) : Place_1 k' F' :=
  (h P).exists.choose

variable (h : ∀ P : Place_1 k F, ∃! P' : Place_1 k' F', P'.R.comap (algebraMap F F') = P.R)

private theorem extended_place_comap (P : Place_1 k F) :
    (unique_place_extension h P).R.comap (algebraMap F F') = P.R :=
  (h P).exists.choose_spec

private theorem place_eq_of_comap {P : Place_1 k F} {P' : Place_1 k' F'}
    (hP : P'.R.comap (algebraMap F F') = P.R) : P' = unique_place_extension h P :=
  (h P).unique hP (extended_place_comap h P)

private theorem place_map_injective [IsCurveFunctionField k F] : Function.Injective (unique_place_extension h) := by
  intro P Q hPQ
  apply Place_1.function_ext
  rw [← extended_place_comap h P, ← extended_place_comap h Q, hPQ]

private noncomputable def map_cartier_divisor (E : CartierDivisor k F) : CartierDivisor k' F' :=
  E.mapDomain (unique_place_extension h)

private theorem map_cartier_divisor_apply [IsCurveFunctionField k F] (E : CartierDivisor k F) (P : Place_1 k F) :
    map_cartier_divisor h E (unique_place_extension h P) = E P :=
  Finsupp.mapDomain_apply_of_injective (place_map_injective h) E P

private theorem map_divisor_eq_zero_of_no_comap (E : CartierDivisor k F) {P' : Place_1 k' F'}
    (hP' : ∀ P : Place_1 k F, P'.R.comap (algebraMap F F') ≠ P.R) : map_cartier_divisor h E P' = 0 := by
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨P, rfl⟩
  exact hP' P (extended_place_comap h P)

private theorem divisor_descent_of_place_compatibility [IsCurveFunctionField k F] (E : CartierDivisor k F) (E' : CartierDivisor k' F')
    (h1 : ∀ (P : Place_1 k F) (P' : Place_1 k' F'), P'.R.comap (algebraMap F F') = P.R → E' P' = E P)
    (h2 : ∀ P' : Place_1 k' F', (∀ P : Place_1 k F, P'.R.comap (algebraMap F F') ≠ P.R) →
      E' P' = 0) :
    E' = map_cartier_divisor h E := by
  ext P'
  by_cases hex : ∃ P : Place_1 k F, P'.R.comap (algebraMap F F') = P.R
  · obtain ⟨P, hP⟩ := hex
    rw [h1 P P' hP, place_eq_of_comap h hP, map_cartier_divisor_apply]
  · simp only [not_exists] at hex
    rw [h2 P' hex, map_divisor_eq_zero_of_no_comap h E hex]

private theorem degree_map_cartier_divisor (E : CartierDivisor k F) : (map_cartier_divisor h E).finrank_adjoin_le_card_of_galois_labels = E.finrank_adjoin_le_card_of_galois_labels := by
  unfold map_cartier_divisor CartierDivisor.finrank_adjoin_le_card_of_galois_labels
  exact Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)

private theorem map_divisor_add_single (E : CartierDivisor k F) (P : Place_1 k F) (n : ℤ) :
    map_cartier_divisor h (E + Finsupp.single P n) = map_cartier_divisor h E + Finsupp.single (unique_place_extension h P) n := by
  unfold map_cartier_divisor
  rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single]

private theorem weight_single_1 (P : Place_1 k F) (n : ℤ) :
    CartierDivisor.finrank_adjoin_le_card_of_galois_labels (Finsupp.single P n : CartierDivisor k F) = n := by
  unfold CartierDivisor.finrank_adjoin_le_card_of_galois_labels
  exact Finsupp.sum_single_index rfl

private theorem degree_nonneg_of_effective {D : CartierDivisor k F} (hD : 0 ≤ D) : 0 ≤ D.finrank_adjoin_le_card_of_galois_labels :=
  Finsupp.sum_nonneg fun P _ => hD P

variable [Algebra k k'] [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F']
  [IsCurveFunctionField k F] [IsCurveFunctionField k' F']

private theorem place_extension_relation (hPl : field_extension_polynomial_condition_1) (hR : intermediate_field_polynomial_principle) (hc : field_base_change_condition_1 k F k' F')
    {P : Place_1 k F} {P' : Place_1 k' F'} (hP : P'.R.comap (algebraMap F F') = P.R) (f : F) :
    P'.valuation_pow_degree_le_of_total_degree_le (algebraMap F F' f) = P.valuation_pow_degree_le_of_total_degree_le f := by
  rcases (hPl k F k' F' ‹_› ‹_› hc).1 P' with ⟨Q, hQ, h_loc_11950⟩ | hreg
  · have hQP : Q = P := Place_1.function_ext (hQ.symm.trans hP)
    subst hQP
    exact h_loc_11950 f
  · exfalso
    apply P.ne_top
    rw [eq_top_iff]
    intro a _
    rw [← hP, ValuationSubring.mem_comap]
    exact (hR k' F' P' _).2 (hreg a)

private theorem order_bound_map_iff (hPl : field_extension_polynomial_condition_1) (hR : intermediate_field_polynomial_principle) (hc : field_base_change_condition_1 k F k' F')
    {P : Place_1 k F} {P' : Place_1 k' F'} (hP : P'.R.comap (algebraMap F F') = P.R) (n : ℤ)
    (f : F) : P'.finrank_le_sum_local_contributions n (algebraMap F F' f) ↔ P.finrank_le_sum_local_contributions n f := by
  unfold Place_1.finrank_le_sum_local_contributions
  rw [place_extension_relation hPl hR hc hP f, map_eq_zero_iff _ (algebraMap F F').injective]

private theorem regular_map_of_no_place (hPl : field_extension_polynomial_condition_1) (hc : field_base_change_condition_1 k F k' F')
    {P' : Place_1 k' F'} (hP' : ∀ P : Place_1 k F, P'.R.comap (algebraMap F F') ≠ P.R) (f : F) :
    P'.finrank_le_sum_local_contributions 0 (algebraMap F F' f) := by
  rcases (hPl k F k' F' ‹_› ‹_› hc).1 P' with ⟨Q, hQ, _⟩ | hreg
  · exact absurd hQ (hP' Q)
  · exact hreg f

private theorem pullback_mem_section_space_iff (hPl : field_extension_polynomial_condition_1) (hR : intermediate_field_polynomial_principle) (hc : field_base_change_condition_1 k F k' F')
    (hI : intermediate_field_polynomial_property) (E : CartierDivisor k F) (f : F) :
    algebraMap F F' f ∈ galois_double_theta_translate k' (map_cartier_divisor h E) ↔ f ∈ galois_double_theta_translate k E := by
  rw [hI k' F', hI k F]
  constructor
  · intro hf P
    have hP := hf (unique_place_extension h P)
    rwa [map_cartier_divisor_apply, order_bound_map_iff hPl hR hc (extended_place_comap h P)] at hP
  · intro hf P'
    by_cases hex : ∃ P : Place_1 k F, P'.R.comap (algebraMap F F') = P.R
    · obtain ⟨P, hP⟩ := hex
      rw [place_eq_of_comap h hP, map_cartier_divisor_apply,
        order_bound_map_iff hPl hR hc (extended_place_comap h P)]
      exact hf P
    · simp only [not_exists] at hex
      rw [map_divisor_eq_zero_of_no_comap h E hex, neg_zero]
      exact regular_map_of_no_place hPl hc hex f


private theorem finrank_divisor_le_base_change (hPl : field_extension_polynomial_condition_1) (hR : intermediate_field_polynomial_principle) (hc : field_base_change_condition_1 k F k' F')
    (hI : intermediate_field_polynomial_property) (filtered_interpolant : polynomial_extension_condition_10) (E : CartierDivisor k F) :
    Module.finrank k (galois_double_theta_translate k E) ≤ Module.finrank k' (galois_double_theta_translate k' (map_cartier_divisor h E)) := by
  have := filtered_interpolant k F E
  have := filtered_interpolant k' F' (map_cartier_divisor h E)
  let φ : k' ⊗[k] F →ₐ[k'] F' :=
    Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId k' F') (IsScalarTower.toAlgHom k F F')
  have hφ : Function.Injective φ := by
    have heq : ∀ x, φ x = Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k k' F')
        (IsScalarTower.toAlgHom k F F') x := by
      intro x
      induction x using TensorProduct.inductionOn with
      | tmul a b => simp [φ]
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    intro x y hxy
    apply hc.2
    rw [← heq, ← heq, hxy]
  let ψ : k' ⊗[k] galois_double_theta_translate k E →ₗ[k'] F' := φ.toLinearMap ∘ₗ (galois_double_theta_translate k E).subtype.baseChange k'
  have hψ : Function.Injective ψ := by
    apply hφ.comp
    rw [LinearMap.baseChange_eq_ltensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
  have hrange : ∀ x, ψ x ∈ galois_double_theta_translate k' (map_cartier_divisor h E) := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      have hb : algebraMap F F' b ∈ galois_double_theta_translate k' (map_cartier_divisor h E) :=
        (pullback_mem_section_space_iff h hPl hR hc hI E b).2 b.2
      have hab := (galois_double_theta_translate k' (map_cartier_divisor h E)).smul_mem a hb
      simpa [ψ, φ, Algebra.smul_def] using hab
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  have hle := LinearMap.finrank_le_finrank_of_injective
    (f := LinearMap.codRestrict (galois_double_theta_translate k' (map_cartier_divisor h E)) ψ hrange)
    (fun x y hxy => hψ (congrArg Subtype.val hxy))
  rwa [Module.finrank_baseChange] at hle

private theorem riemann_roch_dimension_jump (hPl : field_extension_polynomial_condition_1) (hR : intermediate_field_polynomial_principle)
    (hc : field_base_change_condition_1 k F k' F') (hI : intermediate_field_polynomial_property) (filtered_interpolant : polynomial_extension_condition_10) (hS : valued_field_condition) (E : CartierDivisor k F)
    (P : Place_1 k F) :
    (Module.finrank k (galois_double_theta_translate k (E + Finsupp.single P 1)) : ℤ) - Module.finrank k (galois_double_theta_translate k E) ≤
      (Module.finrank k' (galois_double_theta_translate k' (map_cartier_divisor h (E + Finsupp.single P 1))) : ℤ) -
        Module.finrank k' (galois_double_theta_translate k' (map_cartier_divisor h E)) := by
  have := filtered_interpolant k F (E + Finsupp.single P 1)
  have := filtered_interpolant k' F' (map_cartier_divisor h (E + Finsupp.single P 1))
  have hle : E ≤ E + Finsupp.single P 1 :=
    le_add_of_nonneg_right (Finsupp.single_nonneg.2 zero_le_one)
  have hle' : map_cartier_divisor h E ≤ map_cartier_divisor h (E + Finsupp.single P 1) := by
    rw [map_divisor_add_single]
    exact le_add_of_nonneg_right (Finsupp.single_nonneg.2 zero_le_one)
  have exists_square_parameter_configuration := hS k F E _ hle
  rw [add_sub_cancel_left, weight_single_1] at exists_square_parameter_configuration
  have h_loc_11765 := Submodule.finrank_mono (theta_translate_mono hI hle')
  by_cases hlt : galois_double_theta_translate k E < galois_double_theta_translate k (E + Finsupp.single P 1)
  · obtain ⟨f, hf, hfE⟩ := SetLike.exists_of_lt hlt
    have hlt' : galois_double_theta_translate k' (map_cartier_divisor h E) < galois_double_theta_translate k' (map_cartier_divisor h (E + Finsupp.single P 1)) :=
      SetLike.lt_iff_le_and_exists.2 ⟨theta_translate_mono hI hle', algebraMap F F' f,
        (pullback_mem_section_space_iff h hPl hR hc hI _ f).2 hf,
        fun hf' => hfE ((pullback_mem_section_space_iff h hPl hR hc hI _ f).1 hf')⟩
    have := Submodule.finrank_lt_finrank_of_lt hlt'
    omega
  · have heq : galois_double_theta_translate k E = galois_double_theta_translate k (E + Finsupp.single P 1) :=
      eq_of_le_of_not_lt (theta_translate_mono hI hle) hlt
    rw [← heq]
    omega

private theorem minpoly_criterion_le (hPl : field_extension_polynomial_condition_1) (hR : intermediate_field_polynomial_principle) (hc : field_base_change_condition_1 k F k' F')
    (hD : bifiltered_polynomial_condition) (hK : interpolation_polynomial_descent_condition) (hO : interpolation_polynomial_extension_condition) (hM : intermediate_field_polynomial_condition_52) (hC : place_order_of_nonzero_constant_eq_zero)
    (hP : polynomial_extension_condition_13)
    (hE : frame_nonempty_of_pos) (hX : extension_polynomial_criterion) (exists_weighted_homogeneous_monic_relation : polynomial_shift_condition) :
    prime_matrix_condition_of_siegel_geometry k F ≤ prime_matrix_condition_of_siegel_geometry k' F' := by
  have h := (hPl k F k' F' ‹_› ‹_› hc).2
  obtain ⟨x, hxt, -⟩ := (‹IsCurveFunctionField k F›).group_scheme_of_fiber_conditions
  have hxc : ∀ c : k, x ≠ algebraMap k F c := fun c hx =>
    hxt (by rw [hx]; exact isAlgebraic_algebraMap c)
  obtain ⟨D, hne_103⟩ := hE k F x hxc
  obtain ⟨D', hD'⟩ := (hD k F k' F' ‹_› ‹_› hc).1 D
  let Φ : Frame k F := ⟨x, D, hne_103⟩
  let Φ' : Frame k' F' := ⟨algebraMap F F' x, D', by rw [hD', hne_103, map_one]⟩
  have hK1 : ∀ P : Place_1 k F, Φ'.K (unique_place_extension h P) = Φ.K P := by
    intro P
    obtain ⟨z, hz⟩ := hP k F P
    have hz' : (unique_place_extension h P).valuation_pow_degree_le_of_total_degree_le (algebraMap F F' z) = 1 := by
      rw [place_extension_relation hPl hR hc (extended_place_comap h P)]
      exact hz
    rw [hK k' F' Φ' _ _ hz', hK k F Φ P z hz]
    change -((unique_place_extension h P).valuation_pow_degree_le_of_total_degree_le (D' (algebraMap F F' z))) = -(P.valuation_pow_degree_le_of_total_degree_le (D z))
    rw [hD', place_extension_relation hPl hR hc (extended_place_comap h P)]
  have hK2 : ∀ P' : Place_1 k' F', (∀ P : Place_1 k F, P'.R.comap (algebraMap F F') ≠ P.R) →
      0 ≤ Φ'.K P' := by
    intro P' hP'
    obtain ⟨t, ht⟩ := hP k' F' P'
    have htc : ∀ c : k', t ≠ algebraMap k' F' c := by
      intro c htc
      by_cases hc0 : c = 0
      · rw [htc, hc0, map_zero, Place_1.valuation_eq_exp_neg_order] at ht
        exact absurd ht (by norm_num)
      · rw [htc, hC k' F' P' c hc0] at ht
        exact absurd ht (by norm_num)
    obtain ⟨IsHypersurfacePresentation, h_loc_9617⟩ := hE k' F' t htc
    have hx1 : D' t * IsHypersurfacePresentation (algebraMap F F' x) = 1 := by
      have h1 := congrArg (fun δ : Derivation k' F' F' => δ (algebraMap F F' x))
        (hO k' F' IsHypersurfacePresentation D' t h_loc_9617)
      simp only [Derivation.smul_apply, smul_eq_mul] at h1
      rw [← h1]
      exact Φ'.hD
    have hreg : IsHypersurfacePresentation (algebraMap F F' x) ∈ P'.R := by
      have hX' := (hX k' F' P' t (IsHypersurfacePresentation.restrictScalars ℤ) 0 ht (by intro c; simp)).1
      have szp_100 := hX'.2 (by simp [h_loc_9617])
      exact szp_100 _ ((hR k' F' P' _).2 (regular_map_of_no_place hPl hc hP' x))
    have eva_108 : IsHypersurfacePresentation (algebraMap F F' x) ≠ 0 := right_ne_zero_of_mul_eq_one hx1
    have h_loc_11950 := hM k' F' P' _ _ (left_ne_zero_of_mul_eq_one hx1) eva_108
    rw [hx1, Place_1.neighborhood_condition_prod P' hM] at h_loc_11950
    rcases (hR k' F' P' _).1 hreg with h0 | h0
    · exact absurd h0 eva_108
    rw [hK k' F' Φ' P' t ht]
    change 0 ≤ -P'.valuation_pow_degree_le_of_total_degree_le (D' t)
    omega
  have hdiff : 0 ≤ Φ'.K - map_cartier_divisor h Φ.K := by
    intro P'
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_sub, Pi.sub_apply, sub_nonneg]
    by_cases hex : ∃ P : Place_1 k F, P'.R.comap (algebraMap F F') = P.R
    · obtain ⟨P, hP⟩ := hex
      rw [place_eq_of_comap h hP, map_cartier_divisor_apply, hK1]
    · simp only [not_exists] at hex
      rw [map_divisor_eq_zero_of_no_comap h _ hex]
      exact hK2 P' hex
  have h_loc_10572 := degree_nonneg_of_effective hdiff
  rw [CartierDivisor.total_degree_aeval_le_of_affine_1, degree_map_cartier_divisor, exists_weighted_homogeneous_monic_relation k F Φ, exists_weighted_homogeneous_monic_relation k' F' Φ'] at h_loc_10572
  omega

end ValuationSubspace

open ValuationSubspace in
theorem submodule_valuation_of_extension_criteria : bifiltered_polynomial_condition → interpolation_polynomial_descent_condition → interpolation_polynomial_extension_condition → intermediate_field_polynomial_principle → intermediate_field_polynomial_condition_52 → place_level_closed_under_add → place_order_of_nonzero_constant_eq_zero → polynomial_extension_condition_13 → intermediate_polynomial_condition_4 → curve_function_field_infinite_places → finite_support_frame_derivative_orders → interpolation_intermediate_polynomial_condition → extension_polynomial_criterion → field_polynomial_condition_3 → valuation_transfer_condition_8 := by
  intro hD hK hO hR hM _ hC hP _ finite_point_modification _ _ hX _ hPl hI filtered_interpolant _ exists_weighted_homogeneous_monic_relation h_le_986 hS hE k F k' F'
    _ _ _ _ _ _ _ _ _ _ _ hF hF' hc E E' h1 h2
  have h := (hPl k F k' F' hF hF' hc).2
  rw [divisor_descent_of_place_compatibility h E E' h1 h2]
  have hg := minpoly_criterion_le hPl hR hc hD hK hO hM hC hP hE hX exists_weighted_homogeneous_monic_relation
  have : Nonempty (Place_1 k F) := (finite_point_modification k F).nonempty
  obtain ⟨P₀⟩ := this
  have height_linear_forms_le : ∀ n : ℕ,
      (Module.finrank k' (galois_double_theta_translate k' (map_cartier_divisor h E)) : ℤ) - Module.finrank k (galois_double_theta_translate k E) ≤
        (Module.finrank k' (galois_double_theta_translate k' (map_cartier_divisor h (E + Finsupp.single P₀ (n : ℤ)))) : ℤ) -
          Module.finrank k (galois_double_theta_translate k (E + Finsupp.single P₀ (n : ℤ))) := by
    intro n
    induction n with
    | zero => rw [Nat.cast_zero, Finsupp.single_zero, add_zero]
    | succ n ih =>
      have hsplit : E + Finsupp.single P₀ ((n + 1 : ℕ) : ℤ) =
          (E + Finsupp.single P₀ (n : ℤ)) + Finsupp.single P₀ 1 := by
        rw [add_assoc, ← Finsupp.single_add]
        push_cast
        rfl
      have exists_square_parameter_configuration := riemann_roch_dimension_jump h hPl hR hc hI filtered_interpolant hS
        (E + Finsupp.single P₀ (n : ℤ)) P₀
      rw [hsplit]
      omega
  set n : ℕ := 2 * prime_matrix_condition_of_siegel_geometry k F + 2 * prime_matrix_condition_of_siegel_geometry k' F' + E.finrank_adjoin_le_card_of_galois_labels.natAbs with hn
  set B := E + Finsupp.single P₀ (n : ℤ) with hB
  have h_loc_9944 : B.finrank_adjoin_le_card_of_galois_labels = E.finrank_adjoin_le_card_of_galois_labels + n := by rw [hB, CartierDivisor.support_partial_degree_add, weight_single_1]
  have h_loc_16619 : 2 * (prime_matrix_condition_of_siegel_geometry k F : ℤ) - 2 < B.finrank_adjoin_le_card_of_galois_labels := by omega
  have h_le_135 : 2 * (prime_matrix_condition_of_siegel_geometry k' F' : ℤ) - 2 < (map_cartier_divisor h B).finrank_adjoin_le_card_of_galois_labels := by
    rw [degree_map_cartier_divisor]
    omega
  have hB1 := h_le_986 k F B h_loc_16619
  have submodule_independence := h_le_986 k' F' (map_cartier_divisor h B) h_le_135
  rw [degree_map_cartier_divisor] at submodule_independence
  have h_loc_1940 := finrank_divisor_le_base_change h hPl hR hc hI filtered_interpolant E
  have h_loc_1323 := height_linear_forms_le n
  rw [← hB] at h_loc_1323
  omega

end w_arith.IntermediateFieldIndependence_2
