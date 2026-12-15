import P.IntegralSubsetMonomials_M04125
import P.DerivationDimensionEq_M52652
import P.ValuationLeExpNegOne_M01915
import P.AdjoinGenEqTop_M54361
import P.ValuationExpansionEq_M64776

noncomputable section
namespace w_arith.IntegralPoints_1
open NumberField Polynomial IntermediateField Module WithZero D
open PlaneModel_1 (Alg_100 Place_1 Genus_1 FixedPairDecomposition)
open has_bounded_polynomial_representation.V IntermediateFieldArithmetic

private theorem push_eq_fiber_sum {K Ω : Type} [Field K] [Algebra Alg_100 K] [Mie_100 Alg_100 K] [Field Ω] [Algebra Alg_100 Ω]
    [Mie_100 Alg_100 Ω] (m : DifferentialLieComparison Alg_100 K Alg_100 Ω) (D : Isr_100 Alg_100 Ω) (P : PadicComplexValuation Alg_100 K) :
    m.push D P = ∑ Q ∈ (m.exists_finite_field_parameters P).toFinset, D Q := by
  classical
  rw [DifferentialLieComparison.push, Finsupp.lmapDomain_apply, Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
  simp only [Finsupp.single_apply, ← Finset.sum_filter]
  exact Finset.sum_subset (fun Q h => by simpa using (Finset.mem_filter.1 h).2) fun Q h h' =>
    by_contra fun c => h' (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 c, by simpa using h⟩)

private theorem sum_multiplicities_le_nat_degree (S : Finset Alg_100) (k : Alg_100 → ℕ) {p : Alg_100[X]} (hp : p ≠ 0)
    (h : ∀ b ∈ S, (X - C b) ^ k b ∣ p) : ∑ b ∈ S, k b ≤ p.natDegree := by
  have hd : ∏ b ∈ S, (X - C b) ^ k b ∣ p :=
    Finset.prod_dvd_of_coprime (fun b _ b' _ eva_108 =>
      (pairwise_coprime_X_sub_C (s := id) Function.injective_id eva_108).pow) h
  have := natDegree_le_of_dvd hd hp
  rw [natDegree_prod_of_monic _ _ fun b _ => (monic_X_sub_C _).pow _] at this
  simpa using this

theorem valuation_bound_of_integrality_1 : number_field_extension_condition := by
  intro Ω _ _ eventually_one_le_weighted_norm_sq g n s S hgen h_loc_23654 hg h_loc_14159 hS
  classical
  have : Mie_100 Alg_100 Ω := ⟨⟨eventually_one_le_weighted_norm_sq.t, eventually_one_le_weighted_norm_sq.transcendental, eventually_one_le_weighted_norm_sq.finite⟩⟩
  have := eventually_one_le_weighted_norm_sq.finite
  set t := eventually_one_le_weighted_norm_sq.t with h_arg_6956
  have hsep : valuation_tuple_condition Alg_100 t := ⟨eventually_one_le_weighted_norm_sq.transcendental, inferInstance⟩
  have htne : ∀ b : Alg_100, t - algebraMap Alg_100 Ω b ≠ 0 := fun b h => eventually_one_le_weighted_norm_sq.transcendental (by
    rw [show eventually_one_le_weighted_norm_sq.t = algebraMap Alg_100 Ω b from sub_eq_zero.1 h]
    exact isAlgebraic_algebraMap b)
  have hgg : g = prime_matrix_condition_of_siegel_geometry Alg_100 Ω := by
    obtain ⟨N, hN⟩ := hgen
    refine has_bounded_polynomial_representation.V.Genus_1.eq ⟨N, fun D hD => ?_⟩
    refine Eq.trans ?_ (hN D hD)
    congr 2
    exact congrArg (fun M : Submodule Alg_100 Ω => finrank Alg_100 M) (Submodule.span_eq (has_bounded_polynomial_representation.V.galois_double_theta_translate D)).symm
  have hmem : ∀ Q : PadicComplexValuation Alg_100 Ω, Q ∈ (exists_monic_division_degree_bound Alg_100 t)⁻.support ↔ Q.valuation_pow_degree_le_of_total_degree_le t < 0 := fun Q => by
    rw [Finsupp.mem_support_iff, show (exists_monic_division_degree_bound Alg_100 t)⁻ Q = (exists_monic_division_degree_bound Alg_100 t Q)⁻ from rfl, local_order_eq_valuation_exponent, Ne, negPart_eq_zero, not_le]
  have hcard : (exists_monic_division_degree_bound Alg_100 t)⁻.support.card = n := by
    have h : {v : PadicComplexValuation Alg_100 Ω | 1 < v.1 t} = ((exists_monic_division_degree_bound Alg_100 t)⁻.support : Set (PadicComplexValuation Alg_100 Ω)) := Set.ext fun Q => by
      rw [Finset.mem_coe, hmem, ← not_le, Q.valuation_exponent_nonneg, not_le]; rfl
    have h' : {v : PadicComplexValuation Alg_100 Ω | 1 < v.1 t}.encard = n := h_loc_23654
    rw [h, Set.encard_coe_eq_coe_finsetCard] at h'
    exact_mod_cast h'
  have hnN : (n : ℤ) ≤ eventually_one_le_weighted_norm_sq.residue_degree_eq_finrank_of_surjective := by
    have exists_weighted_homogeneous_monic_relation := degree_eq_finrank eventually_one_le_weighted_norm_sq.transcendental
    rw [Finsupp.degree_apply] at exists_weighted_homogeneous_monic_relation
    have h1 : (exists_monic_division_degree_bound Alg_100 t)⁻.support.card • (1 : ℤ) ≤ ∑ Q ∈ (exists_monic_division_degree_bound Alg_100 t)⁻.support, (exists_monic_division_degree_bound Alg_100 t)⁻ Q :=
      Finset.card_nsmul_le_sum _ _ _ fun Q hQ => by
        have h0 := Finsupp.mem_support_iff.1 hQ
        have h1 : 0 ≤ (exists_monic_division_degree_bound Alg_100 t)⁻ Q := negPart_nonneg (exists_monic_division_degree_bound Alg_100 _ Q)
        omega
    rw [hcard, nsmul_eq_mul, mul_one] at h1
    exact h1.trans exists_weighted_homogeneous_monic_relation.le
  set I : Isr_100 Alg_100 Ω := ∑ Q ∈ (exists_monic_division_degree_bound Alg_100 t)⁻.support, Finsupp.single Q 1 with hI
  have h_loc_17819 : ∀ Q : PadicComplexValuation Alg_100 Ω, I Q = if Q.valuation_pow_degree_le_of_total_degree_le t < 0 then 1 else 0 := fun Q => by
    rw [hI, Finsupp.finset_sum_apply]
    simp only [Finsupp.single_apply, Finset.sum_ite_eq', hmem]
  have hId : I.degree = n := by
    rw [hI, map_sum]
    simp [hcard]
  have hn2 : 2 ≤ eventually_one_le_weighted_norm_sq.residue_degree_eq_finrank_of_surjective := by
    have hpos : 0 < eventually_one_le_weighted_norm_sq.residue_degree_eq_finrank_of_surjective := Module.finrank_pos
    by_contra hlt
    have htop : Alg_100⟮t⟯ = ⊤ := by
      have hb : (⊤ : IntermediateField Alg_100⟮t⟯ Ω) = ⊥ :=
        IntermediateField.finrank_eq_one_iff.1 (by
          rw [IntermediateField.finrank_top']
          change eventually_one_le_weighted_norm_sq.residue_degree_eq_finrank_of_surjective = 1
          omega)
      refine eq_top_iff.2 fun y _ => ?_
      have hy : y ∈ (⊥ : IntermediateField Alg_100⟮t⟯ Ω) := hb ▸ IntermediateField.mem_top
      obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.1 hy
      exact a.2
    have := invariant_eq_zero_of_simple_generator htop
    omega
  set R : Isr_100 Alg_100 Ω := relative_derivation_at Alg_100 t + (exists_monic_division_degree_bound Alg_100 t)⁻ + I with hR
  have h_loc_9768 : ∀ Q : PadicComplexValuation Alg_100 Ω, Q.valuation_pow_degree_le_of_total_degree_le t < 0 → R Q = 0 := by
    intro Q hQ
    have exc_101 : t ≠ 0 := fun e => by simp [e, PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le] at hQ
    obtain ⟨-, h3⟩ := valuation_derivative_eq_sub_one Q exc_101 (Int.cast_ne_zero.2 hQ.ne)
    rw [hR, Finsupp.add_apply, Finsupp.add_apply, valuation_expansion_eq hsep, order_at_place, h3,
      show (exists_monic_division_degree_bound Alg_100 t)⁻ Q = (exists_monic_division_degree_bound Alg_100 t Q)⁻ from rfl, local_order_eq_valuation_exponent, negPart_eq_neg.2 hQ.le, h_loc_17819, if_pos hQ]
    ring
  have h_loc_9320 : ∀ (Q : PadicComplexValuation Alg_100 Ω) (b : Alg_100), 0 < Q.valuation_pow_degree_le_of_total_degree_le (t - algebraMap Alg_100 Ω b) →
      R Q = Q.valuation_pow_degree_le_of_total_degree_le (t - algebraMap Alg_100 Ω b) - 1 := by
    intro Q b hQ
    have mem_base_of_mem_dvr_localizations : 0 ≤ Q.valuation_pow_degree_le_of_total_degree_le t := by
      rw [PadicComplexValuation.valuation_exponent_nonneg]
      have := ((Q.valuation_factor_pos_of_finite (htne b)).1 hQ).le
      rw [← sub_add_cancel t (algebraMap Alg_100 Ω b)]
      exact Q.1.map_add_le this (valuation_algebra_map_le_one_3 Q b)
    obtain ⟨-, h3⟩ := valuation_derivative_eq_sub_one Q (htne b) (Int.cast_ne_zero.2 hQ.ne')
    have hd : rat_func_derivation Alg_100 Q.u (t - algebraMap Alg_100 Ω b) = rat_func_derivation Alg_100 Q.u t := by
      rw [map_sub, Derivation.map_algebraMap, sub_zero]
    rw [hR, Finsupp.add_apply, Finsupp.add_apply, valuation_expansion_eq hsep, order_at_place, ← hd, h3,
      show (exists_monic_division_degree_bound Alg_100 t)⁻ Q = (exists_monic_division_degree_bound Alg_100 t Q)⁻ from rfl, local_order_eq_valuation_exponent, negPart_eq_zero.2 mem_base_of_mem_dvr_localizations, h_loc_17819, if_neg (not_lt.2 mem_base_of_mem_dvr_localizations)]
    ring
  have h_loc_23105 : R.degree = 2 * (g : ℤ) - 2 + eventually_one_le_weighted_norm_sq.residue_degree_eq_finrank_of_surjective + n := by
    rw [hR, map_add, map_add, (derivation_dimension_eq hsep).1, degree_eq_finrank eventually_one_le_weighted_norm_sq.transcendental, hgg, hId]
    rfl
  have hfin : ∀ Q : PadicComplexValuation Alg_100 Ω, 0 ≤ Q.valuation_pow_degree_le_of_total_degree_le t → 0 < Q.valuation_pow_degree_le_of_total_degree_le (t - algebraMap Alg_100 Ω (Q.ev t)) := fun Q hQ =>
    (Q.valuation_factor_pos_of_finite (htne _)).2 (Q.from_spec_eval_of_is_affine_open ((Q.valuation_exponent_nonneg t).1 hQ))
  have h_loc_2301 : ∀ (Q : PadicComplexValuation Alg_100 Ω) (b : Alg_100), 2 ≤ Q.valuation_pow_degree_le_of_total_degree_le (t - algebraMap Alg_100 Ω b) →
      b ∈ S ∧ Q.1 (eventually_one_le_weighted_norm_sq.d s) = exp (Q.valuation_pow_degree_le_of_total_degree_le (t - algebraMap Alg_100 Ω b) - 1) := by
    intro Q b hQ
    have over_object : eventually_one_le_weighted_norm_sq.Over Q b (Q.valuation_pow_degree_le_of_total_degree_le (t - algebraMap Alg_100 Ω b)).toNat := by
      refine ⟨by omega, ?_⟩
      rw [Int.toNat_of_nonneg (by omega), Q.valuation_eq_exp_neg_valuation_exponent (htne b)]
    have h2 : 2 ≤ (Q.valuation_pow_degree_le_of_total_degree_le (t - algebraMap Alg_100 Ω b)).toNat := by omega
    refine ⟨hS Q b _ over_object h2, ?_⟩
    have wed_100 := h_loc_14159.2.2 Q b _ over_object h2
    rwa [Int.toNat_of_nonneg (by omega)] at wed_100
  let T : Alg_100 → Finset (PadicComplexValuation Alg_100 Ω) := fun b => (exists_monic_division_degree_bound Alg_100 (t - algebraMap Alg_100 Ω b))⁺.support
  have hT : ∀ b Q, Q ∈ T b ↔ 0 < Q.valuation_pow_degree_le_of_total_degree_le (t - algebraMap Alg_100 Ω b) := by
    intro b Q
    simp only [T, Finsupp.mem_support_iff,
      show ∀ f : Isr_100 Alg_100 Ω, f⁺ Q = (f Q)⁺ from fun _ => rfl, local_order_eq_valuation_exponent]
    rw [Ne, posPart_eq_zero, not_le]
  have hTcard : ∀ b, (T b).card ≤ eventually_one_le_weighted_norm_sq.residue_degree_eq_finrank_of_surjective := by
    intro b
    have denominator_mul_height_le_prod : Transcendental Alg_100 (t - algebraMap Alg_100 Ω b) := fun h =>
      eventually_one_le_weighted_norm_sq.transcendental (by simpa using h.add (isAlgebraic_algebraMap (R := Alg_100) (A := Ω) b))
    have hadj : Alg_100⟮t - algebraMap Alg_100 Ω b⟯ = Alg_100⟮t⟯ := le_antisymm
      (IntermediateField.adjoin_simple_le_iff.2
        (sub_mem (mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ _)))
      (IntermediateField.adjoin_simple_le_iff.2 (by
        simpa using add_mem (mem_adjoin_simple_self Alg_100 (t - algebraMap Alg_100 Ω b))
          (IntermediateField.algebraMap_mem Alg_100⟮t - algebraMap Alg_100 Ω b⟯ b)))
    have exists_weighted_homogeneous_monic_relation := positive_divisor_degree_eq_finrank denominator_mul_height_le_prod
    rw [hadj, Finsupp.degree_apply] at exists_weighted_homogeneous_monic_relation
    have h1 : (T b).card • (1 : ℤ) ≤ ∑ Q ∈ T b, (exists_monic_division_degree_bound Alg_100 (t - algebraMap Alg_100 Ω b))⁺ Q :=
      Finset.card_nsmul_le_sum _ _ _ fun Q hQ => by
        have h0 := Finsupp.mem_support_iff.1 hQ
        have h1 : 0 ≤ (exists_monic_division_degree_bound Alg_100 (t - algebraMap Alg_100 Ω b))⁺ Q := posPart_nonneg (exists_monic_division_degree_bound Alg_100 _ Q)
        omega
    have h2 : ((T b).card : ℤ) ≤ finrank Alg_100⟮t⟯ Ω := by
      simpa using h1.trans exists_weighted_homogeneous_monic_relation.le
    exact_mod_cast h2
  let reduction_of_canonical_height_hypotheses : Finset Alg_100 := S.biUnion fun b => (T b).image fun Q => -Q.ev (eventually_one_le_weighted_norm_sq.d s)
  have h_loc_9509 : reduction_of_canonical_height_hypotheses.card ≤ S.card * eventually_one_le_weighted_norm_sq.residue_degree_eq_finrank_of_surjective := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ eventually_one_le_weighted_norm_sq.residue_degree_eq_finrank_of_surjective fun b _ =>
      Finset.card_image_le.trans (hTcard b)).trans ?_)
    simp
  obtain ⟨l', h_arg_5621, h_arg_12866⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := reduction_of_canonical_height_hypotheses) (t := (Finset.range (S.card * eventually_one_le_weighted_norm_sq.residue_degree_eq_finrank_of_surjective + 1)).image (Nat.cast : ℕ → Alg_100)) (by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      omega)
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 h_arg_5621
  refine ⟨hn2, l, Nat.lt_succ_iff.1 (Finset.mem_range.1 hl), ?_⟩
  set x : Ω := (l : Ω) + eventually_one_le_weighted_norm_sq.d s with hx
  have hlo_168 : ∀ b ∈ S, ∀ Q : PadicComplexValuation Alg_100 Ω, 0 < Q.valuation_pow_degree_le_of_total_degree_le (t - algebraMap Alg_100 Ω b) → ¬ Q.1 x < 1 := by
    intro b hb Q hQ hlt
    apply h_arg_12866
    refine Finset.mem_biUnion.2 ⟨b, hb, Finset.mem_image.2 ⟨Q, (hT b Q).2 hQ, ?_⟩⟩
    have : Q.ev (eventually_one_le_weighted_norm_sq.d s) = -(l : Alg_100) := PadicComplexValuation.eval_eq_quadratic_remainder Q (by
      convert hlt using 2
      rw [map_neg, map_natCast, hx]
      ring)
    rw [this, neg_neg]
  have h_loc_16288 : ∀ (Q : PadicComplexValuation Alg_100 Ω) (b : Alg_100), 2 ≤ Q.valuation_pow_degree_le_of_total_degree_le (t - algebraMap Alg_100 Ω b) →
      b ∈ S ∧ x ≠ 0 ∧ Q.valuation_pow_degree_le_of_total_degree_le x = -(Q.valuation_pow_degree_le_of_total_degree_le (t - algebraMap Alg_100 Ω b) - 1) := by
    intro Q b hQ
    obtain ⟨hb, wed_100⟩ := h_loc_2301 Q b hQ
    have hv1 : 1 < Q.1 (eventually_one_le_weighted_norm_sq.d s) := by
      rw [wed_100, ← WithZero.exp_zero, WithZero.exp_lt_exp]
      omega
    have hlv : Q.1 (l : Ω) ≤ 1 := by simpa using valuation_algebra_map_le_one_3 Q (l : Alg_100)
    have hxv : Q.1 x = Q.1 (eventually_one_le_weighted_norm_sq.d s) := Q.1.map_add_eq_of_lt_right (hlv.trans_lt hv1)
    refine ⟨hb, fun h => ?_, by rw [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le, hxv, wed_100, WithZero.log_exp]⟩
    rw [h, map_zero] at hxv
    exact (zero_lt_one.trans hv1).ne hxv
  intro A B hB hAB
  have := lie_word_functional_of_finite_extension hsep
  set m := adjoin_differential_lie_comparison (k := Alg_100) t with hm
  set y := AdjoinSimple.gen Alg_100 t with hy
  have hex : ∀ b : Alg_100, ∃ P : PadicComplexValuation Alg_100 Alg_100⟮t⟯, P.valuation_pow_degree_le_of_total_degree_le (y - algebraMap Alg_100 Alg_100⟮t⟯ b) = 1 := fun b => by
    obtain ⟨P, ⟨-, hP⟩, -⟩ := base_scalar_identity hsep b
    exact ⟨P, hP⟩
  choose P' hP' using hex
  have h_loc_21860 : ∀ b, y - algebraMap Alg_100 Alg_100⟮t⟯ b ≠ 0 := fun b h => by
    have := hP' b
    rw [h] at this
    simp [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le] at this
  have hyv : ∀ b, (P' b).1 (y - algebraMap Alg_100 Alg_100⟮t⟯ b) = exp (-1) := fun b => by
    rw [(P' b).valuation_eq_exp_neg_valuation_exponent (h_loc_21860 b), hP' b]
  have hylt : ∀ b, (P' b).1 (y - algebraMap Alg_100 Alg_100⟮t⟯ b) < 1 := fun b =>
    ((P' b).valuation_factor_pos_of_finite (h_loc_21860 b)).1 (by rw [hP' b]; norm_num)
  have hlo_133 : ∀ b (Q : PadicComplexValuation Alg_100 Ω), Q ∈ (m.exists_finite_field_parameters (P' b)).toFinset ↔
      0 < Q.valuation_pow_degree_le_of_total_degree_le (t - algebraMap Alg_100 Ω b) := fun b Q =>
    (Set.Finite.mem_toFinset _).trans
      (residue_zero_iff_lt_one hsep b Q (P' b) (by rw [hP' b]; norm_num))
  have matrix_comparison_of_local_data : ∀ b, 0 ≤ m.push R (P' b) := fun b => by
    rw [push_eq_fiber_sum]
    refine Finset.sum_nonneg fun Q hQ => ?_
    have := (hlo_133 b Q).1 hQ
    rw [h_loc_9320 Q b this]
    omega
  have h_loc_16834 : ∀ b ∈ S, (P' b).valuation_pow_degree_le_of_total_degree_le (m.sum_sq_norm_inner_matrix_mul_vec_eq x) ≤ -m.push R (P' b) := by
    intro b hb
    rw [valuation_exponent_sum_over_extensions, push_eq_fiber_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun Q hQ => ?_
    have hQ' := (hlo_133 b Q).1 hQ
    rw [h_loc_9320 Q b hQ']
    rcases lt_or_ge 1 (Q.valuation_pow_degree_le_of_total_degree_le (t - algebraMap Alg_100 Ω b)) with h | h
    · exact ((h_loc_16288 Q b h).2.2).le
    · have hx0 : x ≠ 0 := fun h0 => hlo_168 b hb Q hQ' (by rw [h0, map_zero]; exact zero_lt_one)
      have : ¬ 0 < Q.valuation_pow_degree_le_of_total_degree_le x := fun hpos => hlo_168 b hb Q hQ' ((Q.valuation_factor_pos_of_finite hx0).1 hpos)
      omega
  have hx0 : x ≠ 0 := by
    have hpos : 0 < R.degree := by rw [h_loc_23105]; omega
    rw [Finsupp.degree_apply] at hpos
    obtain ⟨Q, -, hQ⟩ := Finset.exists_lt_of_sum_lt (by simpa using hpos :
      ∑ Q ∈ R.support, (0 : ℤ) < ∑ Q ∈ R.support, R Q)
    have exc_101 : 0 ≤ Q.valuation_pow_degree_le_of_total_degree_le t := by
      by_contra h
      rw [h_loc_9768 Q (not_le.1 h)] at hQ
      exact lt_irrefl _ hQ
    have := h_loc_9320 Q (Q.ev t) (hfin Q exc_101)
    exact (h_loc_16288 Q (Q.ev t) (by omega)).2.1
  have hAB' : m.sum_sq_norm_inner_matrix_mul_vec_eq x * aeval y B = aeval y A := by
    apply (algebraMap Alg_100⟮t⟯ Ω).injective
    rw [map_mul, ← aeval_algebraMap_apply, ← aeval_algebraMap_apply, hy,
      AdjoinSimple.algebraMap_gen]
    exact hAB
  have lie_103 : m.sum_sq_norm_inner_matrix_mul_vec_eq x ≠ 0 := factorial_exp_ne_zero m hx0
  have hB0 : aeval y B ≠ 0 := fun h => hB ((transcendental_iff.1 (valuation_condition_gen hsep).1) B h)
  have hdvd : ∀ b ∈ S, (X - C b) ^ (m.push R (P' b)).toNat ∣ B := by
    intro b hb
    refine linear_pow_dvd_of_valuation (hyv b) hB ?_
    have h_loc_15048 : (P' b).1 y ≤ 1 := by
      rw [← sub_add_cancel y (algebraMap Alg_100 Alg_100⟮t⟯ b)]
      exact (P' b).1.map_add_le (hylt b).le (valuation_algebra_map_le_one_3 _ b)
    have hA : 0 ≤ (P' b).valuation_pow_degree_le_of_total_degree_le (aeval y A) := ((P' b).valuation_exponent_nonneg _).2 (valuation_aeval_le_one_of_le_one_1 _ h_loc_15048 A)
    have h_ne_zero_861 : aeval y A ≠ 0 := hAB' ▸ mul_ne_zero lie_103 hB0
    have hmul := (P' b).valuation_exponent_mul lie_103 hB0
    rw [hAB'] at hmul
    have := h_loc_16834 b hb
    rw [(P' b).valuation_eq_exp_neg_valuation_exponent hB0, WithZero.exp_le_exp, Int.toNat_of_nonneg (matrix_comparison_of_local_data b)]
    omega
  have hinj : Set.InjOn P' S := by
    intro b₁ _ b₂ _ h
    have e₁ : (P' b₁).ev y = b₁ := PadicComplexValuation.eval_eq_quadratic_remainder _ (hylt b₁)
    have e₂ : (P' b₂).ev y = b₂ := PadicComplexValuation.eval_eq_quadratic_remainder _ (hylt b₂)
    rw [← e₁, ← e₂, h]
  have hsupp : (m.push R).support ⊆ S.image P' := by
    intro P hP
    rw [Finsupp.mem_support_iff, push_eq_fiber_sum] at hP
    obtain ⟨Q, hQ, matrix_submodule_condition_23⟩ := Finset.exists_ne_zero_of_sum_ne_zero hP
    have exc_101 : 0 ≤ Q.valuation_pow_degree_le_of_total_degree_le t := by
      by_contra h
      exact matrix_submodule_condition_23 (h_loc_9768 Q (not_le.1 h))
    have h1 := hfin Q exc_101
    have h2 := h_loc_9320 Q _ h1
    have h3 : 2 ≤ Q.valuation_pow_degree_le_of_total_degree_le (t - algebraMap Alg_100 Ω (Q.ev t)) := by omega
    have hres := (Set.Finite.mem_toFinset _).1 hQ
    refine Finset.mem_image.2 ⟨Q.ev t, (h_loc_16288 Q _ h3).1, ?_⟩
    rw [← hres]
    exact ((residue_zero_iff_lt_one hsep (Q.ev t) Q (P' (Q.ev t)) (by rw [hP' _]; norm_num)).2 h1).symm
  have hsum : (m.push R).degree = ∑ b ∈ S, m.push R (P' b) := by
    rw [Finsupp.degree_apply, Finset.sum_subset hsupp fun P _ hP => Finsupp.notMem_support_iff.1 hP,
      Finset.sum_image hinj]
  have hle := sum_multiplicities_le_nat_degree S (fun b => (m.push R (P' b)).toNat) hB hdvd
  have hcast : ∑ b ∈ S, ((m.push R (P' b)).toNat : ℤ) ≤ B.natDegree := by exact_mod_cast hle
  rw [Finset.sum_congr rfl fun b _ => Int.toNat_of_nonneg (matrix_comparison_of_local_data b), ← hsum, DifferentialLieComparison.push_degree,
    h_loc_23105] at hcast
  omega

end w_arith.IntegralPoints_1
