module
public import P.FiniteSetWithZeroAndFinset_M97651
public import P.IntegralOfMonicEvalZero_M63513
public import P.ConfigurationMapNormalization_M96589

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1 Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

private theorem Frame.local_value_aeval_of_degree_le {F K : Type} [Field F] [Field K] [Algebra F K] {η : Frame F K} {y : K}
    (hy : η.local_value_condition 1 y) {D : ℕ} {Q : F[X]} (hQ : Q.natDegree ≤ D) : η.local_value_condition D (aeval y Q) := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hQ)]
  refine Frame.local_value_sum _ fun i hi => ((hy.pow i).mono ?_).smul _
  rw [mul_one]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)

private theorem is_integral_of_monic_integral_coeff {K R : Type} [Field K] [CommRing R] [Algebra R K] {p : K[X]}
    (hp : p.Monic) (hc : ∀ i, IsIntegral R (p.coeff i)) {u : K} (hu : p.eval₂ (RingHom.id K) u = 0) :
    IsIntegral R u := by
  obtain ⟨q, hq, -, map_mod_principal⟩ := lifts_and_natDegree_eq_and_monic (f := algebraMap (integralClosure R K) K)
    ((lifts_iff_coeff_lifts p).2 fun n => ⟨⟨_, hc n⟩, rfl⟩) hp
  rw [← hq, eval₂_map, RingHom.id_comp] at hu
  exact isIntegral_trans u ⟨q, map_mod_principal, hu⟩

private theorem Frame.local_value_condition_of_root {F K : Type} [Field F] [Field K] [Algebra F K] {η : Frame F K}
    {D : ℕ} {u : K} {p : K[X]} (hp : p.Monic) (hu : p.eval u = 0)
    (hc : ∀ j, η.local_value_condition ((p.natDegree - j) * D) (p.coeff j)) : η.local_value_condition D u := by
  refine ⟨is_integral_of_monic_integral_coeff hp (fun i => (hc i).1) hu, ?_⟩
  have scaled_root_bound : (p.scaleRoots (η.T⁻¹ ^ D)).eval₂ (RingHom.id K) (η.T⁻¹ ^ D * u) = 0 :=
    scaleRoots_eval₂_eq_zero (RingHom.id K) hu
  rw [div_eq_inv_mul, ← inv_pow]
  refine is_integral_of_monic_integral_coeff ((monic_scaleRoots_iff _).2 hp) (fun i => ?_) scaled_root_bound
  rw [coeff_scaleRoots, ← pow_mul, inv_pow, ← div_eq_mul_inv, Nat.mul_comm D]
  exact (hc i).2

private theorem nested_aeval_eq_map_eval {F K : Type} [CommRing F] [CommRing K] [Algebra F K] (x y : K) (P : F[X][Y]) :
    aevalAeval x y P = (P.map (aeval x).toRingHom).eval y := by
  rw [eval_map]
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, eval₂_add]
  | monomial n a => simp [← C_mul_X_pow_eq_monomial]

private theorem valuation_le_one_of_place_le_one {F : Type} [Field F] [NumberField F] {l : HeightOneSpectrum (𝓞 F)}
    {c : F} (h : (FinitePlace.mk l).1 c ≤ 1) : l.valuation F c ≤ 1 := by
  have h' : (FinitePlace.mk l) c ≤ 1 := h
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding] at h'
  exact (WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal l)).1
    (by rw [NumberField.HeightOneSpectrum.adicAbv_def] at h'; exact_mod_cast h')

private theorem nat_degree_indexed_polynomial_le_1 {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] (r : admissible_support_index ι → R)
    (v : polynomial_index_space ι) : (polynomial_of_indexed_coefficients r v).natDegree ≤ Fintype.card ι := by
  refine (natDegree_prod_le _ _).trans ?_
  rw [Finset.card_univ.symm, Finset.card_eq_sum_ones]
  refine Finset.sum_le_sum fun m _ => ?_
  unfold FramePoleData.indexed_coefficient_poly
  split_ifs
  · exact natDegree_X_sub_C_le _
  · compute_degree

private theorem Frame.local_value_algebra_map {F K : Type} [Field F] [Field K] [Algebra F K] {η : Frame F K} (D : ℕ)
    (c : F) : η.local_value_condition D (algebraMap F K c) := by
  simpa using Frame.local_value_of_degree_le (η := η) (Q := Polynomial.C c) ((natDegree_C c).le.trans (Nat.zero_le D))

namespace LocalPolynomialData

variable {s : WeightedBasisData} {d : ℕ} {la : s.σ.Γ → FiniteSetWithZeroAndFinset s.σ.g d} {X : ApproximateRootTranslations s.σ.g d}
  {e : Fin (dimension_degree_bound s.σ.g d) → X.K} (C : LocalPolynomialData la X e)

theorem comparison_degree_eq_mul (η : s.polynomial_family_index_1) : (C.valuation_comparison_of_linear_forms η).residue_degree_eq_finrank_of_surjective = s.σ.eight_times_genus_sub_one * s.polynomial_index_degree η :=
  C.finrank_normalized_coordinate η

theorem linear_forms_degree_le (η : s.polynomial_family_index_1) : (C.valuation_comparison_of_linear_forms η).residue_degree_eq_finrank_of_surjective ≤ s.σ.eight_times_genus_sub_one * s.β.d := by
  rw [C.comparison_degree_eq_mul]
  refine Nat.mul_le_mul_left _ ?_
  rcases η with c | v
  · exact s.β.d_pos
  · exact le_rfl

private theorem monic_and_nat_degree : C.π.Monic ∧ C.π.natDegree = s.β.d := by
  have hn : C.π.natDegree = s.β.d :=
    natDegree_eq_of_le_of_coeff_ne_zero C.monic.2 (by rw [C.monic.1]; exact one_ne_zero)
  exact ⟨by rw [Monic, leadingCoeff, hn, C.monic.1], hn⟩

private theorem local_value_chart_coordinate (η : s.polynomial_family_index_1) : (C.valuation_comparison_of_linear_forms η).local_value_condition 1 (C.x_coord (s.standard_chart η)) := by
  rcases η with c | w
  · have h := Frame.local_value_of_degree_le (η := C.valuation_comparison_of_linear_forms (.inl c)) (Q := Polynomial.X) natDegree_X_le
    rw [aeval_X] at h
    exact h
  set T := (C.valuation_comparison_of_linear_forms (.inr w)).T
  set x := C.x_coord s.σ.subfield_degree_condition_holds_1
  set a := C.a w.1.2.1
  set c := C.a w.1.2.2 - C.a w.1.2.1
  have hc : algebraMap X.F X.K c ≠ 0 :=
    (_root_.map_ne_zero _).2 (sub_ne_zero.2 (C.injective.ne (Ne.symm w.2.1)))
  have hT : T = (aeval x C.π - algebraMap X.F X.K a) / algebraMap X.F X.K c := rfl
  obtain ⟨hm, hn⟩ := C.monic_and_nat_degree
  have hlt : (Polynomial.C (algebraMap X.F X.K c * T + algebraMap X.F X.K a)).natDegree < (C.π.map (algebraMap X.F X.K)).natDegree := by
    rw [natDegree_C, hm.natDegree_map, hn]
    exact s.β.d_pos
  have exists_weighted_homogeneous_monic_relation := natDegree_sub_eq_left_of_natDegree_lt hlt
  refine Frame.local_value_condition_of_root (u := x) ((hm.map _).sub_of_left (degree_lt_degree hlt)) ?_ fun j => ?_
  · rw [eval_sub, eval_map, eval_C, ← aeval_def, hT, mul_div_cancel₀ _ hc]
    ring
  · rw [exists_weighted_homogeneous_monic_relation, hm.natDegree_map, hn, mul_one, coeff_sub, coeff_map, coeff_C]
    split_ifs with hj
    · subst hj
      have h1 : (C.valuation_comparison_of_linear_forms (.inr w)).local_value_condition 1 (aeval T (Polynomial.C (C.π.coeff 0 - a) - Polynomial.C c * Polynomial.X)) :=
        Frame.local_value_of_degree_le (by compute_degree!)
      have he : aeval T (Polynomial.C (C.π.coeff 0 - a) - Polynomial.C c * Polynomial.X) =
          algebraMap X.F X.K (C.π.coeff 0) - (algebraMap X.F X.K c * T + algebraMap X.F X.K a) := by
        simp only [map_sub, map_mul, aeval_C, aeval_X]
        ring
      rw [← he]
      exact h1.mono (by have := s.β.d_pos; omega)
    · rw [sub_zero]
      exact Frame.local_value_algebra_map _ _

theorem affine_y_local_value_condition (η : s.polynomial_family_index_1) : (C.valuation_comparison_of_linear_forms η).local_value_condition 1 (C.affine_y (s.standard_chart η)) := by
  have hx := C.local_value_chart_coordinate η
  have mat_106 := (C.smooth_coordinates_of_affine_open (s.standard_chart η)).coordinate_data_of_field_condition
  have hd := (C.smooth_coordinates_of_affine_open (s.standard_chart η)).of_forall_coeff_eval s.σ.two_le
  have hn := (C.smooth_coordinates_of_affine_open (s.standard_chart η)).nat_degree_eq s.σ.two_le
  refine Frame.local_value_condition_of_root
    (p := (C.G (s.standard_chart η)).map (aeval (C.x_coord (s.standard_chart η))).toRingHom) (mat_106.monic.map _) ?_ fun j => ?_
  · rw [← nested_aeval_eq_map_eval]
    exact mat_106.aeval_eq_zero
  · rw [mat_106.monic.natDegree_map, coeff_map, hn, mul_one]
    exact Frame.local_value_aeval_of_degree_le hx (hd.coeff_degree_le_of_order j)

theorem local_value_frame_pole (η : s.polynomial_family_index_1) : (C.valuation_comparison_of_linear_forms η).local_value_condition s.j_invariant_height_bound (C.frame_pole_value η) := by
  rcases η with c | w
  · have hd := ((C.smooth_coordinates_of_affine_open c).of_forall_coeff_eval s.σ.two_le).derivative_coeff_bound
    have hp : (C.valuation_comparison_of_linear_forms (.inl c)).local_value_condition (8 * s.σ.g - 8 - 1) (C.regular_away_from_pole_criterion c) :=
      Frame.local_value_condition_aeval_aeval (C.affine_y_local_value_condition (.inl c)) hd
    refine (hp.pow s.σ.eight_times_genus_sub_one).mono ?_
    unfold WeightedBasisData.j_invariant_height_bound ValuativeRankOneBounds.eight_times_genus_sub_one
    rw [sq]
    exact (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans (Nat.le_add_right _ _)
  · refine Frame.local_value_of_degree_le ((nat_degree_indexed_polynomial_le_1 _ w).trans ?_)
    rw [Fintype.card_fin]
    exact Nat.le_add_left _ _

theorem frame_pole_value_mem_finite_place_subring {l : HeightOneSpectrum (𝓞 X.F)} {η : s.polynomial_family_index_1}
    (hη : η ∈ support_index_locus (C.prime_support_indices l)) : C.frame_pole_value η ∈ (C.valuation_comparison_of_linear_forms η).finite_place_subring l := by
  obtain ⟨w, hw, rfl⟩ := hη
  have hC (c : X.F) (hc : l.valuation X.F c ≤ 1) : Polynomial.C c ∈ lifts (l.valuation X.F).integer.subtype :=
    (mem_lifts _).2 ⟨Polynomial.C ⟨c, hc⟩, by simp⟩
  have hL : polynomial_of_indexed_coefficients (FramePoleData.cross_ratio C.a) w ∈ lifts (l.valuation X.F).integer.subtype := by
    refine Subsemiring.prod_mem _ fun m _ => ?_
    unfold FramePoleData.indexed_coefficient_poly
    split_ifs with hm
    · rw [sub_eq_add_neg, ← C_neg]
      refine add_mem (X_mem_lifts _) (hC _ ?_)
      rw [Valuation.map_neg]
      exact valuation_le_one_of_place_le_one (hw.2.2.2.1 m hm).2
    · rw [sub_eq_add_neg, ← neg_mul, ← C_neg]
      refine add_mem (one_mem _) (mul_mem (hC _ ?_) (X_mem_lifts _))
      rw [Valuation.map_neg]
      exact valuation_le_one_of_place_le_one (hw.2.2.2.2 m hm).2
  refine Frame.aeval_mem_finite_place_subring (η := C.valuation_comparison_of_linear_forms (.inr w)) fun i => ?_
  obtain ⟨q, hq⟩ := (mem_lifts _).1 hL
  rw [← hq, coeff_map]
  exact (q.coeff i).2

theorem frame_pole_linear_size_le {v : InfinitePlace X.F} {η : s.polynomial_family_index_1} (hη : η ∈ support_index_locus (C.infinite_place_support v))
    (B : ℕ) : (C.valuation_comparison_of_linear_forms η).valued_linear_size v B (C.frame_pole_value η) ≤ (s.β.r + 2) ^ s.β.r := by
  obtain ⟨w, hw, rfl⟩ := hη
  obtain ⟨φ, hφ, he⟩ := (C.valuation_comparison_of_linear_forms (.inr w)).exists_embedding_attaining_size (v := v) (B := B) (C.frame_pole_value (.inr w))
  obtain ⟨j, -, hφ1, h_ne_zero_883⟩ := Set.mem_iUnion₂.mp hφ
  have hc (c : X.F) : φ (algebraMap X.F X.K c) = v.embedding c := RingHom.congr_fun hφ1 c
  have hb (q : admissible_support_index (Fin s.β.r)) (hq : q ∈ C.infinite_place_support v) : v (FramePoleData.cross_ratio C.a q) ≤ s.β.r + 1 := by
    have h := hq.2
    rw [Fintype.card_fin] at h
    exact h
  rw [he]
  change ‖φ (aeval (C.valuation_comparison_of_linear_forms (.inr w)).T (polynomial_of_indexed_coefficients (FramePoleData.cross_ratio C.a) w))‖ ≤ _
  rw [polynomial_of_indexed_coefficients, FramePoleData.witt_auxiliary_polynomial_1, map_prod, map_prod, norm_prod]
  calc _ ≤ ∏ _m : Fin s.β.r, ((s.β.r : ℝ) + 2) := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun m _ => ?_
    _ = _ := by simp
  have hn := norm_extension_step_le_one j
  unfold FramePoleData.indexed_coefficient_poly
  split_ifs with hm
  · rw [map_sub, aeval_X, aeval_C, map_sub, h_ne_zero_883, hc]
    refine (norm_sub_le _ _).trans ?_
    rw [InfinitePlace.norm_embedding_eq]
    linarith [hb _ (hw.2.2.2.1 m hm)]
  · rw [map_sub, map_one, map_mul, aeval_X, aeval_C, map_sub, map_one, map_mul, h_ne_zero_883, hc]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, InfinitePlace.norm_embedding_eq]
    have := mul_le_mul (hb _ (hw.2.2.2.2 m hm)) hn (norm_nonneg _) (by positivity)
    linarith

private theorem finite_place_parameter_difference (w : polynomial_index_space (Fin s.β.r)) (P : PadicComplexValuation X.exists_seq_lift_with_algebraic_extension X.L)
    (hP : P.1 (algebraMap X.K X.L (C.valuation_comparison_of_linear_forms (.inr w)).T) ≤ 1) :
    P.valuation_pow_degree_le_of_total_degree_le (algebraMap X.K X.L (C.valuation_comparison_of_linear_forms (.inr w)).T -
        algebraMap X.exists_seq_lift_with_algebraic_extension X.L (P.ev (algebraMap X.K X.L (C.valuation_comparison_of_linear_forms (.inr w)).T))) = 1 ∨
      aeval (P.ev (algebraMap X.K X.L (C.valuation_comparison_of_linear_forms (.inr w)).T)) (polynomial_of_indexed_coefficients (FramePoleData.cross_ratio C.a) w) = 0 := by
  set x := C.x_coord s.σ.subfield_degree_condition_holds_1
  set iterated_bound_of_le := algebraMap X.K X.L (C.valuation_comparison_of_linear_forms (.inr w)).T
  set t := algebraMap X.K X.L (aeval x C.π)
  set ι := algebraMap X.exists_seq_lift_with_algebraic_extension X.L
  set κ := algebraMap X.F X.exists_seq_lift_with_algebraic_extension
  set i₀ := w.1.2.1
  set j₀ := w.1.2.2
  have aev_102 (z : X.F) : algebraMap X.K X.L (algebraMap X.F X.K z) = ι (κ z) := by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have eva_108 (i j : Fin s.β.r) (h : i ≠ j) : κ (C.a i - C.a j) ≠ 0 :=
    (_root_.map_ne_zero _).2 (sub_ne_zero.2 (C.injective.ne h))
  have hc : ι (κ (C.a j₀ - C.a i₀)) ≠ 0 := (_root_.map_ne_zero _).2 (eva_108 _ _ (Ne.symm w.2.1))
  have hT : iterated_bound_of_le = (t - ι (κ (C.a i₀))) / ι (κ (C.a j₀ - C.a i₀)) := by
    change algebraMap X.K X.L ((aeval x C.π - algebraMap X.F X.K (C.a i₀)) /
      algebraMap X.F X.K (C.a j₀ - C.a i₀)) = _
    rw [map_div₀, map_sub, aev_102, aev_102]
  have hconst (z : X.exists_seq_lift_with_algebraic_extension) : P.1 (ι z) ≤ 1 := (P.valuation_exponent_nonneg _).1 (by rw [P.order_constant_eq_zero])
  have ht : t = ι (κ (C.a j₀ - C.a i₀)) * iterated_bound_of_le + ι (κ (C.a i₀)) := by
    rw [hT, mul_div_cancel₀ _ hc]
    ring
  have htP : P.1 t ≤ 1 := by
    rw [ht]
    exact P.1.map_add_le ((map_mul P.1 _ _).trans_le (mul_le_one' (hconst _) hP)) (hconst _)
  have hx : P.1 (algebraMap X.K X.L x) ≤ 1 := by
    obtain ⟨hm, hn⟩ := C.monic_and_nat_degree
    have hlt : (Polynomial.C (Polynomial.X : X.exists_seq_lift_with_algebraic_extension[X])).natDegree < ((C.π.map κ).map Polynomial.C).natDegree := by
      rw [natDegree_C, (hm.map κ).natDegree_map, hm.natDegree_map, hn]
      exact s.β.d_pos
    refine valuation_le_one_of_monic P (x := t) (((hm.map κ).map _).sub_of_left (degree_lt_degree hlt)) ?_ htP
    have hr : ((aeval t).toRingHom.comp Polynomial.C).comp κ = algebraMap X.F X.L := by
      ext z
      simp [κ, ← IsScalarTower.algebraMap_apply]
    rw [nested_aeval_eq_map_eval, Polynomial.map_sub, Polynomial.map_map, Polynomial.map_map, hr, Polynomial.map_C,
      eval_sub, eval_map, eval_C, ← aeval_def, aeval_algebraMap_apply]
    simp [t]
  have hlo_102 : iterated_bound_of_le - ι ((P.ev t - κ (C.a i₀)) / κ (C.a j₀ - C.a i₀)) = ι (κ (C.a j₀ - C.a i₀))⁻¹ * (t - ι (P.ev t)) := by
    simp only [hT, map_div₀, map_sub, map_inv₀]
    field_simp
    ring
  have exi_115 : P.ev iterated_bound_of_le = (P.ev t - κ (C.a i₀)) / κ (C.a j₀ - C.a i₀) := by
    refine P.eval_eq_quadratic_remainder ?_
    rw [hlo_102, map_mul]
    exact (mul_le_of_le_one_left' (hconst _)).trans_lt (P.from_spec_eval_of_is_affine_open htP)
  by_cases hb : ∃ i, P.ev t = κ (C.a i)
  · right
    obtain ⟨i, hi⟩ := hb
    rw [exi_115, hi, polynomial_of_indexed_coefficients, FramePoleData.witt_auxiliary_polynomial_1, map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    unfold FramePoleData.indexed_coefficient_poly FramePoleData.cross_ratio
    split_ifs with hm
    · simp only [map_sub, aeval_X, aeval_C, map_div₀]
      rw [sub_self]
    · have hii := eva_108 i i₀ (fun h => hm (by rw [h]; exact w.2.2.1))
      have h_loc_15441 := eva_108 _ _ (Ne.symm w.2.1)
      simp only [map_sub, map_one, map_mul, aeval_X, aeval_C, map_div₀, κ, i₀, j₀] at hii h_loc_15441 ⊢
      field_simp
      ring
  · left
    push Not at hb
    have h1 := C.branch t rfl P hx hb
    change P.valuation_pow_degree_le_of_total_degree_le (t - ι (P.ev t)) = 1 at h1
    have exc_101 : t - ι (P.ev t) ≠ 0 := fun h0 => by
      rw [h0] at h1
      simp [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le] at h1
    rw [exi_115, hlo_102, P.valuation_exponent_mul (inv_ne_zero hc |> fun h => by rwa [map_inv₀]) exc_101, P.order_constant_eq_zero, zero_add, h1]

private theorem local_value_condition_triv (η : s.polynomial_family_index_1) {k : ℕ} {f : X.K} (hf : f ∈ X.exists_etale_factorization_1 k) :
    (C.valuation_comparison_of_linear_forms η).local_value_condition (k * s.j_invariant_height_bound) ((C.valuation_comparison_of_linear_forms η).triv k f) := by
  rcases η with c | w
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [zero_mul]
      refine Frame.local_value_of_order_bound X.exists_seq_lift_with_algebraic_extension X.L fun P => ?_
      simp only [Nat.cast_zero, zero_mul, Frame.triv_eq_mul_pow, pow_zero, mul_one]
      rcases eq_or_ne f 0 with rfl | eq_zero_of_rat_mul_integral
      · simp [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le]
      have h := (mem_divisor_space_iff_1 ((_root_.map_ne_zero _).2 eq_zero_of_rat_mul_integral)).1 (symmetric_product_mem_polynomial_space.1 hf)
      simpa [local_order_eq_valuation_exponent] using h P
    obtain ⟨N, hN⟩ := (C.smooth_coordinates_of_affine_open c).ternary_monomial_estimate s.σ.two_le hk hf
    have hd : rat_func_derivation X.F X.x (C.x_coord c) * rat_func_derivation X.F (C.x_coord c) X.x = 1 := by
      rw [mul_comm]
      exact (C.normalized_derivation_mul_eq_one (.inl c)).2
    have standard_coordinate_data : (C.valuation_comparison_of_linear_forms (.inl c)).triv k f = aevalAeval (C.x_coord c) (C.affine_y c) N := by
      change f * (C.regular_away_from_pole_criterion c ^ s.σ.eight_times_genus_sub_one * rat_func_derivation X.F (C.x_coord c) X.x) ^ k = _
      have he := hN.eq
      rw [mul_pow, ← pow_mul, mul_comm s.σ.eight_times_genus_sub_one k, ← mul_assoc]
      change f * C.regular_away_from_pole_criterion c ^ (k * (8 * s.σ.g - 8)) * _ = _
      rw [← he, mul_assoc, ← mul_pow]
      exact (congrArg (_ * · ^ k) hd).trans (by rw [one_pow, mul_one])
    rw [standard_coordinate_data]
    refine (Frame.local_value_condition_aeval_aeval (C.affine_y_local_value_condition (.inl c)) hN.of_forall_coeff_eval).mono ?_
    unfold WeightedBasisData.j_invariant_height_bound ValuativeRankOneBounds.eight_times_genus_sub_one
    exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  · refine Frame.order_of_parameter_difference X.exists_seq_lift_with_algebraic_extension X.L X.transcendental (Λ := polynomial_of_indexed_coefficients (FramePoleData.cross_ratio C.a) w)
      rfl ?_ (C.finite_place_parameter_difference w) hf
    refine (nat_degree_indexed_polynomial_le_1 _ w).trans ?_
    rw [Fintype.card_fin]
    unfold WeightedBasisData.j_invariant_height_bound
    omega

theorem genus_height_bound_3 (hT : FramePoleHypotheses) (k : ℕ) :
    (C.presentation_relation hT).BoundedSectionFrames (X.exists_etale_factorization_1 k) k (s.σ.eight_times_genus_sub_one * s.β.d) (k * s.j_invariant_height_bound) :=
  ⟨C.linear_forms_degree_le, fun η _ hf => C.local_value_condition_triv η hf⟩

theorem transformed_coordinate_estimate {f : chart_finite_index s.σ.g → X.K} (hf : ∀ i, f i ∈ X.exists_etale_factorization_1 i.1.1) (η : s.polynomial_family_index_1)
    (c : dimension_indexed_polynomial_indices s.σ.g) :
    (C.valuation_comparison_of_linear_forms η).local_value_condition ((8 * s.σ.eight_times_genus_sub_one + 2) * s.j_invariant_height_bound) (C.transformed_coordinate_bound f η c) := by
  have hp : 1 ≤ s.j_invariant_height_bound := by
    unfold WeightedBasisData.j_invariant_height_bound
    have := C.two_le
    omega
  have hw : 1 ≤ 8 * s.σ.eight_times_genus_sub_one + 2 := by omega
  rcases c with i | b
  · refine (C.local_value_condition_triv η (hf i)).mono (Nat.mul_le_mul_right _ ?_)
    exact (Finset.mem_Icc.1 i.1.2).2
  · cases b
    · exact (C.affine_y_local_value_condition η).mono (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)))
    · exact (C.local_value_frame_pole η).mono (Nat.le_mul_of_pos_left _ (by omega))

end LocalPolynomialData

end w_arith.scalar_extension_condition_1
