module
public import P.DifferenceEqSumSelfPairings_M51528
public import P.IntegrableOnPositiveRay_M54974

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100

open Ari_102 Ari_102.PrimeLocalAnalysis com_125.Field ExtendedRiemannHypothesis_1.Sub_100.Closed_1

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PrimeIdealModel 𝔽 O M P 𝔓} {n n' : B.T.toCommensurableSublatticeFamily.X}

private theorem origin_mem_unit_cone_1 (T : Ari_102.Closed_1) : T.o ∈ T.C Unit :=
  T.matrix_card_le Unit (by simpa only [Ari_102.Closed_1.pow_unit_1] using T.mem_valuation_subring_of_is_integral_2 Unit)

private theorem trivial_reduction_scale {T : Ari_102.Closed_1} {Λ : T.Sub Unit} (h : TrivialPolynomialReduction T Λ) (t : ℝ) : TrivialPolynomialReduction T (T.exists_uniform_valuation_bound_of_is_algebraic t Λ) := by
  obtain ⟨hL, φ, h1, h2⟩ := h
  have ho := origin_mem_unit_cone_1 T
  have hΛ := T.matrix_card_le Unit hL
  have hlo : T.exists_uniform_valuation_bound_of_is_algebraic (φ + |t|) T.o ≤ T.exists_uniform_valuation_bound_of_is_algebraic t Λ :=
    calc T.exists_uniform_valuation_bound_of_is_algebraic (φ + |t|) T.o ≤ T.exists_uniform_valuation_bound_of_is_algebraic (t + φ) T.o :=
          Ari_102.Closed_1.span_power_bound_antitone_1 (by linarith [le_abs_self t, neg_abs_le t]) ho
      _ = T.exists_uniform_valuation_bound_of_is_algebraic t (T.exists_uniform_valuation_bound_of_is_algebraic φ T.o) := Ari_102.Closed_1.matrix_pow_prod_add_single _ _ ho
      _ ≤ T.exists_uniform_valuation_bound_of_is_algebraic t Λ := (Ari_102.Closed_1.transform_le_transform_iff t (T.iterate_mem_ratio_closure _ _ ho) hΛ).2 h1
  have height_linear_forms_le : T.exists_uniform_valuation_bound_of_is_algebraic t Λ ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-(φ + |t|)) T.o :=
    calc T.exists_uniform_valuation_bound_of_is_algebraic t Λ ≤ T.exists_uniform_valuation_bound_of_is_algebraic t (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) T.o) := (Ari_102.Closed_1.transform_le_transform_iff t hΛ (T.iterate_mem_ratio_closure _ _ ho)).2 h2
      _ = T.exists_uniform_valuation_bound_of_is_algebraic (t + -φ) T.o := (Ari_102.Closed_1.matrix_pow_prod_add_single _ _ ho).symm
      _ ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-(φ + |t|)) T.o := Ari_102.Closed_1.span_power_bound_antitone_1 (by linarith [le_abs_self t, neg_abs_le t]) ho
  exact ⟨Ari_102.Closed_1.transform_mem_of_mem t hL, φ + |t|, hlo, height_linear_forms_le⟩

private theorem trivial_reduction_inf {T : Ari_102.Closed_1} {Λ Λ' : T.Sub Unit} (h : TrivialPolynomialReduction T Λ) (h' : TrivialPolynomialReduction T Λ') :
    TrivialPolynomialReduction T (Λ ⊓ Λ') := by
  obtain ⟨hL, φ, h1, h2⟩ := h
  obtain ⟨hL', φ', h_loc_21736, -⟩ := h'
  have ho := origin_mem_unit_cone_1 T
  exact ⟨(T.L Unit).inf_mem hL hL', max φ φ',
    le_inf ((Ari_102.Closed_1.span_power_bound_antitone_1 (le_max_left φ φ') ho).trans h1)
      ((Ari_102.Closed_1.span_power_bound_antitone_1 (le_max_right φ φ') ho).trans h_loc_21736),
    inf_le_left.trans (h2.trans (Ari_102.Closed_1.span_power_bound_antitone_1 (neg_le_neg (le_max_left φ φ')) ho))⟩

private def lift_of_trivial_reduction {Λ : B.T.Sub Unit} (h : TrivialPolynomialReduction B.T Λ) (w : M.F) : B.T.toCommensurableSublatticeFamily.X :=
  trdeg_of_independent_coordinate_polynomials h ((B.prime_condition_change_point Λ h).exists_alg_closed_valuation_extension.filtration_point w)

private theorem filtration_point_change_eq {Λ : B.T.Sub Unit} (h : TrivialPolynomialReduction B.T Λ) (w : M.F) :
    (lift_of_trivial_reduction h w).pt.1 = ((B.prime_condition_change_point Λ h).exists_alg_closed_valuation_extension.filtration_point w).pt.1 := by
  unfold lift_of_trivial_reduction
  exact change_point_fst h _

private theorem filtration_point_lift_eq {Λ : B.T.Sub Unit} (h : TrivialPolynomialReduction B.T Λ) {w : M.F}
    (hw : (Set.range w.step).Finite) :
    IsLUB (Set.range fun β : ℝ => B.T.exists_uniform_valuation_bound_of_is_algebraic (-β) (reduce_submodule h (B.disjoint_average_norm_dist_bounds (w.step β))))
      ((B.prime_condition_change_point Λ h).exists_alg_closed_valuation_extension.filtration_point w).pt.1 :=
  (B.prime_condition_change_point Λ h).exists_alg_closed_valuation_extension.finite_range_condition w hw

private theorem trivial_lift_bound {Λ : B.T.Sub Unit} (h : TrivialPolynomialReduction B.T Λ) {w : M.F} (hw : (Set.range w.step).Finite)
    {E : ℝ} (hE : norm_sq_mul_pow_le_sum_of_squares h ≤ E) :
    IsLUB (Set.range fun β : ℝ => B.T.exists_uniform_valuation_bound_of_is_algebraic (-β) (Λ ⊓ B.T.exists_uniform_valuation_bound_of_is_algebraic (-E) (B.disjoint_average_norm_dist_bounds (w.step β)))) (lift_of_trivial_reduction h w).pt.1 := by
  have e : ∀ β, reduce_submodule h (B.disjoint_average_norm_dist_bounds (w.step β)) = Λ ⊓ B.T.exists_uniform_valuation_bound_of_is_algebraic (-E) (B.disjoint_average_norm_dist_bounds (w.step β)) := fun β => by
    rw [← pow_inf_eq_reduce h (B.prime_congruence_1 _).1 hE, Ari_102.Closed_1.pow_unit_1]
  rw [filtration_point_change_eq]
  simp only [← e]
  exact filtration_point_lift_eq h hw

private theorem projection_weight_add {Λ : B.T.Sub Unit} (h : TrivialPolynomialReduction B.T Λ) (w : M.F) :
    B.T.toCommensurableSublatticeFamily.compact_chart_density_gluing (lift_of_trivial_reduction h w).pt.1 = B.T.toCommensurableSublatticeFamily.compact_chart_density_gluing Λ + w.mul_volume_ball_le_lintegral_of_circle_average := by
  have h1 : (B.T.prime_condition_change_point Λ h).toCommensurableSublatticeFamily.compact_chart_density_gluing ((B.prime_condition_change_point Λ h).exists_alg_closed_valuation_extension.filtration_point w).pt.1 = w.mul_volume_ball_le_lintegral_of_circle_average :=
    (B.prime_condition_change_point Λ h).exists_alg_closed_valuation_extension.filtration_point_value w
  rw [chart_density_difference h ((B.prime_condition_change_point Λ h).exists_alg_closed_valuation_extension.filtration_point w).pt.2] at h1
  simp only [Fintype.card_unit, Nat.cast_one, one_mul] at h1
  rw [filtration_point_change_eq]
  linarith

private theorem trivial_reduction_lift_mono {Λ₁ Λ₂ : B.T.Sub Unit} (h₁ : TrivialPolynomialReduction B.T Λ₁) (h₂ : TrivialPolynomialReduction B.T Λ₂) (hle : Λ₁ ≤ Λ₂)
    {w : M.F} (hw : (Set.range w.step).Finite) : (lift_of_trivial_reduction h₁ w).pt.1 ≤ (lift_of_trivial_reduction h₂ w).pt.1 := by
  have l₂ := trivial_lift_bound h₂ hw (le_max_right (norm_sq_mul_pow_le_sum_of_squares h₁) (norm_sq_mul_pow_le_sum_of_squares h₂))
  refine (trivial_lift_bound h₁ hw (le_max_left (norm_sq_mul_pow_le_sum_of_squares h₁) (norm_sq_mul_pow_le_sum_of_squares h₂))).2 ?_
  rintro _ ⟨β, rfl⟩
  refine le_trans ?_ (l₂.1 ⟨β, rfl⟩)
  have hX := B.T.iterate_mem_ratio_closure (-max (norm_sq_mul_pow_le_sum_of_squares h₁) (norm_sq_mul_pow_le_sum_of_squares h₂)) _ (B.prime_congruence_1 (w.step β)).1.1
  exact (Ari_102.Closed_1.transform_le_transform_iff (-β) ((B.T.C Unit).inf_mem (B.T.matrix_card_le Unit h₁.1) hX)
    ((B.T.C Unit).inf_mem (B.T.matrix_card_le Unit h₂.1) hX)).2 (inf_le_inf_right _ hle)

private theorem filtration_inf_shift (t β E : ℝ) {Λ S : B.T.Sub Unit} (hΛ : Λ ∈ B.T.C Unit) (hS : S ∈ B.T.C Unit) :
    B.T.exists_uniform_valuation_bound_of_is_algebraic t (B.T.exists_uniform_valuation_bound_of_is_algebraic (-β) (Λ ⊓ B.T.exists_uniform_valuation_bound_of_is_algebraic (-(E + t)) S)) = B.T.exists_uniform_valuation_bound_of_is_algebraic (-β) (B.T.exists_uniform_valuation_bound_of_is_algebraic t Λ ⊓ B.T.exists_uniform_valuation_bound_of_is_algebraic (-E) S) := by
  have hX : Λ ⊓ B.T.exists_uniform_valuation_bound_of_is_algebraic (-(E + t)) S ∈ B.T.C Unit := (B.T.C Unit).inf_mem hΛ (B.T.iterate_mem_ratio_closure _ S hS)
  rw [← Ari_102.Closed_1.matrix_pow_prod_add_single _ _ hX, show t + -β = -β + t by ring, Ari_102.Closed_1.matrix_pow_prod_add_single _ _ hX,
    Ari_102.Closed_1.shift_inf _ hΛ (B.T.iterate_mem_ratio_closure _ S hS), ← Ari_102.Closed_1.matrix_pow_prod_add_single _ _ hS, show t + -(E + t) = -E by ring]

private theorem lift_scale_point {Λ : B.T.Sub Unit} (h : TrivialPolynomialReduction B.T Λ) (t : ℝ) (ht : TrivialPolynomialReduction B.T (B.T.exists_uniform_valuation_bound_of_is_algebraic t Λ))
    {w : M.F} (hw : (Set.range w.step).Finite) : (lift_of_trivial_reduction ht w).pt.1 = B.T.exists_uniform_valuation_bound_of_is_algebraic t (lift_of_trivial_reduction h w).pt.1 := by
  obtain ⟨E, hE, hle_121⟩ : ∃ E, norm_sq_mul_pow_le_sum_of_squares ht ≤ E ∧ norm_sq_mul_pow_le_sum_of_squares h ≤ E + t :=
    ⟨norm_sq_mul_pow_le_sum_of_squares ht + norm_sq_mul_pow_le_sum_of_squares h + |t|, by linarith [reduction_bound_nonneg h, abs_nonneg t],
      by linarith [reduction_bound_nonneg ht, neg_abs_le t]⟩
  have lt := trivial_lift_bound ht hw hE
  have l := trivial_lift_bound h hw hle_121
  have hΛ := B.T.matrix_card_le Unit h.1
  have hS : ∀ β, B.disjoint_average_norm_dist_bounds (w.step β) ∈ B.T.C Unit := fun β => (B.prime_congruence_1 _).1.1
  have hf : ∀ β, B.T.exists_uniform_valuation_bound_of_is_algebraic (-β) (Λ ⊓ B.T.exists_uniform_valuation_bound_of_is_algebraic (-(E + t)) (B.disjoint_average_norm_dist_bounds (w.step β))) ∈ B.T.C Unit := fun β =>
    B.T.iterate_mem_ratio_closure _ _ ((B.T.C Unit).inf_mem hΛ (B.T.iterate_mem_ratio_closure _ _ (hS β)))
  have hU := B.T.matrix_card_le Unit (lift_of_trivial_reduction h w).pt.2
  have hU' := B.T.matrix_card_le Unit (lift_of_trivial_reduction ht w).pt.2
  apply le_antisymm
  · apply lt.2
    rintro _ ⟨β, rfl⟩
    dsimp only
    rw [← filtration_inf_shift t β E hΛ (hS β)]
    exact (Ari_102.Closed_1.transform_le_transform_iff t (hf β) hU).2 (l.1 ⟨β, rfl⟩)
  · have h1 : (lift_of_trivial_reduction h w).pt.1 ≤ B.T.exists_uniform_valuation_bound_of_is_algebraic (-t) (lift_of_trivial_reduction ht w).pt.1 := by
      apply l.2
      rintro _ ⟨β, rfl⟩
      dsimp only
      have hb := lt.1 ⟨β, rfl⟩
      dsimp only at hb
      rw [← filtration_inf_shift t β E hΛ (hS β)] at hb
      have e : B.T.exists_uniform_valuation_bound_of_is_algebraic (-t) (B.T.exists_uniform_valuation_bound_of_is_algebraic t (B.T.exists_uniform_valuation_bound_of_is_algebraic (-β) (Λ ⊓ B.T.exists_uniform_valuation_bound_of_is_algebraic (-(E + t)) (B.disjoint_average_norm_dist_bounds (w.step β))))) =
          B.T.exists_uniform_valuation_bound_of_is_algebraic (-β) (Λ ⊓ B.T.exists_uniform_valuation_bound_of_is_algebraic (-(E + t)) (B.disjoint_average_norm_dist_bounds (w.step β))) := by
        rw [← Ari_102.Closed_1.matrix_pow_prod_add_single _ _ (hf β), neg_add_cancel, Ari_102.Closed_1.zero_stage_eq_self (hf β)]
      rw [← e]
      exact (Ari_102.Closed_1.transform_le_transform_iff (-t) (B.T.iterate_mem_ratio_closure _ _ (hf β)) hU').2 hb
    calc B.T.exists_uniform_valuation_bound_of_is_algebraic t (lift_of_trivial_reduction h w).pt.1 ≤ B.T.exists_uniform_valuation_bound_of_is_algebraic t (B.T.exists_uniform_valuation_bound_of_is_algebraic (-t) (lift_of_trivial_reduction ht w).pt.1) :=
          (Ari_102.Closed_1.transform_le_transform_iff t hU (B.T.iterate_mem_ratio_closure _ _ hU')).2 h1
      _ = (lift_of_trivial_reduction ht w).pt.1 := by
          rw [← Ari_102.Closed_1.matrix_pow_prod_add_single _ _ hU', add_neg_cancel, Ari_102.Closed_1.zero_stage_eq_self hU']

private theorem lift_distance_le {x x' : B.T.toCommensurableSublatticeFamily.X} (hx : TrivialPolynomialReduction B.T x.pt.1) (hx' : TrivialPolynomialReduction B.T x'.pt.1)
    {w : M.F} (hw : (Set.range w.step).Finite) (r : ℝ) :
    ProjectiveKobayashiChain.exists_monic_annihilator_of_commute (lift_of_trivial_reduction hx w) (lift_of_trivial_reduction hx' w) r ≤ ProjectiveKobayashiChain.exists_monic_annihilator_of_commute x x' r := by
  have h_loc_20222 : ∀ A : B.T.L Unit, (ShiftedValuedLattice.shift r A).1 = B.T.exists_uniform_valuation_bound_of_is_algebraic (-r) A.1 := fun A => by
    rw [B.T.matrix_family_identity, neg_neg]
    rfl
  have h'' := trivial_reduction_scale hx' (-r)
  have h0 := trivial_reduction_inf hx h''
  have hb : ShiftedValuedLattice.shift r (lift_of_trivial_reduction hx' w).pt = (lift_of_trivial_reduction h'' w).pt :=
    Subtype.ext (by rw [h_loc_20222, lift_scale_point hx' (-r) h'' hw])
  have hca : (lift_of_trivial_reduction h0 w).pt ≤ (lift_of_trivial_reduction hx w).pt := trivial_reduction_lift_mono h0 hx inf_le_left hw
  have hcb : (lift_of_trivial_reduction h0 w).pt ≤ (lift_of_trivial_reduction h'' w).pt := trivial_reduction_lift_mono h0 h'' inf_le_right hw
  have wed_100 : ∀ A : B.T.L Unit, Con_101.val A = B.T.toCommensurableSublatticeFamily.compact_chart_density_gluing A.1 := fun A => rfl
  unfold ProjectiveKobayashiChain.exists_monic_annihilator_of_commute
  rw [hb]
  refine (Con_101.rel_antitone_right_1 _ hcb).trans (le_of_eq ?_)
  simp only [Con_101.rel]
  rw [inf_eq_right.2 hca]
  simp only [wed_100, Sublattice.coe_inf, projection_weight_add, h_loc_20222]
  ring

private theorem dist_lift_le {x x' : B.T.toCommensurableSublatticeFamily.X} (hx : TrivialPolynomialReduction B.T x.pt.1) (hx' : TrivialPolynomialReduction B.T x'.pt.1)
    {w : M.F} (hw : (Set.range w.step).Finite) : dist (lift_of_trivial_reduction hx w) (lift_of_trivial_reduction hx' w) ≤ dist x x' := by
  show ProjectiveKobayashiChain.chain_distance _ _ ≤ ProjectiveKobayashiChain.chain_distance _ _
  unfold ProjectiveKobayashiChain.chain_distance
  apply Real.sqrt_le_sqrt
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact MeasureTheory.setIntegral_mono_on
    ((ProjectiveKobayashiChain.integrable_on_positive_ray_2 _ _).add (ProjectiveKobayashiChain.integrable_on_positive_ray_2 _ _))
    ((ProjectiveKobayashiChain.integrable_on_positive_ray_2 _ _).add (ProjectiveKobayashiChain.integrable_on_positive_ray_2 _ _)) measurableSet_Ioi
    fun r _ => add_le_add (lift_distance_le hx hx' hw r) (lift_distance_le hx' hx hw r)

theorem dist_pairing_map_le (h : TrivialPolynomialReduction B.T n.pt.1) (h' : TrivialPolynomialReduction B.T n'.pt.1) (hn : B.exists_alg_closed_valuation_extension.compact_chart_density_gluing n = 0)
    (hn' : B.exists_alg_closed_valuation_extension.compact_chart_density_gluing n' = 0) (z : M.F) : dist (difference_eq_sum_self_pairings B n z) (difference_eq_sum_self_pairings B n' z) ≤ dist n n' := by
  have nonvanishing_on_closed_ball_of_frequently : IsClosed {w : M.F | dist (lift_of_trivial_reduction h w) (lift_of_trivial_reduction h' w) ≤ dist n n'} :=
    isClosed_le (((trdeg_of_independent_coordinate_polynomials h).continuous.comp (B.prime_condition_change_point _ h).exists_alg_closed_valuation_extension.continuous_val_1).dist
      ((trdeg_of_independent_coordinate_polynomials h').continuous.comp (B.prime_condition_change_point _ h').exists_alg_closed_valuation_extension.continuous_val_1)) continuous_const
  have szp_100 := (nonvanishing_on_closed_ball_of_frequently.closure_subset_iff (s := {w : M.F | (Set.range w.step).Finite})).2
    fun w hw => dist_lift_le h h' hw
  rw [Mri_100.dense_finite_range_filtrations.closure_eq] at szp_100
  rw [valuation_image_identity h, valuation_image_identity h']
  exact szp_100 (Set.mem_univ z.exists_maximal_ideal_of_valuation)

end ExtendedRiemannHypothesis_1.Sub_100
