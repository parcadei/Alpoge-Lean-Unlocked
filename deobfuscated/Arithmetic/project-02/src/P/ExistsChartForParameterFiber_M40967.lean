import P.PrimeIdealExtensionStep_M33728

noncomputable section
namespace w_arith.UniformTestBounds.ValuationExtensions
open has_bounded_polynomial_representation.V IsLocalRing Polynomial IntermediateField Module ValuationRestriction_5
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [Mie_100 K L]
  {W : ValuationSubring K} [H : BlockMatrixModel W] {f x y z : L} {U U' : ValuationSubring L} {b b' : PolynomialIdentityWitness L W} {V : ValuationExtensionWithFrame L W}
  {m : ℕ} {Q : Fin m → PadicComplexValuation K L} (ν : TranscendentalPlaceData W f Q)

theorem ord_div {k F : Type} [Field k] [Field F] [Algebra k F] (P : PadicComplexValuation k F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    P.valuation_pow_degree_le_of_total_degree_le (x / y) = P.valuation_pow_degree_le_of_total_degree_le x - P.valuation_pow_degree_le_of_total_degree_le y := by
  rw [eq_sub_iff_add_eq, ← P.valuation_exponent_mul (div_ne_zero hx hy) hy, div_mul_cancel₀ _ hy]

theorem valuation_exponent_congr {k F : Type} [Field k] [Field F] [Algebra k F] {P : PadicComplexValuation k F} {x y : F} (h : P.1 x = P.1 y) :
    P.valuation_pow_degree_le_of_total_degree_le x = P.valuation_pow_degree_le_of_total_degree_le y := by rw [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le, h, PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le]

def exists_chart_for_parameter_fiber (z : L) (b : PolynomialIdentityWitness L W) (G h : K[X][Y]) : AnalyticLocalSection K L m :=
  ⟨f, z, G, h, if e : ∃ j, ν.sum_abs_log_finite_places_le j = b then some e.choose else none⟩

theorem fiber_index_eq_some_iff {G h : K[X][Y]} {j} : (exists_chart_for_parameter_fiber ν z b G h).sum_abs_log_finite_places_le = some j ↔ ν.sum_abs_log_finite_places_le j = b := by
  simp only [exists_chart_for_parameter_fiber]
  split_ifs with e
  · rw [Option.some_inj]
    exact ⟨fun i => i ▸ e.choose_spec, fun i => ν.inj (e.choose_spec.trans i.symm)⟩
  · exact iff_of_false (by simp) fun i => e ⟨j, i⟩

theorem place_eq_of_coordinate_eq (hb : b.1 ∈ exists_bounded_irreducible_cover W f) {j} (e : b.exists_column_choice_for_det_product f = (ν.sum_abs_log_finite_places_le j).exists_column_choice_for_det_product f) : ν.sum_abs_log_finite_places_le j = b :=
  (only ν (ν.coordinate_mem j) (ν.off j) hb e).symm

theorem valuation_exponent_eq_one (T : ν.IsMeromorphicUnitAtCusp) (s : b ∈ ν.N ∨ b ∈ Set.range ν.sum_abs_log_finite_places_le) (hb : b.1 ∈ exists_bounded_irreducible_cover W f) {a : W}
    (h : b.ring.valuation (f - algebraMap K L a) < 1) : b.2.valuation_pow_degree_le_of_total_degree_le (b.1.dist_le_of_rare_residue_error (f - algebraMap K L a)) = 1 := by
  obtain ⟨a', h1, h2⟩ := T.1 b s
  rwa [residue_sub_algebra_map_eq hb.1 (a' := ⟨a', (W.valuation_le_one_iff _).1 h1.le⟩) (composite_valuation_lt_one_iff.1 h).2 (uniformizer_properties h2).2.2]

theorem sub_algebra_map_ev_mem_and_val_lt_one (T : ν.IsMeromorphicUnitAtCusp) (hr : f ∈ b.ring) {j} (e : ν.sum_abs_log_finite_places_le j = b) :
    exists_column_choice_for_det_product W f (exists_etale_factorization_1 W (Q j)) = b.exists_column_choice_for_det_product f ∧ f - algebraMap K L ((Q j).ev f) ∈ b.exists_column_choice_for_det_product f ∧
      (Q j).1 (f - algebraMap K L ((Q j).ev f)) < 1 ∧ b.2.valuation_pow_degree_le_of_total_degree_le (b.1.dist_le_of_rare_residue_error (f - algebraMap K L ((Q j).ev f))) = 1 := by
  subst e
  have m := approximation_le_column_bound ν.tr (uniform_frame_bounds_of_polynomial_identity _) hr mem_approximation_ring
  obtain ⟨h1, h2, h3⟩ := sub_algebra_map_ev_mem_and_valuation_lt_one ν.tr hr (ν.centre j).symm m
  exact ⟨(ν.centre j).symm, h1, h2,
    valuation_exponent_eq_one ν T (.inr ⟨j, rfl⟩) (ν.coordinate_mem j) (a := ⟨_, (valuation_le_one_and_ev_mem ν.tr (ν.centre j).symm m).2⟩) h3⟩

theorem meromorphic_unit_branch_identity (T : ν.IsMeromorphicUnitAtCusp) (hb : b.1 ∈ exists_bounded_irreducible_cover W f) (hr : f ∈ b.ring) (G h : K[X][Y]) :
    (∀ P, exists_column_choice_for_det_product W f (exists_etale_factorization_1 W P) = b.exists_column_choice_for_det_product f → P.valuation_pow_degree_le_of_total_degree_le ((exists_chart_for_parameter_fiber ν z b G h).alg_hom_eq_of_separable_pow Q) = (∑ j, field_range_le_of_ratios_generate (Q j)) P) ∧
    ∀ b' : PolynomialIdentityWitness L W, b'.1 ∈ exists_bounded_irreducible_cover W f → b'.exists_column_choice_for_det_product f = b.exists_column_choice_for_det_product f → b'.1.dist_le_of_rare_residue_error ((exists_chart_for_parameter_fiber ν z b G h).alg_hom_eq_of_separable_pow Q) ≠ 0 ∧
      b'.2.valuation_pow_degree_le_of_total_degree_le (b'.1.dist_le_of_rare_residue_error ((exists_chart_for_parameter_fiber ν z b G h).alg_hom_eq_of_separable_pow Q)) = ∑ j, if ν.sum_abs_log_finite_places_le j = b' then 1 else 0 := by
  have shifted_commutator_sandwich_eq_zero {P j} (e : exists_column_choice_for_det_product W f (exists_etale_factorization_1 W P) = b.exists_column_choice_for_det_product f) (i : Q j = P) : ν.sum_abs_log_finite_places_le j = b :=
    place_eq_of_coordinate_eq ν hb (by rw [ν.centre, i, e])
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply]
  cases hm : (exists_chart_for_parameter_fiber ν z b G h).sum_abs_log_finite_places_le with
  | none =>
    have n (j) : ν.sum_abs_log_finite_places_le j ≠ b := fun i => by simp [(fiber_index_eq_some_iff ν).2 i] at hm
    simp only [AnalyticLocalSection.alg_hom_eq_of_separable_pow, hm, Option.elim, ValuationExtensionWithFrame.pow_succ_le_sup]
    refine ⟨fun P e => ?_, fun b' _ e => ⟨one_ne_zero, ?_⟩⟩
    · rw [Finset.sum_eq_zero fun j _ => if_neg fun i => n j (shifted_commutator_sandwich_eq_zero e i)]; simp [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le]
    · rw [Finset.sum_eq_zero fun j _ => if_neg fun i => n j (place_eq_of_coordinate_eq ν hb (by rw [i, e]))]; simp [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le]
  | some j =>
    have i := (fiber_index_eq_some_iff ν).1 hm
    obtain ⟨h1, h2, h3, h4⟩ := sub_algebra_map_ev_mem_and_val_lt_one ν T hr i
    obtain ⟨h5, abv_100⟩ := ((H.h.exists_theta_mem_mul_with_smul_identity K L W H.rat f m Q ν).2 b hb (i ▸ ν.off j) _ h1).2 _ h2 h4 h3
    rw [show (exists_chart_for_parameter_fiber ν z b G h).alg_hom_eq_of_separable_pow Q = f - algebraMap K L ((Q j).ev f) by rw [AnalyticLocalSection.alg_hom_eq_of_separable_pow, hm]; rfl]
    refine ⟨fun P e => ?_, fun b' hb' e => ?_⟩
    · rw [Finset.sum_eq_single j (fun j' _ n => if_neg fun i' => n (ν.inj ((shifted_commutator_sandwich_eq_zero e i').trans i.symm))) (by simp)]
      split_ifs with s
      · exact s ▸ h5
      · rw [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le, (valuation_le_one_and_ev_mem ν.tr e h2).1.antisymm (not_lt.1 fun l => s (abv_100 P e l).symm)]; simp
    · obtain rfl := only ν hb (i ▸ ν.off j) hb' e
      rw [Finset.sum_eq_single j (fun j' _ n => if_neg fun i' => n (ν.inj (i'.trans i.symm))) (by simp), if_pos i]
      exact ⟨(uniformizer_properties h4).1, h4⟩

structure GeneralPosition_1 (d : Derivation K L L) (C : Isr_100 K L) (O : Subring L) (l : L) : Prop where
  ne : l ≠ 0
  tangent_finrank_eq_trdeg_of_adjoin_eq_top : ∀ P, exists_column_choice_for_det_product W f (exists_etale_factorization_1 W P) = O → P.valuation_pow_degree_le_of_total_degree_le l = -(C + ∑ j, field_range_le_of_ratios_generate (Q j) : Isr_100 K L) P
  closed : ∀ b : PolynomialIdentityWitness L W, b.1 ∈ exists_bounded_irreducible_cover W f → b.exists_column_choice_for_det_product f = O → ∀ x δ, residue_derivation_compatible d x b.1 δ → b.1.dist_le_of_rare_residue_error (l / d x) ≠ 0 ∧
    b.2.valuation_pow_degree_le_of_total_degree_le (b.1.dist_le_of_rare_residue_error (l / d x)) = b.2.valuation_pow_degree_le_of_total_degree_le (δ b.2.u) - (if b ∈ ν.N then 1 else 0) - ∑ j, if ν.sum_abs_log_finite_places_le j = b then 1 else 0

variable {a : W} {G h p : K[X][Y]} (c : SmoothMonicPlaneFrame f z b a G h) {d : Derivation K L L}
include c ν

theorem valuation_derivative_ratio_eq {P : PadicComplexValuation K L} (e : exists_column_choice_for_det_product W f (exists_etale_factorization_1 W P) = b.exists_column_choice_for_det_product f) :
    P.1 (d f / aevalAeval f z (derivative G)) = P.1 (d P.u) := by
  have l := approximation_le_column_bound ν.tr (uniform_frame_bounds_of_polynomial_identity b) c.exists_fraction_of_adjoin_eq
  have f1 := (valuation_le_one_and_ev_mem ν.tr e (l mem_approximation_ring)).1
  have u : P.1 (aevalAeval f z h) = 1 := (valuation_le_one_and_ev_mem ν.tr e (c.aeval_aeval_mem_generated_ring ν.tr c.hmem)).1.antisymm (not_lt.1 fun i =>
    (general_position_valuation_estimate ν.tr (uniform_section_frame_of_valuation W P) (uniform_frame_bounds_of_polynomial_identity b) e (e ▸ c.aeval_aeval_mem_generated_ring ν.tr c.hmem) (valuation_lt_one_of_extension_1 i)).ne c.hunit)
  have key (y) (hy : ∀ P : PadicComplexValuation K L, P.1 f ≤ 1 → P.1 y ≤ 1) : aevalAeval f z h * y ∈ gen (⊤ : Subring K) {f, z} := by
    rcases eq_or_ne y 0 with rfl | frame_residual
    · simp
    obtain ⟨μ, mu_ne_zero, -, m⟩ := eval_weighted_homogeneous_scale (W := W) ν.tr frame_residual hy
    have := mul_mem (coordinate_condition_of_subfield_le le_top le_rfl (c.denom _ m)) (algebra_map_mem_gen_1 (Subring.mem_top μ))
    rwa [mul_assoc, div_mul_cancel₀ _ (by simpa)] at this
  refine tangent_finrank_eq_trdeg_of_adjoin_eq_top c.eqn ν.tr d P f1 (valuation_le_one_and_ev_mem ν.tr e (l c.mem)).1 fun x hx => ?_
  have := finite_dimensional_adjoin_transcendental ν.tr
  obtain ⟨s, hs⟩ := exists_polynomial_fraction_unit_denominator ν.tr inferInstance
  have reg (q : L → K[X]) (P : PadicComplexValuation K L) (i : P.1 f ≤ 1) : P.1 (∑ g ∈ s, aeval f (q g) * g) ≤ 1 :=
    P.1.map_sum_le fun g hg => (map_mul _ _ _).trans_le (mul_le_one' (valuation_aeval_le_one_of_le_one_1 P i _) ((hs P i).1 g hg))
  obtain ⟨q, q', shifted_commutator_sandwich_eq_zero, mul_106⟩ := (hs P f1).2 x hx
  exact ⟨_, key _ (reg q'), by rw [map_mul, u, shifted_commutator_sandwich_eq_zero, one_mul], by rw [mul_assoc, mul_comm _ x, mul_106]; exact key _ (reg q)⟩

theorem branch_derivative_ratio (hd : d ≠ 0) (hb : b'.1 ∈ exists_bounded_irreducible_cover W f) (e : b'.exists_column_choice_for_det_product f = b.exists_column_choice_for_det_product f) {δ} (D : residue_derivation_compatible d x b'.1 δ) :
    b'.1.dist_le_of_rare_residue_error (aevalAeval f z (derivative G)) ≠ 0 ∧
      b'.2.valuation_pow_degree_le_of_total_degree_le (δ (b'.1.dist_le_of_rare_residue_error f) / b'.1.dist_le_of_rare_residue_error (aevalAeval f z (derivative G))) =
      b'.2.valuation_pow_degree_le_of_total_degree_le (δ b'.2.u) - if b' ∈ ν.N then 1 else 0 := by
  have pair_eq_code_of_equality := shifted_factor_product_ne_zero D.1 (period_uniformization_eq hb)
  by_cases n : b ∈ ν.N
  · obtain ⟨h1, h2, h3⟩ := (prime_ideal_extension_step ν c hd n).2 b' hb e.symm
    have := valuation_exponent_congr (valuation_derivative_uniformizer_1 D.1 _ h2).2
    rw [residue_sub_algebra_map hb.1, map_sub, δ.map_algebraMap, sub_zero] at this
    exact ⟨(uniformizer_properties h1).1, by rw [ord_div _ pair_eq_code_of_equality (uniformizer_properties h1).1, this, h1, if_pos h3]⟩
  · obtain rfl := only ν c.on n hb e
    have u := (valuation_eq_one_iff_residue_unit.1 (valuation_coordinate_derivative_eq_one ν c n)).2
    have k := congrArg b'.2.1 (eq_neg_of_add_eq_zero_left (derivation_aeval_relation ν c hb D))
    rw [Valuation.map_neg, map_mul, map_mul, u, one_mul, (valuation_derivative_uniformizer_1 D.1 _ c.one).2] at k
    have frame_residual : b'.1.dist_le_of_rare_residue_error (aevalAeval f z (derivative G)) ≠ 0 := fun i => pair_eq_code_of_equality (by rw [i] at k; simpa using k)
    refine ⟨frame_residual, ?_⟩
    rw [if_neg n, sub_zero]
    exact valuation_exponent_congr (by rw [map_div₀, k, mul_div_cancel_left₀ _ (by simpa)])

theorem chart_order_estimate (T : ν.IsMeromorphicUnitAtCusp) (hd : d ≠ 0) {C : Isr_100 K L} (hC : frame_valuation_condition_1 d C) :
    GeneralPosition_1 ν d C (b.exists_column_choice_for_det_product f) ((exists_chart_for_parameter_fiber ν z b G h).log_abs_eq_neg_weight_mul_ord Q d) := by
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := meromorphic_unit_branch_identity (z := z) ν T c.on c.exists_fraction_of_adjoin_eq G h
  have el : (exists_chart_for_parameter_fiber ν z b G h).log_abs_eq_neg_weight_mul_ord Q d = d f / aevalAeval f z (derivative G) / (exists_chart_for_parameter_fiber ν z b G h).alg_hom_eq_of_separable_pow Q :=
    (div_div _ _ _).symm
  rw [el]
  generalize (exists_chart_for_parameter_fiber ν z b G h).alg_hom_eq_of_separable_pow Q = ε at shifted_commutator_sandwich_eq_zero mul_106
  have ε0 : ε ≠ 0 := fun i => (mul_106 b c.on rfl).1 (i ▸ b.1.ad_mul_vec_eq_zero_map)
  have exists_theta_ne_zero := div_ne_zero (shifted_factor_product_ne_zero hd ν.tr) (aeval_derivative_ne_zero_1 c.eqn ν.tr)
  refine ⟨div_ne_zero exists_theta_ne_zero ε0, fun P e => ?_, fun b' hb e x δ D => ?_⟩
  · rw [ord_div _ exists_theta_ne_zero ε0, shifted_commutator_sandwich_eq_zero P e, valuation_exponent_congr (valuation_derivative_ratio_eq ν c e), Finsupp.add_apply, hC P]; ring
  · obtain ⟨frame_residual, h1⟩ := branch_derivative_ratio ν c hd hb e D
    obtain ⟨e0, h2⟩ := mul_106 b' hb e
    obtain ⟨f1, f2⟩ := D.2 f hb.1
    have mixed_anticommutator_eq_scaled_delta := b'.1.residue_ne_zero_iff_valuation_eq_one.1 frame_residual
    have n := div_ne_zero (shifted_factor_product_ne_zero D.1 (period_uniformization_eq hb)) frame_residual
    rw [div_right_comm _ ε, div_right_comm _ _ (d x), b'.1.reduction_div_of_unit (by rwa [← valuation_le_iff_inv_mul_mem_comap, map_div₀, mixed_anticommutator_eq_scaled_delta, div_one, valuation_le_iff_inv_mul_mem_comap])
      (b'.1.residue_ne_zero_iff_valuation_eq_one.1 e0), b'.1.reduction_div_of_unit f1 mixed_anticommutator_eq_scaled_delta, f2, ord_div _ n e0, h1, h2]
    exact ⟨div_ne_zero n e0, rfl⟩

end w_arith.UniformTestBounds.ValuationExtensions
