module

public import P.SmallRangeSequence_M22798
public import P.GaloisFieldMeasureCondition_M09036
public import P.EquivariantApproximationCast_M20274
public import P.ExistsValuationAdaptedCoordinates_M82280
public import P.BoundedParameterSetFamily_M35002

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.ExtensionDistribution
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def galois_uniform_bound (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (c₁ cH : ℕ) : Prop :=
  ∀ (w : FlatUltrafilterModel L) (β : L ≃ₐ[ℚ] L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), w.finite_ball_scale_bound cH sc g sc.T →
    ∀ (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], nonnegative_function_family_bound sc.n a → g.is_ball_bound a → (∀ m μ, a m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ q → (q : ℝ) ≤ Real.exp sc.T →
      Nonempty (w.EquivariantApproximation sc.ω β q sc.n a (sc.T ^ cH) (g.β * sc.T ^ cH) (sc.T ^ c₁)⁻¹ (sc.T ^ (4 * c₁ + 4))⁻¹
        (sc.T ^ c₁)⁻¹)

structure ResidueDerivationData (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (c cH c'' c' : ℕ) (B : ℝ) : Prop where
  hc : 1 ≤ c
  hundred_le_thirtieth_power : 100 ≤ sc.T
  extension_set_le : w.extension_set_of_finset ^ 10 ≤ sc.T
  thin : w.parameter_size_condition sc.ω ⌊sc.lo⌋₊ (sc.T ^ cH)⁻¹
  valuation_identity : sc.lo = (⌊sc.lo⌋₊ : ℝ)
  scale_bounds_1 : sc.Y ≤ 2 * sc.lo
  one_le_bound : 1 ≤ B
  pow_le_lower_cutoff : B ^ c' ≤ sc.lo
  scale_pow_le_lambda : (B * sc.T) ^ c' ≤ sc.ω.Λ
  eval_fderiv_eq_sum : sc.e = (sc.T ^ c)⁻¹
  τ_eq : sc.τ = (sc.T ^ c'')⁻¹
  kernel_eq_sum : sc.G = B * sc.T ^ c''
  combined_constant_le : 2 * cH + 5 * c + 50 ≤ c''
  hc' : 21 * (c'' + c) ≤ c'

section
variable {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {c cH c'' c' : ℕ} {B : ℝ}

theorem ResidueDerivationData.elliptic_relation_descent (S : ResidueDerivationData w sc c cH c'' c' B) :
    (1 : ℝ) ≤ Fintype.card w.D ∧ (Fintype.card w.D : ℝ) ≤ w.extension_set_of_finset ∧ w.extension_set_of_finset ≤ sc.T := by
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_domain
  have hdc : (Fintype.card w.D : ℝ) ≤ w.extension_set_of_finset := w.card_domain_le_bound
  have hc1 : 1 ≤ w.extension_set_of_finset := exists_normalized_moment_derivative.trans hdc
  refine ⟨exists_normalized_moment_derivative, hdc, le_trans ?_ S.extension_set_le⟩
  calc w.extension_set_of_finset = w.extension_set_of_finset ^ 1 := (pow_one _).symm
    _ ≤ w.extension_set_of_finset ^ 10 := pow_le_pow_right₀ hc1 (by norm_num)

theorem card_aut_eq_card_coordinates (w : FlatUltrafilterModel L) : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
  rw [w.card_eq_finrank_1, ← Nat.card_eq_fintype_card]
  exact IsGalois.card_aut_eq_finrank ℚ L

theorem exists_scale_evaluation_bound (S : ResidueDerivationData w sc c cH c'' c' B) {m : ℕ} {a : galois_weight_type L} (ht : SublatticeShiftAndTailConditions w sc c B m a) :
    ∃ g : FiniteSetWithZeroAndFinset, w.finite_ball_scale_bound cH (RationalUltrascale.depth sc m) g (RationalUltrascale.depth sc m).T ∧ g.β ≤ B ∧ g.β * sc.T ≤ B ∧
      galois_weight_type.power_series_evaluation_condition g m a := by
  obtain ⟨-, -, g, ⟨⟨⟨-, h_mem_1684⟩, hW⟩, -⟩, h_le_7586, h_mem_1067⟩ := ht
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [S.hundred_le_thirtieth_power]
  have h_ne_zero_1056 := g.beta_condition
  have h_le_6373 : cH ≤ c'' := by have := S.combined_constant_le; omega
  have h_le_752 : cH ≤ c' := by have := S.hc'; have := S.combined_constant_le; omega
  have h_loc_1360 : g.β ≤ B := le_trans (le_mul_of_one_le_right h_ne_zero_1056.le pol_110) h_le_7586
  have h_loc_7584 : 0 ≤ g.β * sc.T := by positivity
  have ten_101 : (g.β * sc.T) ^ cH ≤ B ^ c' :=
    (pow_le_pow_left₀ h_loc_7584 h_le_7586 cH).trans (pow_le_pow_right₀ S.one_le_bound h_le_752)
  have h_loc_22088 : sc.T ^ c'' ≤ g.β := by
    rw [S.τ_eq] at h_mem_1684
    have := (inv_le_inv₀ h_ne_zero_1056 (by positivity)).1 h_mem_1684
    simpa using this
  refine ⟨g, ⟨⟨hW.1, hW.2.1, (pow_le_pow_right₀ pol_110 h_le_6373).trans h_loc_22088, ten_101.trans S.pow_le_lower_cutoff,
    ten_101.trans ((pow_le_pow_left₀ (by linarith [S.one_le_bound]) (le_mul_of_one_le_right (by linarith [S.one_le_bound]) pol_110) c').trans
      S.scale_pow_le_lambda), S.valuation_identity, S.thin.card_le_pow_of_binary_map_height_bound, S.scale_bounds_1⟩, S.thin, S.extension_set_le⟩, h_loc_1360, h_le_7586, h_mem_1067⟩

end

section
variable {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {c cH c'' c' : ℕ} {B : ℝ}

theorem nonempty_depth_approximation {c₁ : ℕ} (h_mem_1800 : galois_uniform_bound L c₁ cH) (S : ResidueDerivationData w sc c cH c'' c' B) {m q : ℕ} [NeZero q]
    {a : galois_weight_type L} (ht : SublatticeShiftAndTailConditions w sc c B m a) (hq : SmallRangeSequence w sc m q) (β : L ≃ₐ[ℚ] L) :
    Nonempty (w.EquivariantApproximation sc.ω β q (RationalUltrascale.depth sc m).n (a β) (sc.T ^ cH) (B * sc.T ^ cH) (sc.T ^ c₁)⁻¹
      (sc.T ^ (4 * c₁ + 4))⁻¹ (sc.T ^ c₁)⁻¹) := by
  obtain ⟨g, hW, h_le_7586, h_arg_4842, h_mem_1067⟩ := exists_scale_evaluation_bound S ht
  have hn : (RationalUltrascale.depth sc m).n = m := RationalUltrascale.depth_index ht.1 ht.2.1
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [S.hundred_le_thirtieth_power]
  have tan_101 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hlo : (g.β * sc.T) ^ cH ≤ sc.lo := by
    have h_le_752 : cH ≤ c' := by have := S.hc'; have := S.combined_constant_le; omega
    exact (pow_le_pow_left₀ (by positivity [g.beta_condition]) h_arg_4842 cH).trans
      ((pow_le_pow_right₀ S.one_le_bound h_le_752).trans S.pow_le_lower_cutoff)
  have h_le_8100 : sc.Y ^ (RationalUltrascale.depth sc m).n * (g.β * (RationalUltrascale.depth sc m).T) ^ cH ≤ q := by
    rw [hn]
    show sc.Y ^ m * (g.β * sc.T) ^ cH ≤ q
    rcases le_or_gt (sc.Y ^ m) 0 with hY | hY
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hY (by positivity [g.beta_condition])) tan_101.le
    · exact le_trans (mul_le_mul_of_nonneg_left hlo hY.le) hq.1
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (q : ℝ) ≤ Real.exp (RationalUltrascale.depth sc m).T := by
    show (q : ℝ) ≤ Real.exp sc.T
    have hle_124 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q))
    have exists_normalized_moment_derivative := (ResidueDerivationData.elliptic_relation_descent S).1
    have exh_100 : Real.log q ≤ sc.T := le_trans (le_mul_of_one_le_left hle_124 exists_normalized_moment_derivative) hq.2
    calc (q : ℝ) = Real.exp (Real.log q) := (Real.exp_log tan_101).symm
      _ ≤ Real.exp sc.T := Real.exp_le_exp.2 exh_100
  have hst : nonnegative_function_family_bound (RationalUltrascale.depth sc m).n (a β) := by rw [hn]; exact (h_mem_1067 β).1
  obtain ⟨J⟩ := h_mem_1800 w β (RationalUltrascale.depth sc m) g hW (a β) q hst (h_mem_1067 β).2.1 (h_mem_1067 β).2.2 h_le_8100 parabolic_lie_automorphism_exp_of_nilpotent_ad
  obtain ⟨J', -⟩ := com_125.Field.Quantitative_1.FlatUltrafilterModel.EquivariantApproximation.mono w (R' := sc.T ^ cH) (B' := B * sc.T ^ cH)
    (e' := (sc.T ^ c₁)⁻¹) (τ' := (sc.T ^ (4 * c₁ + 4))⁻¹) (ε' := (sc.T ^ c₁)⁻¹) J le_rfl
    (mul_le_mul_of_nonneg_right h_le_7586 (by positivity)) le_rfl le_rfl le_rfl
  exact ⟨J'⟩

def Num_100 (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (c : ℕ) (B : ℝ) (a : galois_weight_type L) (q : ℕ) : Prop :=
  ∃ m, SublatticeShiftAndTailConditions w sc c B m a ∧ SmallRangeSequence w sc m q

open Classical in
def exists_glued_residue_data {c₁ : ℕ} (h_mem_1800 : galois_uniform_bound L c₁ cH) (S : ResidueDerivationData w sc c cH c'' c' B) {a : galois_weight_type L} {q : ℕ} [NeZero q]
    (h : Num_100 w sc c B a q) (β : L ≃ₐ[ℚ] L) :
    w.EquivariantApproximation sc.ω β q (RationalUltrascale.depth sc (Nat.find h)).n (a β) (sc.T ^ cH) (B * sc.T ^ cH) (sc.T ^ c₁)⁻¹
      (sc.T ^ (4 * c₁ + 4))⁻¹ (sc.T ^ c₁)⁻¹ :=
  Classical.choice (nonempty_depth_approximation h_mem_1800 S (Nat.find_spec h).1 (Nat.find_spec h).2 β)

open Classical in
def pow_100 {c₁ : ℕ} (h_mem_1800 : galois_uniform_bound L c₁ cH) (S : ResidueDerivationData w sc c cH c'' c' B) (a : galois_weight_type L) (q : ℕ) [NeZero q]
    (X : characteristic_locus → mem_of_coordinate_extension w.D q) : w.W.M.F :=
  if h : Num_100 w sc c B a q then prime_power_fiber_scaling_finset_sum Finset.univ fun β => if a β = 0 then 0 else (exists_glued_residue_data h_mem_1800 S h β).Y X else 0

open Classical in
theorem least_depth_le {a : galois_weight_type L} {q m : ℕ} (h : Num_100 w sc c B a q) (ht : SublatticeShiftAndTailConditions w sc c B m a) (hq : SmallRangeSequence w sc m q) :
    (RationalUltrascale.depth sc (Nat.find h)).n ≤ (RationalUltrascale.depth sc m).n := by
  classical
  have h0 := Nat.find_spec h
  rw [RationalUltrascale.depth_index h0.1.1 h0.1.2.1, RationalUltrascale.depth_index ht.1 ht.2.1]
  exact Nat.find_min' h ⟨ht, hq⟩

open Classical in
theorem least_depth_family_bound {a : galois_weight_type L} {q : ℕ} (h : Num_100 w sc c B a q) (β : L ≃ₐ[ℚ] L) :
    nonnegative_function_family_bound (RationalUltrascale.depth sc (Nat.find h)).n (a β) := by
  classical
  have h0 := Nat.find_spec h
  rw [RationalUltrascale.depth_index h0.1.1 h0.1.2.1]
  obtain ⟨-, -, g, -, -, h_mem_1067⟩ := h0.1
  exact (h_mem_1067 β).1

end

section
variable {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {c cH c'' c' : ℕ} {B : ℝ} (h_mem_1800 : galois_uniform_bound L (c + 10) cH)
  (S : ResidueDerivationData w sc c cH c'' c' B)

theorem prime_window_of_map {m q : ℕ} {a : galois_weight_type L} (ht : SublatticeShiftAndTailConditions w sc c B m a) (hq : SmallRangeSequence w sc m q) : Num_100 w sc c B a q :=
  ⟨m, ht, hq⟩

open Classical in
theorem prime_power_sum_eq_sum_components {a : galois_weight_type L} {q : ℕ} [NeZero q] (h : Num_100 w sc c B a q) (X : characteristic_locus → mem_of_coordinate_extension w.D q) :
    pow_100 h_mem_1800 S a q X = prime_power_fiber_scaling_finset_sum Finset.univ fun β => if a β = 0 then 0 else (exists_glued_residue_data h_mem_1800 S h β).Y X := by
  simp only [pow_100, dif_pos h]

theorem power_basis_equivariant {m q : ℕ} [NeZero q] {a : galois_weight_type L} (ht : SublatticeShiftAndTailConditions w sc c B m a) (hq : SmallRangeSequence w sc m q) :
    Eqv (pow_100 h_mem_1800 S a q) := by
  classical
  have h := prime_window_of_map ht hq
  intro g E hE
  rw [prime_power_sum_eq_sum_components h_mem_1800 S h, prime_power_sum_eq_sum_components h_mem_1800 S h, Ari_102.PrimeLocalAnalysis.smul_finset_sum_character_1]
  congr 1
  funext β
  split_ifs
  · exact Ari_102.PrimeLocalAnalysis.pri_109 g
  · exact (exists_glued_residue_data h_mem_1800 S h β).eqv g E hE

theorem power_basis_mem_polar_cone {m q : ℕ} [NeZero q] {a : galois_weight_type L} (X : characteristic_locus → mem_of_coordinate_extension w.D q) (ht : SublatticeShiftAndTailConditions w sc c B m a)
    (hq : SmallRangeSequence w sc m q) (hX : siegel_uniformization_1 X) : mem_polar_cone_1 (pow_100 h_mem_1800 S a q X) := by
  classical
  have h := prime_window_of_map ht hq
  rw [prime_power_sum_eq_sum_components h_mem_1800 S h]
  refine com_125.Field.Quantitative_1.subspace_bound_condition.LocalFieldMeasure.polar_cone_of_bounded_parameters w _ fun β _ => ?_
  split_ifs
  · haveI := w.is_dense_of_hypotheses
    exact Ari_102.PrimeLocalAnalysis.PrimeAverages.zero_mem_polar_cone
  · exact (exists_glued_residue_data h_mem_1800 S h β).preserved_under_nonneg_shift X hX

theorem power_basis_bounded_parameter {m q : ℕ} [NeZero q] {a : galois_weight_type L} (X : characteristic_locus → mem_of_coordinate_extension w.D q) (ht : SublatticeShiftAndTailConditions w sc c B m a)
    (hq : SmallRangeSequence w sc m q) (hX : siegel_uniformization_1 X) : bou_100 X (pow_100 h_mem_1800 S a q X) := by
  classical
  have h := prime_window_of_map ht hq
  rw [prime_power_sum_eq_sum_components h_mem_1800 S h]
  refine com_125.Field.Quantitative_1.subspace_bound_condition.LocalFieldMeasure.bounded_parameter_set_family w _ fun β _ => ?_
  split_ifs
  · exact fun g _ => Ari_102.PrimeLocalAnalysis.pri_109 g
  · exact (exists_glued_residue_data h_mem_1800 S h β).fix X hX

theorem power_basis_error_bound {m q : ℕ} [NeZero q] {a : galois_weight_type L} (X : characteristic_locus → mem_of_coordinate_extension w.D q) (ht : SublatticeShiftAndTailConditions w sc c B m a)
    (hq : SmallRangeSequence w sc m q) (hX : siegel_uniformization_1 X) : w.WeightedFiberEstimate (pow_100 h_mem_1800 S a q X) sc.G sc.G (sc.e / sc.T ^ 2) := by
  classical
  have h := prime_window_of_map ht hq
  rw [prime_power_sum_eq_sum_components h_mem_1800 S h]
  obtain ⟨exists_normalized_moment_derivative, hdc, h_loc_6340⟩ := S.elliptic_relation_descent
  have hT := S.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  let x : (L ≃ₐ[ℚ] L) → w.W.M.F := fun β => if a β = 0 then 0 else (exists_glued_residue_data h_mem_1800 S h β).Y X
  have hx0 : ∀ β ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), (x β).mul_volume_ball_le_lintegral_of_circle_average = 0 := fun β _ => by
    simp only [x]
    split_ifs
    · exact Mri_100.projection_eq_zero_of_galois
    · exact com_125.Field.Quantitative_1.FlatUltrafilterModel.EquivariantApproximation.mul_volume_ball_le_lintegral_of_circle_average w _ hX
  have hx : ∀ β ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)),
      w.WeightedFiberEstimate (x β) (sc.T ^ cH) (B * sc.T ^ cH) (sc.T ^ (c + 10))⁻¹ := fun β _ => by
    simp only [x]
    split_ifs
    · exact EquivariantCones.weighted_fiber_estimate_zero_1 w (by positivity) (by have := S.one_le_bound; positivity) (by positivity)
    · exact (exists_glued_residue_data h_mem_1800 S h β).approx X hX
  obtain ⟨hΛ, hR, hH, he⟩ := LogEstimates.combined_exponent_estimate (exi_145 := Fintype.card w.D) hT S.one_le_bound rfl exists_normalized_moment_derivative hdc h_loc_6340
    S.combined_constant_le S.hc' S.scale_pow_le_lambda
  obtain ⟨h1, -⟩ := w.finite_weighted_fiber_bound (Finset.univ : Finset (L ≃ₐ[ℚ] L)) (N := Fintype.card w.D)
    (by rw [Finset.card_univ, card_aut_eq_card_coordinates]) w.one_le_card_domain x (fun _ => 1) sc.ω S.thin.generated_algebra_of_ideal_bounds (e₁ := 1) hx0 hx
    (fun _ _ => le_rfl) (one_le_pow₀ pol_110) (by have := S.one_le_bound; positivity) (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ pol_110)) one_pos rfl hΛ
  simp only [one_smul] at h1
  rw [S.kernel_eq_sum, S.eval_fderiv_eq_sum]
  exact com_125.Field.Quantitative_1.FlatUltrafilterModel.WeightedFiberEstimate.mono w h1 hR hH he

theorem different_bound_zero_1 (q : ℕ) [NeZero q] (X : characteristic_locus → mem_of_coordinate_extension w.D q) : pow_100 h_mem_1800 S (0 : galois_weight_type L) q X = 0 := by
  classical
  unfold pow_100
  split_ifs with h
  · exact Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures.finset_sum_character_zero fun β _ => if_pos rfl
  · rfl

end

end ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.ExtensionDistribution
