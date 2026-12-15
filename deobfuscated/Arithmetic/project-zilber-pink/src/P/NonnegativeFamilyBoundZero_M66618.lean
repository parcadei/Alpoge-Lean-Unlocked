module
public import P.FiniteUnionLeSum_M19182
public import P.InvariantPairApproximation_M30483
public import P.IntegralCoordinateLiftRelation_M04957
public import P.ConcatenateIntervalsBound_M60849
public import P.UltrascaleWeightComparison_M43700
public import P.DistLeOfApproxMinimizers_M43750
public import P.EquivariantFamilyEstimate_M88789
public import P.MulVolumeBallLeLintegralOfCircleAverag_M76719
public import P.UniformizationCoord_M01095
public import P.EventuallyAndOfFieldExtensions_M51302
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.LargeModulusCoordinateBound_M78862
public import P.CoordinateLiftAddDecomposition_M02582
public import P.UniformOfResidueApproximation_M35012

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace com_125.Field.Quantitative_1.AdelicResidues
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field com_125 com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)

theorem nonnegative_family_bound_zero_1 (n : ℕ) : nonnegative_function_family_bound n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem prime_power_approximation_mono {ν : Type} [Fintype ν] {P : Nat.Primes} {n : ℕ} {ε ε' : ℝ}
    {E : ν × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n)} {V : ν → characteristic_locus → 𝓞 L} (h : w.prime_power_approximation_1 P n ε E V)
    (hε : ε ≤ ε') : w.prime_power_approximation_1 P n ε' E V :=
  ⟨h.1, fun α τ' => (h.2 α τ').trans hε⟩

theorem prime_power_ratio_bounds_1 {sc : RationalUltrascale} {P : Nat.Primes} (hP : P ∈ sc.ω.S) {q : ℕ} [NeZero q] {d : ℕ} (hd : 1 ≤ d)
    (h : 10 * (d : ℝ) * sc.Y ^ sc.n ≤ sc.τ * q) :
    (d : ℝ) * ((P : ℕ) ^ sc.n : ℕ) / q ≤ sc.τ / 4 ∧ (P : ℕ) ^ sc.n ≤ q := by
  have h_loc_19448 : (P : ℝ) ≤ sc.Y := (sc.exists_computable_growth_exponent P hP).2
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have ten_101 : ((P : ℝ)) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0 h_loc_19448 _
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hτ := sc.tau_pos
  have hτ1 : sc.τ ≤ 1 := by
    have h1 := sc.tau_eq_1
    have he := sc.linear_count_le_log_cube
    have hT := sc.hundred_le_thirtieth_power
    have he0 := sc.ramification_index_pos
    have h_loc_6344 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one (by linarith)]
      have : 1 / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    have : (sc.e / sc.T) ^ 4 ≤ 1 := pow_le_one₀ (div_nonneg he0.le (by linarith)) h_loc_6344
    linarith
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h_mem_1528 : (0 : ℝ) ≤ (P : ℝ) ^ sc.n := pow_nonneg hP0 _
  push_cast
  constructor
  · rw [div_le_iff₀ hq]
    nlinarith
  · have : ((P : ℝ)) ^ sc.n ≤ q := by nlinarith
    exact_mod_cast this

theorem galois_extension_conjugate_relation {sc : RationalUltrascale} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.InvariantPairApproximation sc β q a) {X : characteristic_locus → mem_of_coordinate_extension w.D q} (hX : siegel_uniformization_1 X) :
    w.galois_approximation_condition sc (galois_weight_extension β fun _ : Unit => a) (fun _ => w.conjugate_integer_family 1 X) (J.Y X) := by
  classical
  have he : sc.e ≤ 1 / 10 := by
    have h1 := sc.linear_count_le_log_cube
    have hT := sc.hundred_le_thirtieth_power
    have : 1 / sc.T ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  refine ⟨FlatUltrafilterModel.EquivariantApproximation.mul_volume_ball_le_lintegral_of_circle_average w J.toEquivariantApproximation hX, J.approx X hX, ?_⟩
  refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω (J.names X hX) he fun P _ hP E hE => ?_
  have hu : siegel_uniformization_1 (E ((), β)) :=
    @uniformization_coord _ _ (@instDecidableEqProd _ _ (fun a b => Classical.propDecidable (a = b))
      (fun a b => Classical.propDecidable (a = b))) _ _ _ hE.1 ((), β)
  have number_field_polynomial_4 : w.prime_power_lift_condition_1 P sc.n sc.τ (E ((), β)) (fun o => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (X o)) := by
    refine ⟨hu, ?_⟩
    have h2 := hE.2 () β
    have e : ∀ o, β • w.conjugate_integer_family 1 X o = exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (X o) := fun o => (w.conjugate_integer_family_eq_smul β X o).symm
    simpa only [e] using h2
  have h_loc_6740 := w.uniform_tuple_homogeneous_identity β P sc.n (b := fun _ : Unit => a) (fun _ => J.concatenate_intervals) E hE.1
  change dist _ (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P sc.n _ E) ≤ _
  rw [h_loc_6740]
  rw [Finset.univ_unique]
  simp only [prime_power_fiber_scaling_finset_sum, Finset.toList_singleton, List.map_cons, List.map_nil, List.foldr_cons,
    List.foldr_nil, box_zero_eq_top]
  exact hP _ number_field_polynomial_4


theorem ultrascale_error_comparison (sc sc' : RationalUltrascale) (h_loc_10146 : sc'.ω = sc.ω) (hn' : sc'.n = sc.n) (hτ' : sc'.τ ≤ sc.τ)
    (h_loc_10516 : sc.T ≤ sc'.T) (hc : w.extension_set_of_finset ≤ sc.T) (lie_bracket_eq_zero_of_ne : 60 * (Fintype.card w.D : ℝ) * sc.e ≤ sc'.e)
    (h_le_734 : (Fintype.card w.D : ℝ) * sc.e + sc'.e / 2 ≤ 1 / 10)
    (hG' : 50 * w.extension_set_of_finset * ((Fintype.card w.D : ℝ) + 2) ^ 2 * sc'.T * sc.G ≤ sc'.G)
    (exh_100 : Real.log (sc.G / sc.e) ≤ sc'.T) {M : ℕ} [NeZero M] {a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (J : w.scaled_measure_family sc M a) {Y : characteristic_locus → mem_of_coordinate_extension w.D M} (hY : siegel_uniformization_1 Y) :
    w.galois_approximation_condition sc' (fun i : Unit × (L ≃ₐ[ℚ] L) => a i.2) (fun _ => w.conjugate_integer_family 1 Y) (w.coordinate_measure J Y) := by
  classical
  have exists_normalized_moment_derivative : 1 ≤ Fintype.card w.D := by rw [w.card_eq_finrank_1]; exact Module.finrank_pos
  have hdc : (Fintype.card w.D : ℝ) ≤ w.extension_set_of_finset := w.radial_contraction.finite_conjugates_of_integral_tuple
  have hcard : (Finset.univ : Finset (L ≃ₐ[ℚ] L)).card ≤ Fintype.card w.D := by
    rw [Finset.card_univ, w.card_eq_finrank_1, ← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]
  have h_loc_22210 := sc.hundred_le_thirtieth_power
  have hle_120 := sc.cubic_splitting_bound
  have he0 := sc.ramification_index_pos
  have prime_measure_eq_1 : ∀ τ₀ : L ≃ₐ[ℚ] L, ∃ ζ : w.EquivariantApproximation sc'.ω τ₀ M sc'.n (a τ₀) sc.G sc.G sc.e sc'.τ sc.e,
      ζ.Y = (J τ₀).Y := fun τ₀ => by
    rw [h_loc_10146, hn']
    exact FlatUltrafilterModel.EquivariantApproximation.mono w (J τ₀).toEquivariantApproximation le_rfl le_rfl le_rfl hτ' le_rfl
  choose ζ hζ using prime_measure_eq_1
  have exists_ad_nilpotent_eigenvector_of_row_pairings : w.coordinate_measure J Y = prime_power_fiber_scaling_finset_sum Finset.univ fun τ₀ => (ζ τ₀).Y Y := by
    simp only [FlatUltrafilterModel.coordinate_measure, hζ]
  rw [exists_ad_nilpotent_eigenvector_of_row_pairings]
  have hN' : (Fintype.card w.D : ℝ) ≤ Real.exp sc'.T := by
    have := Real.add_one_le_exp sc'.T
    linarith
  have hG : 50 * w.extension_set_of_finset * ((Fintype.card w.D : ℕ) : ℝ) ^ 2 * sc'.T * sc.G ≤ sc'.G := by
    have hN2 : ((Fintype.card w.D : ℕ) : ℝ) ^ 2 ≤ ((Fintype.card w.D : ℝ) + 2) ^ 2 := by
      have : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
      nlinarith
    have h_ne_zero_861 : 0 ≤ 50 * w.extension_set_of_finset := by linarith
    have h_le_6183 : 0 ≤ sc'.T * sc.G := mul_nonneg (by linarith) (by linarith)
    calc 50 * w.extension_set_of_finset * ((Fintype.card w.D : ℕ) : ℝ) ^ 2 * sc'.T * sc.G
        = (50 * w.extension_set_of_finset * ((Fintype.card w.D : ℕ) : ℝ) ^ 2) * (sc'.T * sc.G) := by ring
      _ ≤ (50 * w.extension_set_of_finset * ((Fintype.card w.D : ℝ) + 2) ^ 2) * (sc'.T * sc.G) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN2 h_ne_zero_861) h_le_6183
      _ = 50 * w.extension_set_of_finset * ((Fintype.card w.D : ℝ) + 2) ^ 2 * sc'.T * sc.G := by ring
      _ ≤ sc'.G := hG'
  have combine_arithmetic_bounds : w.GeneratedFunctionAlgebra sc'.ω := by rw [h_loc_10146]; exact (J 1).generated_algebra_of_ideal_bounds
  have hst : ∀ α : Unit × (L ≃ₐ[ℚ] L), nonnegative_function_family_bound sc'.n (a α.2) := fun α => by
    rw [hn']; exact (J α.2).concatenate_intervals
  have ha0 : ∀ α : Unit × (L ≃ₐ[ℚ] L), (∀ i ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), ((), i) ≠ α) →
      a α.2 = 0 := fun α h => absurd rfl (h α.2 (Finset.mem_univ _))
  exact FlatUltrafilterModel.injective_profile_estimate w (sc := sc') (ν := Unit) (ι := L ≃ₐ[ℚ] L) Finset.univ
    (N := Fintype.card w.D) hcard exists_normalized_moment_derivative (fun τ₀ => ((), τ₀)) (fun i _ j _ h => congrArg Prod.snd h)
    (fun i => a i.2) ha0 hst (q := fun _ => M) (G₀ := sc.G) (e₀ := sc.e) (ε₀ := sc.e) ζ combine_arithmetic_bounds he0.le
    (fun _ => Y) (fun _ _ => hY) (fun _ => w.conjugate_integer_family 1 Y) (fun _ _ => rfl) he0 h_le_734 lie_bracket_eq_zero_of_ne (by linarith) exh_100 hN' hG

end com_125.Field.Quantitative_1.AdelicResidues

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field com_125

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)

theorem FlatUltrafilterModel.pair_approximation_product_modulus (sc : RationalUltrascale) (hc : w.extension_set_of_finset ≤ sc.T) (hlo : 1 < sc.lo)
    {β : L ≃ₐ[ℚ] L} {b : ℕ → ℝ → ℝ≥0} {add_le_pow_add_succ v' q : ℕ} [NeZero add_le_pow_add_succ] [NeZero v'] [NeZero q] (hq : q = add_le_pow_add_succ * v')
    (JB : w.InvariantPairApproximation sc β q b) (h_arg_2516 : w.InvariantPairApproximation sc β add_le_pow_add_succ b) (X : characteristic_locus → mem_of_coordinate_extension w.D q) (hX : siegel_uniformization_1 X) :
    dist (JB.Y X ⊞₂ witt_lift_matrix_condition w.W (fun o => integral_coordinate_lift_1 add_le_pow_add_succ v' (X o)))
      (h_arg_2516.Y (fun o => reduce_coordinates add_le_pow_add_succ (X o)) ⊞₂ witt_lift_matrix_condition w.W (fun o => integral_coordinate_lift_1 add_le_pow_add_succ v' (X o))) ≤ 50 * sc.e := by
  classical
  have tangent_size_one_of_height_axioms : add_le_pow_add_succ = 1 * add_le_pow_add_succ * 1 := by ring
  obtain ⟨hei_109, htop, hind⟩ :=
    uniform_pair_iff.1 (integral_coordinate_lift_relation (m0 := 1) (M := add_le_pow_add_succ) (v₁ := 1) tangent_size_one_of_height_axioms hq hX)
  have hd : 1 ≤ Fintype.card w.D := by rw [w.card_eq_finrank_1]; exact Module.finrank_pos
  have hx := AdelicResidues.galois_extension_conjugate_relation w h_arg_2516 hei_109
  have hx' := AdelicResidues.galois_extension_conjugate_relation w JB hX
  refine w.ultrascale_weight_comparison JB.generated_algebra_of_ideal_bounds hc (ν := Unit) (a := galois_weight_extension β fun _ => b) ?_ ?_ hx hx' htop.1 htop ?_
    (fun _ c => (add_le_pow_add_succ : 𝓞 L) * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) c) (m := 1) one_pos (by exact_mod_cast hlo) ?_ ?_
  · intro i
    unfold galois_weight_extension
    split_ifs
    · exact JB.concatenate_intervals
    · exact AdelicResidues.nonnegative_family_bound_zero_1 _
  · intro i k μ
    unfold galois_weight_extension
    split_ifs
    · exact JB.le_one k μ
    · simp
  · rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    have hlo_100 : (1 : ℝ) ≤ add_le_pow_add_succ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne add_le_pow_add_succ)
    have height_cons_one_le_sum : (0 : ℝ) < v' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne v')
    have wed_100 : (v' : ℝ) ≤ q := by
      rw [hq]; push_cast; nlinarith
    have hl := Real.log_le_log height_cons_one_le_sum wed_100
    have hlq := JB.measure_eq_1
    have hle_120 := sc.cubic_splitting_bound
    have hD : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left hl hD
    push_cast at this ⊢
    linarith
  · intro _
    have h0 : ∀ t, ¬ (w.conjugate_integer_family 1 X t ≠ ((1 : ℕ) : 𝓞 L) * w.conjugate_integer_family 1 (fun o => reduce_coordinates add_le_pow_add_succ (X o)) t +
        (add_le_pow_add_succ : 𝓞 L) * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (integral_coordinate_lift_1 add_le_pow_add_succ v' (X t))) := fun t => by
      simp only [ne_eq, not_not, Nat.cast_one, one_mul]
      exact AdelicResidues.coordinate_lift_add_decomposition hq (w.is_transcendence_basis_sum_elim 1) (X t)
    have hτ := sc.tau_pos
    have hp : thi_100 (fun t => w.conjugate_integer_family 1 X t ≠ ((1 : ℕ) : 𝓞 L) * w.conjugate_integer_family 1 (fun o => reduce_coordinates add_le_pow_add_succ (X o)) t +
        (add_le_pow_add_succ : 𝓞 L) * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (integral_coordinate_lift_1 add_le_pow_add_succ v' (X t))) = 0 := by
      simp only [thi_100, h0, Set.setOf_false, measureReal_empty]
    rw [hp]
    linarith
  · intro P hP
    obtain ⟨hr, h_loc_3991⟩ := AdelicResidues.prime_power_ratio_bounds_1 hP (q := add_le_pow_add_succ) hd h_arg_2516.hat
    obtain ⟨E, hE, hI⟩ := AdelicResidues.large_modulus_coordinate_bound w (JB.generated_algebra_of_ideal_bounds hP) sc.n h_loc_3991 hei_109 htop.1 hind
    exact ⟨E, AdelicResidues.prime_power_approximation_mono w hE hr, hI⟩

theorem FlatUltrafilterModel.ultrascale_intermediate_comparison (sc sc₁ sc' : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (h1 : sc₁.n = 1) (hω : sc₁.ω = sc.ω) (hT : sc₁.T = sc.T)
    (he : sc₁.e = sc.e) (hτ : sc₁.τ = sc.τ) (hG : sc₁.G = sc.G) (hlo : sc₁.lo = sc.lo) (hY : sc₁.Y = sc.Y)
    (hc : w.extension_set_of_finset ≤ sc.T) (h_loc_10516 : sc.T ≤ sc'.T) (h_loc_10146 : sc'.ω = sc.ω) (hn' : sc'.n = sc.n) (h_loc_22453 : sc'.lo = sc.lo) (hY' : sc'.Y = sc.Y)
    (hτ' : sc'.τ ≤ sc.τ) (lie_bracket_eq_zero_of_ne : 60 * (Fintype.card w.D : ℝ) * sc.e ≤ sc'.e)
    (h_le_734 : (Fintype.card w.D : ℝ) * sc.e + sc'.e / 2 ≤ 1 / 10)
    (hG' : 50 * w.extension_set_of_finset * ((Fintype.card w.D : ℝ) + 2) ^ 2 * sc'.T * sc.G ≤ sc'.G) (exh_100 : Real.log (sc.G / sc.e) ≤ sc'.T)
    (σ : L ≃ₐ[ℚ] L) {Lp : ℕ} (exists_common_period_mod_ideal : Tow_100 g Lp) (iA is_term_binary_apply : ℕ) (h_loc_1265 : iA ≤ is_term_binary_apply) (htA : is_term_binary_apply ≤ g.K) {add_le_pow_add_succ : ℕ} [NeZero add_le_pow_add_succ]
    (height_bound_scaled_monomial : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc'.τ * add_le_pow_add_succ)
    (unit_scale_pair_approx : w.InvariantPairApproximation sc₁ 1 add_le_pow_add_succ (g.ball_pair_weight iA is_term_binary_apply)) (h_arg_2516 : w.InvariantPairApproximation sc σ add_le_pow_add_succ (exists_common_period_mod_ideal.measure_profile iA))
    (Y : characteristic_locus → mem_of_coordinate_extension w.D add_le_pow_add_succ) (h_mem_1021 : siegel_uniformization_1 Y) :
    w.galois_approximation_condition sc' (fun i : Unit × (L ≃ₐ[ℚ] L) => (conjugate_bound_family σ (g.rank_one_bounds_of_indices iA is_term_binary_apply) (exists_common_period_mod_ideal.rank_one_bounds_1 iA) i.2).concatenate_intervals)
      (fun _ => w.conjugate_integer_family 1 Y) (unit_scale_pair_approx.Y Y ⊞₂ h_arg_2516.Y Y) := by
  exact AdelicResidues.transfer_ultrascale_bounds w sc sc₁ sc' g h1 hω hT he hτ hG hlo hY hc h_loc_10516 h_loc_10146 hn' h_loc_22453 hY' hτ' lie_bracket_eq_zero_of_ne h_le_734
    hG' exh_100 σ exists_common_period_mod_ideal iA is_term_binary_apply h_loc_1265 htA height_bound_scaled_monomial unit_scale_pair_approx h_arg_2516 Y h_mem_1021

theorem FlatUltrafilterModel.ultrascale_transfer_of_level_one (sc sc₁ sc' : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (h1 : sc₁.n = 1) (hω : sc₁.ω = sc.ω)
    (hT : sc₁.T = sc.T) (he : sc₁.e = sc.e) (hτ : sc₁.τ = sc.τ) (hG : sc₁.G = sc.G) (hlo : sc₁.lo = sc.lo)
    (hY : sc₁.Y = sc.Y) (hc : w.extension_set_of_finset ≤ sc.T) (h_loc_10516 : sc.T ≤ sc'.T) (h_loc_10146 : sc'.ω = sc.ω) (hn' : sc'.n = sc.n)
    (h_loc_22453 : sc'.lo = sc.lo)
    (hY' : sc'.Y = sc.Y) (hτ' : sc'.τ ≤ sc.τ) (lie_bracket_eq_zero_of_ne : 60 * (Fintype.card w.D : ℝ) * sc.e ≤ sc'.e)
    (h_le_734 : (Fintype.card w.D : ℝ) * sc.e + sc'.e / 2 ≤ 1 / 10)
    (hG' : 50 * w.extension_set_of_finset * ((Fintype.card w.D : ℝ) + 2) ^ 2 * sc'.T * sc.G ≤ sc'.G) (exh_100 : Real.log (sc.G / sc.e) ≤ sc'.T)
    (σ : L ≃ₐ[ℚ] L) {Lp : ℕ} (exists_common_period_mod_ideal : Tow_100 g Lp) (iA is_term_binary_apply : ℕ) (h_loc_1265 : iA ≤ is_term_binary_apply) (htA : is_term_binary_apply ≤ g.K)
    {m0 M v₁ v' add_le_pow_add_succ q : ℕ} [NeZero m0] [NeZero M] [NeZero v₁] [NeZero v'] [NeZero add_le_pow_add_succ] [NeZero q]
    (hA : add_le_pow_add_succ = m0 * M * v₁) (hq : q = add_le_pow_add_succ * v') (hm0 : (m0 : ℝ) ≤ w.extension_set_of_finset) (hclo : w.extension_set_of_finset < sc.lo)
    (height_bound_scaled_monomial : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc'.τ * M)
    (unit_scale_pair_approx : w.InvariantPairApproximation sc₁ 1 add_le_pow_add_succ (g.ball_pair_weight iA is_term_binary_apply)) (h_arg_2516 : w.InvariantPairApproximation sc σ add_le_pow_add_succ (exists_common_period_mod_ideal.measure_profile iA))
    (J : w.scaled_measure_family sc M (fun τ' => (conjugate_bound_family σ (g.rank_one_bounds_of_indices iA is_term_binary_apply) (exists_common_period_mod_ideal.rank_one_bounds_1 iA) τ').concatenate_intervals))
    (X : characteristic_locus → mem_of_coordinate_extension w.D q) (hX : siegel_uniformization_1 X) :
    dist ((unit_scale_pair_approx.Y (fun o => reduce_coordinates add_le_pow_add_succ (X o)) ⊞₂ h_arg_2516.Y (fun o => reduce_coordinates add_le_pow_add_succ (X o))) ⊞₂
        witt_lift_matrix_condition w.W (fun o => split_modular_coordinates m0 M v₁ add_le_pow_add_succ (X o)))
      (w.coordinate_measure J (fun o => change_coordinate_modulus m0 M (X o)) ⊞₂ witt_lift_matrix_condition w.W (fun o => split_modular_coordinates m0 M v₁ add_le_pow_add_succ (X o))) ≤ 50 * sc'.e := by
  classical
  obtain ⟨hmid, h_loc_11894, hind⟩ := uniform_pair_iff.1 (change_modulus_split_modular hA hq hX)
  obtain ⟨hei_109, -, -⟩ := uniform_pair_iff.1 (integral_coordinate_lift_relation hA hq hX)
  have hd : 1 ≤ Fintype.card w.D := by rw [w.card_eq_finrank_1]; exact Module.finrank_pos
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne M)
  have h_lt_1247 : (1 : ℝ) ≤ m0 := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne m0)
  have h_loc_14798 : (1 : ℝ) ≤ v₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne v₁)
  have h_le_6719 := sc'.tau_pos
  have hMq : (M : ℝ) ≤ add_le_pow_add_succ := by
    have h1 : (1 : ℝ) ≤ m0 * v₁ := one_le_mul_of_one_le_of_one_le h_lt_1247 h_loc_14798
    rw [hA]; push_cast; nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ M)]
  have h_loc_14160 : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc'.τ * add_le_pow_add_succ :=
    height_bound_scaled_monomial.trans (mul_le_mul_of_nonneg_left hMq h_le_6719.le)
  have hx := AdelicResidues.ultrascale_error_comparison w sc sc' h_loc_10146 hn' hτ' h_loc_10516 hc lie_bracket_eq_zero_of_ne h_le_734 hG' exh_100 J hmid
  have hx' := w.ultrascale_intermediate_comparison sc sc₁ sc' g h1 hω hT he hτ hG hlo hY hc h_loc_10516 h_loc_10146 hn' h_loc_22453 hY' hτ' lie_bracket_eq_zero_of_ne h_le_734 hG' exh_100
    σ exists_common_period_mod_ideal iA is_term_binary_apply h_loc_1265 htA h_loc_14160 unit_scale_pair_approx h_arg_2516 (fun o => reduce_coordinates add_le_pow_add_succ (X o)) hei_109
  have h_loc_1364 : w.GeneratedFunctionAlgebra sc'.ω := by rw [h_loc_10146, ← hω]; exact unit_scale_pair_approx.generated_algebra_of_ideal_bounds
  have h_loc_6340 : w.extension_set_of_finset ≤ sc'.T := hc.trans h_loc_10516
  refine w.ultrascale_weight_comparison h_loc_1364 h_loc_6340 (ν := Unit)
    (a := fun i => (conjugate_bound_family σ (g.rank_one_bounds_of_indices iA is_term_binary_apply) (exists_common_period_mod_ideal.rank_one_bounds_1 iA) i.2).concatenate_intervals) ?_
    (fun i k μ => (J i.2).le_one k μ) hx hx' h_loc_11894.1 h_loc_11894 ?_ (fun _ c => lift_residue_coordinates_3 (w.is_transcendence_basis_sum_elim 1) m0 M c) (m := m0)
    (Nat.pos_of_ne_zero (NeZero.ne m0)) (by rw [h_loc_22453]; linarith) ?_ ?_
  · intro i
    rw [hn']
    exact (J i.2).concatenate_intervals
  · rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, ZMod.card, ZMod.card]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have hvm : (v₁ : ℝ) * m0 ≤ add_le_pow_add_succ := by
      rw [hA]; push_cast
      nlinarith [mul_le_mul_of_nonneg_left hM1 (by positivity : (0 : ℝ) ≤ v₁ * m0)]
    have hl : Real.log v₁ + Real.log m0 ≤ Real.log add_le_pow_add_succ := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      exact Real.log_le_log (by positivity) hvm
    have hlq := unit_scale_pair_approx.measure_eq_1
    rw [hT] at hlq
    have hle_120 := sc'.cubic_splitting_bound
    have hD : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left hl hD
    nlinarith
  · intro _
    have h0 : ∀ t, ¬ (w.conjugate_integer_family 1 (fun o => reduce_coordinates add_le_pow_add_succ (X o)) t ≠ (m0 : 𝓞 L) * w.conjugate_integer_family 1 (fun o => change_coordinate_modulus m0 M (X o)) t +
        lift_residue_coordinates_3 (w.is_transcendence_basis_sum_elim 1) m0 M (split_modular_coordinates m0 M v₁ add_le_pow_add_succ (X t))) := fun t => by
      simp only [ne_eq, not_not]
      exact lift_split_modular_coordinates hA hq (w.is_transcendence_basis_sum_elim 1) (X t)
    have hp : thi_100 (fun t => w.conjugate_integer_family 1 (fun o => reduce_coordinates add_le_pow_add_succ (X o)) t ≠ (m0 : 𝓞 L) *
        w.conjugate_integer_family 1 (fun o => change_coordinate_modulus m0 M (X o)) t + lift_residue_coordinates_3 (w.is_transcendence_basis_sum_elim 1) m0 M (split_modular_coordinates m0 M v₁ add_le_pow_add_succ (X t))) = 0 := by
      simp only [thi_100, h0, Set.setOf_false, measureReal_empty]
    rw [hp]
    linarith
  · intro P hP
    have h_le_1486 : 10 * (Fintype.card w.D : ℝ) * sc'.Y ^ sc'.n ≤ sc'.τ * M := by rw [hY', hn']; exact height_bound_scaled_monomial
    obtain ⟨hr, h_loc_3991⟩ := AdelicResidues.prime_power_ratio_bounds_1 hP (q := M) hd h_le_1486
    obtain ⟨E, hE, hI⟩ := AdelicResidues.large_modulus_coordinate_bound w (h_loc_1364 hP) sc'.n h_loc_3991 hmid h_loc_11894.1 hind
    exact ⟨E, AdelicResidues.prime_power_approximation_mono w hE hr, hI⟩

end com_125.Field.Quantitative_1
