module
public import P.AuxiliaryPolynomialBoundsPow_M95040
public import P.NormalizedMomentCondition_M35359
public import P.ExistsRelationWithNonzeroConstant_M12603
import P.ExistsPrimeRichInterval_M22769
import P.ExistsNeZeroNeOne_M40200
import P.LiftedFiltrationMono_M80197
import P.GeodesicFunctionalEstimate_M76112
import P.LieFactorOfResidueMeasure_M70276
import P.TransferOfAlgebraicIndependentImages_M57946
import all P.Tower_M05596
import all P.SiegelFamilyUniformBound_M38226
@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101
open MetricCone PrimeLocalAnalysis

def finite_spectrum_bound (η : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, (specialize_at_vanishing_parameter η l ^ 2 - lo η l ^ 2) / 2
def finite_set_scale (η : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, (specialize_at_vanishing_parameter η l - lo η l)

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

def moment_admissibility (𝒥 : NormalizedMomentBounds W n η Λ) : Prop :=
  Λ.Nonempty → (∀ l ∈ Λ, exists_group_factorization η l ⊆ ima_100 p) → ∀ lam : ℝ≥0, (∀ l ∈ Λ, specialize_at_vanishing_parameter η l ≤ lam) →
    ∃ ζ : number_field_zeta_condition.IndependentSum W n,
    number_field_zeta_condition.IndependentSumAdditivity ζ (finite_spectrum_bound η Λ) (finite_set_scale η Λ) lam ∧ BlockNormalForm ζ (finite_spectrum_bound η Λ) ∧
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → characteristic_locus → ZMod (p ^ n))
      (a : σ × Fin n → ℝ≥0),
      siegel_uniformization_1 (fun ω α => E α ω) →
      dist (ζ E a) (number_field_zeta_condition.tendsto_centered_value_log 𝒥 E a) ^ 2 ≤
        n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * (Λ.card * det_scaled_evaluations_eq_smul η))

theorem exists_lifted_interval_quotient [W.IsDense] {D : CommonMeasureFamily W} {l : ℝ} (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l)
    (L : FiltrationBreakpoints D η l) (n : ℕ) :
    ∃ T : SubobjectIntervalQuotient D n η l, ∀ j, T.G j = (L.G j).up n :=
  ScaledFiltrationCompatibility.exists_prime_rich_interval h L n

private def product_differential_height (η : ℝ) (Λ : Finset ℝ) : Set ℝ := ⋃ l ∈ Λ, exists_group_factorization η l

private theorem is_open_height_domain : IsOpen (product_differential_height η Λ) :=
  isOpen_biUnion fun _ _ => isOpen_Ioo

omit [Fact p.Prime] [NeZero p] in
private theorem half_sq_diff_pos {l : ℝ} (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) :
    0 < (specialize_at_vanishing_parameter η l ^ 2 - lo η l ^ 2) / 2 := by
  have analytic_at_of_local_condition : (0 : ℝ) < l := by linarith [h.exists_quartic_decomposition]
  rw [specialize_at_vanishing_parameter, lo]; nlinarith [mul_pos (mul_pos analytic_at_of_local_condition analytic_at_of_local_condition) h.eta_pos, sq_nonneg (l * η)]

omit [NeZero p] in
private theorem affine_relations_of_height_bound (h : PrimeResidueMeasures.SeparatedPrimeScales p η Λ) (eva_108 : Λ.Nonempty)
    (hI : ∀ l ∈ Λ, exists_group_factorization η l ⊆ ima_100 p) {lam : ℝ≥0} (hl : ∀ l ∈ Λ, specialize_at_vanishing_parameter η l ≤ lam) :
    AffineRelationSystem p (recursive_weight_bound (product_differential_height η Λ)) lam := by
  refine ⟨residue_comparison_of_measurable_subset is_open_height_domain.measurableSet (Set.iUnion₂_subset hI), fun μ => ?_, ?_⟩
  · by_cases hμ : μ ∈ product_differential_height η Λ
    · obtain ⟨l, hl', h_arg_5238⟩ := Set.mem_iUnion₂.1 hμ
      rw [recursive_weight_bound, Set.indicator_of_mem hμ, Real.toNNReal_le_iff_le_coe]
      exact h_arg_5238.2.le.trans (hl l hl')
    · rw [recursive_weight_bound, Set.indicator_of_notMem hμ]; exact zero_le
  · have k : pri_101 p (recursive_weight_bound (product_differential_height η Λ)) (recursive_weight_bound (product_differential_height η Λ)) = _ := (separated_scale_measure_bound h hl).1
    rw [k]
    exact Finset.sum_pos (fun l hl' => half_sq_diff_pos (h.par l hl')) eva_108

open Classical in
private theorem exists_coordinate_combination [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D)
    (h : PrimeResidueMeasures.SeparatedPrimeScales p η Λ) (L : ∀ l : Λ, FiltrationBreakpoints D η l) (𝒥 : NormalizedMomentBounds W n η Λ)
    (e : ∀ (l : Λ) (j : Fin n) E, siegel_uniformization_1 E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) =
        ((L l).G (j + 1)).up n E) :
    moment_admissibility 𝒥 := by
  intro eva_108 hI lam hl
  have ok := affine_relations_of_height_bound h eva_108 hI hl
  obtain ⟨k, k₁, mul_ad_eq_zero_of_weights⟩ := separated_scale_measure_bound h hl
  refine ⟨S.exists_simultaneous_valuation_witness (recursive_weight_bound (product_differential_height η Λ)) n, by rw [finite_spectrum_bound, finite_set_scale, ← k, ← k₁]; exact S.moment_bounds_of_normalization ok.pf ok.le,
    by rw [finite_spectrum_bound, ← k]; exact S.exact is_open_height_domain (Set.iUnion₂_subset hI) ok n, fun E a hE => ?_⟩
  rw [S.evaluate_indicator_basis hI 𝒥 (fun l j E hE => (e l j E hE).trans (S.link η l (h.par l l.2) (hI l l.2)
    (L l) (j + 1) _ (weighted_witt_coordinate_set_inclusion.uniform_reduce_prime_power (Nat.succ_le_of_lt j.2) hE)).symm) hE a]
  exact (S.weighted_sum_sq_le ok.pf (InseparableResidueComparison.pol_100 fun l hl => (residue_comparison_of_window_subset (hI l hl)).smul _) hE a).trans
    (mul_le_mul_of_nonneg_left mul_ad_eq_zero_of_weights (by positivity))

private theorem moment_admissibility.exi_102 (c : Core W) {𝒥 : NormalizedMomentBounds c.W' n η Λ} (h : moment_admissibility 𝒥)
    {h_arg_12912 : NormalizedMomentBounds W n η Λ}
    (e : ∀ {σ : Type} [Fintype σ] (E : σ → characteristic_locus → ZMod (p ^ n)) a,
      h_arg_12912.comb E a = c.exi_102 (𝒥.comb E a)) :
    moment_admissibility h_arg_12912 := by
  intro eva_108 hI lam hl
  obtain ⟨ζ, hz, hx, hd⟩ := h eva_108 hI lam hl
  refine ⟨lift_independent_sum c ζ, lift_independent_sum_additivity c hz, BlockNormalForm.exi_102 c hx, fun E a hE => ?_⟩
  rw [number_field_zeta_condition.tendsto_centered_value_log, e]
  exact (c.coordinate_map_isometry.dist_eq _ _).symm ▸ hd E a hE

open Classical in
theorem exists_normalized_moment_bounds_1 (W : prime_measure_space_2 p) (n : ℕ) (η : ℝ) (Λ : Finset ℝ) (h0 : 0 < η)
    (h4 : η < 1 / 4) (hl : ∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ p)
    (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → specialize_at_vanishing_parameter η l ≤ lo η l') (hp : 7 ≤ p) :
    ∃ 𝒥 : NormalizedMomentBounds W n η Λ, (𝒥.normalized_moment_condition_1 ∧ moment_admissibility 𝒥) ∧ ∀ l : Λ, ∃ S : EquivariantResidueModel W n l η,
      ∀ (j : Fin n) E, siegel_uniformization_1 E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) =
        S.exi_102 (S.T.G (j + 1) E) := by
  obtain ⟨c⟩ := degree_bound_of_fiberwise_lifting (exists_ne_zero_ne_one p) W
  obtain ⟨D⟩ := exists_indep_uniform_split (W := c.W')
  obtain ⟨S⟩ := bound_of_linear_weight D hp
  have par : ∀ l ∈ Λ, PrimeLocalAnalysis.HomogeneousEliminationData p η l := fun l hl' =>
    PrimeLocalAnalysis.HomogeneousEliminationData.homogeneous_elimination_data hp h0 h4 (hl l hl').1 (hl l hl').2
  let L : ∀ l : Λ, FiltrationBreakpoints D η l := fun l => (exists_additive_lp_isometry (par l l.2)).some
  choose T hT using fun l : Λ => exists_lifted_interval_quotient (par l l.2) (L l) n
  obtain ⟨𝒥, exists_uniform_affine_relation_bound, unit⟩ := comb_single_eq_step par hd T hp ⟨h0, h4⟩
  obtain ⟨h_arg_12912, h_arg_9138, he⟩ := c.rank_one_measure_comparison 𝒥 exists_uniform_affine_relation_bound
  refine ⟨h_arg_12912, ⟨h_arg_9138, moment_admissibility.exi_102 c (exists_coordinate_combination S ⟨par, hd⟩ L 𝒥
    fun l j E hE => (unit l j E hE).trans (by rw [hT l])) he⟩, fun l => ?_⟩
  let site : EquivariantResidueModel W n l η :=
    { W := c.W'
      φ := c.φ
      eta_100 := c.eta_100 Unit
      map_smul_residue := c.g
      map_eq_orbit_chart := c.F
      T := tower_1 (T l) (par l l.2) }
  refine ⟨site, fun j E hE => ?_⟩
  rw [he]
  exact congrArg c.exi_102 (unit l j E hE)

end Prime

theorem moment_condition_of_uniform_bounds {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {C} (h : d.UniformBoxBounds C) :
    normalized_moment_condition d fun p _ _ _ 𝒥 => moment_admissibility (p := p) 𝒥 := by
  intro n C₀ C₁ h₀
  obtain ⟨c, hc⟩ := siegel_family_uniform_bound (n := n) h h₀ C₁
  obtain ⟨b₀, hb⟩ := eventually_log_power_interval (hc.and ((eventually_pairing_and_power_bounds n (by omega : 1 ≤ C₀)).and (eventually_mul_pow_le_scale 2 1)))
  refine ⟨max b₀ 2, fun b hb' => ⟨max (b * c) (10 * ((n + 4) * C₀ + 21)), ?_⟩⟩
  filter_upwards [hb b (le_of_max_le_left hb'), eventually_ge_atTop 7,
    Real.tendsto_log_atTop.eventually_ge_atTop 3] with J blo_104 h_loc_1075 log_three_mul_bounds Λ hΛ hdisj
  set η := (Real.log J)⁻¹ ^ 2 with hη
  have blm_100 : 2 ≤ b := le_of_max_le_right hb'
  have hJC : J ≤ J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
  have normalized_inverse_data_pow : 9 ≤ Real.log J ^ b := le_trans (by nlinarith) (pow_le_pow_right₀ (by linarith) blm_100)
  have eta_lt_quarter : η < 1 / 4 := by
    rw [hη, inv_pow]; exact inv_lt_of_inv_lt₀ (by norm_num) (by norm_num; nlinarith)
  have exc_100 : ∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ J := fun l hl => by
    have := (blo_104 l (hΛ l hl).1 (hΛ l hl).2).2.2
    rw [pow_one] at this
    exact ⟨by linarith [(hΛ l hl).1], this⟩
  have ex := fun (p : Nat.Primes) (hp : J ^ C₀ ≤ (p : ℕ)) (_ : ((p : ℕ) : ℝ) ≤ 2 * J ^ C₀) =>
    exists_normalized_moment_bounds_1 (A.res p) n η Λ (by positivity) eta_lt_quarter
      (fun l hl => ⟨(exc_100 l hl).1, (exc_100 l hl).2.trans (hJC.trans hp)⟩) hdisj
      (by exact_mod_cast (show (7 : ℝ) ≤ (p : ℕ) by linarith))
  choose 𝒥 h_arg_1708 site h_loc_16293 using ex
  refine ⟨𝒥, fun p h h' => h_arg_1708 p h h', fun l j z L hz hz' hL => ?_⟩
  have P := blo_104 l (hΛ l l.2).1 (hΛ l l.2).2
  let 𝒮 : Inv_100 A n C₀ ⟨J, l⟩ := fun q => site q.1 q.2.1 q.2.2 l
  have h_le_8653 : 10 * Sc.FinitePlacePairing ⟨J, l⟩ n C₀ ≤ z := by
    have h4 : Sc.FinitePlacePairing ⟨J, l⟩ n C₀ ≤ ((n + 4) * C₀ + 21) * Real.log J := P.2.1.2.1
    have := mul_le_mul_of_nonneg_right (show (10 * ((n + 4) * C₀ + 21) : ℝ) ≤
      (max (b * c) (10 * ((n + 4) * C₀ + 21)) : ℕ) by exact_mod_cast le_max_right _ _)
      (show 0 ≤ Real.log J by linarith)
    linarith
  obtain ⟨y, hy, hlift⟩ := P.1 j 𝒮 z h_le_8653 hz' L hL
  obtain ⟨reduction_of_canonical_height_hypotheses, hcard, hlo_168⟩ := hlift
  have hlo_200 : 0 ≤ (l : ℝ) := by linarith [(hΛ l l.2).1]
  refine ⟨y, reduction_of_canonical_height_hypotheses, hy.fin, hy.mean, ?_, ?_, ?_, hcard, fun p h h' hp E I hE h_loc_16511 h_loc_6367 hpr => ?_⟩
  · exact hy.range.2 _ (by simp only [Sc.t]; linarith)
  · exact (hy.range.mono (show (⟨J, l⟩ : Sc).t + 1 ≤ Real.log J + 2 by
      simp only [Sc.t]; linarith)).1
  · refine hy.ht.trans ?_
    have e : Sc.finsum_over_fiber_eq_base_add_ite ⟨J, l⟩ * (((j : ℕ) + 1 : ℕ) : ℝ) * z =
        (1 + 3 / √(Real.log J)) * (j + 1) * lo η l * det_scaled_evaluations_eq_smul η * z := by
      simp only [Sc.finsum_over_fiber_eq_base_add_ite, Sc.t, Sc.weight_pairing_of_twisted_conjugacy]; push_cast; ring
    rw [e]
    gcongr
    calc (l : ℝ) ^ c ≤ (Real.log J ^ b) ^ c := pow_le_pow_left₀ hlo_200 (hΛ l l.2).2 c
      _ = Real.log J ^ (b * c) := (pow_mul _ _ _).symm
      _ ≤ Real.log J ^ _ := pow_le_pow_right₀ (by linarith) (by exact_mod_cast le_max_left _ _)
  · have dep : DependsOn (fun ω => E ω ≠ (L ω : ZMod ((p : ℕ) ^ n))) (I : Set prime_measure_index) :=
      fun ω ω' e => by simp only [depends_on_iff_kernel_condition.2 h_loc_16511 e, depends_on_iff_kernel_condition.2 h_loc_6367 e]
    have hat : prime_power_residue_family_condition ⟨J, l⟩ E L := ⟨hE, by
      simpa [derivation_residue_set, event_weight_eq_finite_weight dep] using hpr⟩
    rw [h_loc_16293 p h h' l j E hE]
    refine (hlo_168 ⟨p, h, h'⟩ hp E hat).trans ?_
    simp only [Sc.eval_append_rename_right, Sc.t]
    linarith [show (0 : ℝ) ≤ (Real.log J)⁻¹ ^ 5 by positivity]

end Ari_102.Pri_101
