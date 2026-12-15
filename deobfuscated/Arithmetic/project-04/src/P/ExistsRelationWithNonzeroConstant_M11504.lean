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
  Λ.Nonempty → (∀ l ∈ Λ, exists_group_factorization η l ⊆ ima_100 p) → ∀ lam : ℝ≥0, (∀ l ∈ Λ, specialize_at_vanishing_parameter η l ≤ lam) → ∃ ζ : number_field_zeta_condition.IndependentSum W n,
    number_field_zeta_condition.IndependentSumAdditivity ζ (finite_spectrum_bound η Λ) (finite_set_scale η Λ) lam ∧ BlockNormalForm ζ (finite_spectrum_bound η Λ) ∧
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → characteristic_locus → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0),
      siegel_uniformization_1 (fun ω α => E α ω) →
      dist (ζ E a) (number_field_zeta_condition.tendsto_centered_value_log 𝒥 E a) ^ 2 ≤ n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * (Λ.card * det_scaled_evaluations_eq_smul η))

set_option linter.unusedSectionVars false in
theorem exists_lifted_interval_quotient [W.IsDense] {D : CommonMeasureFamily W} {l : ℝ} (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) (L : FiltrationBreakpoints D η l) (n : ℕ) :
    ∃ T : SubobjectIntervalQuotient D n η l, ∀ j, T.G j = (L.G j).up n :=
  ScaledFiltrationCompatibility.exists_prime_rich_interval h L n

private def product_differential_height (η : ℝ) (Λ : Finset ℝ) : Set ℝ := ⋃ l ∈ Λ, exists_group_factorization η l

private theorem is_open_height_domain : IsOpen (product_differential_height η Λ) := isOpen_biUnion fun _ _ => isOpen_Ioo

omit [Fact p.Prime] [NeZero p] in
private theorem product_differential_height_subset (hI : ∀ l ∈ Λ, exists_group_factorization η l ⊆ ima_100 p) : product_differential_height η Λ ⊆ ima_100 p := Set.iUnion₂_subset hI

omit [Fact p.Prime] [NeZero p] in
private theorem finite_spectrum_bound_pos (h : PrimeResidueMeasures.SeparatedPrimeScales p η Λ) (eva_108 : Λ.Nonempty) : 0 < finite_spectrum_bound η Λ := by
  refine Finset.sum_pos (fun l hl => ?_) eva_108
  obtain ⟨-, eta_pos, eta_lt_quarter, exists_square_decomposition_of_quartic, -⟩ := h.par l hl
  have lo_pos_and_le : 0 < lo η l := mul_pos (by linarith) (by linarith)
  have lo_lt_hi : lo η l < specialize_at_vanishing_parameter η l := by rw [lo, specialize_at_vanishing_parameter]; nlinarith
  nlinarith

omit [NeZero p] in
private theorem affine_relations_of_height_bound (h : PrimeResidueMeasures.SeparatedPrimeScales p η Λ) (eva_108 : Λ.Nonempty) (hI : ∀ l ∈ Λ, exists_group_factorization η l ⊆ ima_100 p) {lam : ℝ≥0}
    (hl : ∀ l ∈ Λ, specialize_at_vanishing_parameter η l ≤ lam) : AffineRelationSystem p (recursive_weight_bound (product_differential_height η Λ)) lam where
  pf := residue_comparison_of_measurable_subset is_open_height_domain.measurableSet (product_differential_height_subset hI)
  le μ := by
    refine Set.indicator_apply_le' (fun hμ => ?_) fun _ => zero_le
    obtain ⟨l, h_loc_9020, hμ⟩ := Set.mem_iUnion₂.1 hμ
    exact Real.toNNReal_le_iff_le_coe.2 (hμ.2.le.trans (hl l h_loc_9020))
  pos := (separated_scale_measure_bound h hl).1 ▸ finite_spectrum_bound_pos h eva_108

open Classical in
private theorem exists_coordinate_combination [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) (h : PrimeResidueMeasures.SeparatedPrimeScales p η Λ)
    (L : ∀ l : Λ, FiltrationBreakpoints D η l) (𝒥 : NormalizedMomentBounds W n η Λ) (e : ∀ (l : Λ) (j : Fin n) E, siegel_uniformization_1 E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = ((L l).G (j + 1)).up n E) :
    moment_admissibility 𝒥 := by
  intro eva_108 hI lam hl
  have ok := affine_relations_of_height_bound h eva_108 hI hl
  obtain ⟨exists_integral_lift_of_integer, frequency_weight_1, mab_100⟩ := separated_scale_measure_bound h hl
  have zeta := S.moment_bounds_of_normalization (n := n) ok.pf ok.le
  have exact := S.exact is_open_height_domain (product_differential_height_subset hI) ok n
  rw [product_differential_height, exists_integral_lift_of_integer] at zeta exact
  rw [frequency_weight_1] at zeta
  refine ⟨_, zeta, exact, fun E a hE => ?_⟩
  have link : ∀ (l : Λ) (j : Fin n) E, siegel_uniformization_1 E → 𝒥.comb (fun _ : Unit => E)
      (fun q => if q.2 = (l, j) then 1 else 0) = S.G (window_indicator η l) n (j + 1) E := fun l j E hE => by
    rw [e l j E hE]
    exact (S.link η l (h.par l l.2) (hI l l.2) (L l) _ _ (weighted_witt_coordinate_set_inclusion.uniform_reduce_prime_power j.2 hE)).symm
  have steps : InseparableResidueComparison p (∑ l ∈ Λ, (lo η l).toNNReal • window_indicator η l) := InseparableResidueComparison.pol_100 fun l hl => (residue_comparison_of_window_subset (hI l hl)).smul _
  rw [S.evaluate_indicator_basis hI 𝒥 link hE a]
  exact (S.weighted_sum_sq_le ok.pf steps hE a).trans (mul_le_mul_of_nonneg_left mab_100 (by positivity))

private theorem moment_admissibility.exi_102 (c : Core W) {𝒥 : NormalizedMomentBounds c.W' n η Λ} (h : moment_admissibility 𝒥) {h_arg_12912 : NormalizedMomentBounds W n η Λ}
    (e : ∀ {σ : Type} [Fintype σ] (E : σ → characteristic_locus → ZMod (p ^ n)) a, h_arg_12912.comb E a = c.exi_102 (𝒥.comb E a)) :
    moment_admissibility h_arg_12912 := by
  intro eva_108 hI lam hl
  obtain ⟨ζ, zeta, exact, mab_100⟩ := h eva_108 hI lam hl
  refine ⟨lift_independent_sum c ζ, lift_independent_sum_additivity c zeta, exact.exi_102 c, fun E a hE => ?_⟩
  have tendsto_centered_value_log : number_field_zeta_condition.tendsto_centered_value_log h_arg_12912 E a = c.exi_102 (number_field_zeta_condition.tendsto_centered_value_log 𝒥 E a) := e _ _
  rw [tendsto_centered_value_log]
  exact (congrArg (· ^ 2) (c.coordinate_map_isometry.dist_eq _ _)).trans_le (mab_100 E a hE)

open Classical in
theorem exists_normalized_moment_bounds_1 (W : prime_measure_space_2 p) (n : ℕ) (η : ℝ) (Λ : Finset ℝ) (h0 : 0 < η) (h4 : η < 1 / 4)
    (hl : ∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ p) (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → specialize_at_vanishing_parameter η l ≤ lo η l') (hp : 7 ≤ p) :
    ∃ 𝒥 : NormalizedMomentBounds W n η Λ, (𝒥.normalized_moment_condition_1 ∧ moment_admissibility 𝒥) ∧ ∀ l : Λ, ∃ S : EquivariantResidueModel W n l η, ∀ (j : Fin n) E, siegel_uniformization_1 E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = S.exi_102 (S.T.G (j + 1) E) := by
  obtain ⟨c⟩ := degree_bound_of_fiberwise_lifting (exists_ne_zero_ne_one p) W
  obtain ⟨D⟩ := exists_indep_uniform_split (W := c.W')
  obtain ⟨S⟩ := bound_of_linear_weight D hp
  have h : ∀ l ∈ Λ, PrimeLocalAnalysis.HomogeneousEliminationData p η l := fun l h => ⟨hp, h0, h4, (hl l h).1, (hl l h).2⟩
  have L : ∀ l : Λ, FiltrationBreakpoints D η l := fun l => (exists_additive_lp_isometry (h l l.2)).some
  choose T hT using fun l : Λ => exists_lifted_interval_quotient (h l l.2) (L l) n
  obtain ⟨𝒥, hK, e⟩ := comb_single_eq_step h hd T hp ⟨h0, h4⟩
  obtain ⟨h_arg_12912, hK', e'⟩ := c.rank_one_measure_comparison 𝒥 hK
  have ex : moment_admissibility 𝒥 := exists_coordinate_combination S ⟨h, hd⟩ L 𝒥 fun l j E hE => by rw [e l j E hE, hT]
  exact ⟨h_arg_12912, ⟨hK', ex.exi_102 c e'⟩, fun l => ⟨⟨c.W', c.φ, c.eta_100 Unit, c.g, c.F, tower_1 (T l) (h l l.2)⟩,
    fun j E hE => (e' _ _).trans (congrArg c.exi_102 (e l j E hE))⟩⟩
end Prime

theorem moment_condition_of_uniform_bounds {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {C} (h : d.UniformBoxBounds C) :
    normalized_moment_condition d fun p _ _ _ 𝒥 => moment_admissibility (p := p) 𝒥 := by
  intro n C₀ C₁ h₀
  obtain ⟨c, hc⟩ := siegel_family_uniform_bound (n := n) h h₀ C₁
  obtain ⟨b₀, hb⟩ := eventually_log_power_interval (hc.and ((eventually_pairing_and_power_bounds n (C₀ := C₀) (by omega)).and (eventually_scale_bounds.and (eventually_mul_pow_le_scale 2 1))))
  refine ⟨b₀, fun b hb₀ => ⟨max (b * c) (10 * ((n + 4) * C₀ + 21)), ?_⟩⟩
  filter_upwards [hb b hb₀, eventually_ge_atTop (7 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 3]
    with J H blo_104 ht Λ hΛ hd
  have hη : (0 : ℝ) < (Real.log J)⁻¹ ^ 2 := by positivity
  have complex_coordinates : (Real.log J)⁻¹ ^ 2 < 1 / 4 := by
    rw [inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]; nlinarith
  have hJC : J ≤ J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
  have ex := fun (p : Nat.Primes) (h₁ : J ^ C₀ ≤ (p : ℕ)) (_ : ((p : ℕ) : ℝ) ≤ 2 * J ^ C₀) =>
    exists_normalized_moment_bounds_1 (p := p) (A.res p) n _ Λ hη complex_coordinates (fun l hl => by
      obtain ⟨-, -, ⟨k₁, k₂, -⟩, k₃⟩ := H l (hΛ l hl).1 (hΛ l hl).2
      exact ⟨k₁.trans k₂, by simp only [pow_one] at k₃; linarith⟩) hd
      (by exact_mod_cast (blo_104.trans hJC).trans h₁)
  choose 𝒥 hKN S hS using ex
  refine ⟨𝒥, hKN, fun l j z L hz hz' hL => ?_⟩
  obtain ⟨hT, ⟨-, hD, -⟩, ⟨k₁, k₂, -⟩, -⟩ := H l (hΛ l l.2).1 (hΛ l l.2).2
  have hz₀ : 10 * Sc.FinitePlacePairing ⟨J, l⟩ n C₀ ≤ z := by
    refine le_trans ?_ hz
    have : ((10 * ((n + 4) * C₀ + 21) : ℕ) : ℝ) ≤ (max (b * c) (10 * ((n + 4) * C₀ + 21)) : ℕ) := by
      exact_mod_cast le_max_right _ _
    have h2 := mul_le_mul_of_nonneg_right this (show 0 ≤ Real.log J by linarith)
    simp only [Sc.t] at hD
    push_cast at h2 ⊢
    linarith
  obtain ⟨y, hy, reduction_of_canonical_height_hypotheses, h_loc_9509, hlo_168⟩ := hT j (fun p => S p.1 p.2.1 p.2.2 l) z hz₀ hz' L hL
  refine ⟨y, reduction_of_canonical_height_hypotheses, hy.fin, hy.mean, hy.range.2 _ (by simp [Sc.t]), ?_, hy.ht.trans ?_, h_loc_9509, ?_⟩
  · exact top_le_iff.1 (hy.range.1 ▸ y.anti (by simp [Sc.t]))
  · have h1 : (l : ℝ) ^ c ≤ Real.log J ^ max (b * c) (10 * ((n + 4) * C₀ + 21)) :=
      (pow_le_pow_left₀ (by linarith [k₁.trans k₂]) (hΛ l l.2).2 c).trans
        (by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (le_max_left _ _))
    simp only [Sc.finsum_over_fiber_eq_base_add_ite, Sc.t, Sc.weight_pairing_of_twisted_conjugacy]
    push_cast
    nlinarith [h1]
  · intro p h₁ h₂ hp E I hE hI hI' hpr
    have h_linIndep_45 : DependsOn (fun ω => E ω ≠ derivation_residue_set _ L ω) (I : Set prime_measure_index) := fun ω ω' hω => by
      simp only [derivation_residue_set, depends_on_iff_kernel_condition.2 hI hω, depends_on_iff_kernel_condition.2 hI' hω]
    have := hlo_168 ⟨p, h₁, h₂⟩ hp E ⟨hE, (event_weight_eq_finite_weight h_linIndep_45).trans_le hpr⟩
    rw [hS p h₁ h₂ l j E hE]
    have h5 : (0 : ℝ) ≤ (Real.log J)⁻¹ ^ 5 := by positivity
    exact this.trans (by simp only [Sc.eval_append_rename_right, Sc.t]; linarith)

end Ari_102.Pri_101
