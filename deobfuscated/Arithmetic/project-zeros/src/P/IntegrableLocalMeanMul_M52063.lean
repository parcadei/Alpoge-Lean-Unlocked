module
public import P.MeasurableSetBoundedAdjointIndices_M85189
public import P.BoundedThetaMeasureWitness_M80052
public import P.PairingResidueWeights_M05742
public import P.FamilyBoundSmulOfLe_M32778
public import P.PolynomialExpressionBoundMapOfMonomial_M47207

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.PrimePolynomialMeasure.ContinuousIntegrals_1

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.DiscreteScaleBounds ExtendedRiemannHypothesis_1.PrimePolynomialMeasure

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {r n : ℕ}
  {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)}

def sign_order_data_of_scalar_and_families (r : ℕ) (a : ℝ≥0) (b c : ℕ → ℝ → ℝ≥0) : SignOrderData r := fun i j μ =>
  ((r - (i : ℕ) : ℕ) : ℝ≥0) * min (a * b j μ) μ.toNNReal + a * c j μ

def weighted_sign_order (r : ℕ) (a : ℝ≥0) (b : ℕ → ℝ → ℝ≥0) : SignOrderData r := fun i j μ =>
  ((r - (i : ℕ) : ℕ) : ℝ≥0) * (a * b j μ - μ.toNNReal)

theorem combined_profile_bound (r : ℕ) (a : ℝ≥0) (b c : ℕ → ℝ → ℝ≥0) :
    a • sign_order_of_bounds r b c = sign_order_data_of_scalar_and_families r a b c + weighted_sign_order r a b := by
  funext i j μ
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, sign_order_of_bounds, sign_order_data_of_scalar_and_families, weighted_sign_order]
  have h : min (a * b j μ) μ.toNNReal + (a * b j μ - μ.toNNReal) = a * b j μ := by
    rcases le_total (a * b j μ) μ.toNNReal with h | h
    · rw [min_eq_left h, tsub_eq_zero_of_le h, add_zero]
    · rw [min_eq_right h, add_tsub_cancel_of_le h]
  calc a * (((r - (i : ℕ) : ℕ) : ℝ≥0) * b j μ + c j μ)
      = ((r - (i : ℕ) : ℕ) : ℝ≥0) * (a * b j μ) + a * c j μ := by ring
    _ = ((r - (i : ℕ) : ℕ) : ℝ≥0) * (min (a * b j μ) μ.toNNReal + (a * b j μ - μ.toNNReal)) + a * c j μ := by
        rw [h]
    _ = _ := by ring

theorem sign_order_condition_of_triple (L : Non_100 p n) : sign_order_condition_1 n (sign_order_data_of_scalar_and_families r L.a L.b L.c) := by
  intro i
  obtain ⟨dedekind_bound_of_eliminant, ⟨block_fractional_action, h_loc_7283⟩, hba, hbz⟩ := L.nonnegative_family_bound_at_b
  obtain ⟨commute_adjoin_of_commute_pow, ⟨Int_101, hBc⟩, hca, hcz⟩ := L.nonnegative_family_bound_at_c
  refine ⟨fun m => ?_, ⟨((r - (i : ℕ) : ℕ) : ℝ≥0) * (L.a * block_fractional_action) + L.a * Int_101, fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · show Measurable fun μ : ℝ => ((r - (i : ℕ) : ℕ) : ℝ≥0) * min (L.a * L.b m μ) μ.toNNReal + L.a * L.c m μ
    exact (measurable_const.mul ((measurable_const.mul (dedekind_bound_of_eliminant m)).min measurable_real_toNNReal)).add
      (measurable_const.mul (commute_adjoin_of_commute_pow m))
  · exact add_le_add (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans
      (mul_le_mul_of_nonneg_left (h_loc_7283 m μ) (by positivity))) (by positivity))
      (mul_le_mul_of_nonneg_left (hBc m μ) (by positivity))
  · exact add_le_add (mul_le_mul_of_nonneg_left (min_le_min (mul_le_mul_of_nonneg_left (hba m μ) (by positivity))
      le_rfl) (by positivity)) (mul_le_mul_of_nonneg_left (hca m μ) (by positivity))
  · have analytic_polynomial_condition_of_special_linear := hbz m (L.generation_degree_le.trans hm)
    have hc0 := hcz m (L.generation_degree_le.trans hm)
    have hz : ∀ x : ℝ≥0, min 0 x = 0 := fun x => min_eq_left zero_le
    funext μ
    simp [sign_order_data_of_scalar_and_families, analytic_polynomial_condition_of_special_linear, hc0, hz]

theorem sign_order_condition_of_pair (L : Non_100 p n) : sign_order_condition_1 n (weighted_sign_order r L.a L.b) := by
  intro i
  obtain ⟨dedekind_bound_of_eliminant, ⟨block_fractional_action, h_loc_7283⟩, hba, hbz⟩ := L.nonnegative_family_bound_at_b
  refine ⟨fun m => ?_, ⟨((r - (i : ℕ) : ℕ) : ℝ≥0) * (L.a * block_fractional_action), fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · show Measurable fun μ : ℝ => ((r - (i : ℕ) : ℕ) : ℝ≥0) * (L.a * L.b m μ - μ.toNNReal)
    exact measurable_const.mul ((measurable_const.mul (dedekind_bound_of_eliminant m)).sub measurable_real_toNNReal)
  · exact mul_le_mul_of_nonneg_left (tsub_le_self.trans (mul_le_mul_of_nonneg_left (h_loc_7283 m μ) (by positivity)))
      (by positivity)
  · exact mul_le_mul_of_nonneg_left (tsub_le_tsub_right (mul_le_mul_of_nonneg_left (hba m μ) (by positivity)) _)
      (by positivity)
  · have analytic_polynomial_condition_of_special_linear := hbz m (L.generation_degree_le.trans hm)
    funext μ
    simp [weighted_sign_order, analytic_polynomial_condition_of_special_linear]

theorem cubic_profile_growth (L : Non_100 p n) : denominator_growth_condition p (sign_order_data_of_scalar_and_families r L.a L.b L.c) := by
  intro i j μ _
  simp only [sign_order_data_of_scalar_and_families]
  have h : r - ((i.succ : Fin (r + 1)) : ℕ) ≤ r - ((i.castSucc : Fin (r + 1)) : ℕ) := by
    show r - ((i : ℕ) + 1) ≤ r - (i : ℕ)
    omega
  have h' : ((r - ((i.succ : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) ≤ ((r - ((i.castSucc : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) :=
    Nat.cast_le.2 h
  exact add_le_add (mul_le_mul_of_nonneg_right h' (by positivity)) le_rfl

theorem quadratic_profile_growth (L : Non_100 p n) : denominator_growth_condition p (weighted_sign_order r L.a L.b) := by
  intro i j μ _
  simp only [weighted_sign_order]
  have h : r - ((i.succ : Fin (r + 1)) : ℕ) ≤ r - ((i.castSucc : Fin (r + 1)) : ℕ) := by
    show r - ((i : ℕ) + 1) ≤ r - (i : ℕ)
    omega
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) (by positivity)

theorem profile_successor_bound (L : Non_100 p n) (i : Fin r) (l : ℕ) (μ : ℝ) :
    sign_order_data_of_scalar_and_families r L.a L.b L.c i.castSucc l μ ≤ sign_order_data_of_scalar_and_families r L.a L.b L.c i.succ l μ + μ.toNNReal := by
  simp only [sign_order_data_of_scalar_and_families]
  have h : r - ((i.castSucc : Fin (r + 1)) : ℕ) = r - ((i.succ : Fin (r + 1)) : ℕ) + 1 := by
    show r - (i : ℕ) = r - ((i : ℕ) + 1) + 1
    have := i.2
    omega
  rw [h, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  have hm : min (L.a * L.b l μ) μ.toNNReal ≤ μ.toNNReal := min_le_right _ _
  calc _ = ((r - ((i.succ : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) * min (L.a * L.b l μ) μ.toNNReal + L.a * L.c l μ +
        min (L.a * L.b l μ) μ.toNNReal := by ring
    _ ≤ _ := add_le_add le_rfl hm
omit [Fact p.Prime] in
private theorem ae_mem_fundamental_interval : ∀ᵐ μ ∂(rea_101 p), μ ∈ Set.Ico (1 : ℝ) p := by
  unfold rea_101
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ico)

private theorem integrable_local_mean_mul {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g)
    (hfB : ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, f μ ≤ B) (hgB : ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, g μ ≤ B) :
    Integrable (fun μ => (com_125.mat_100 p f μ : ℝ) * (com_125.mat_100 p g μ : ℝ)) (rea_101 p) := by
  obtain ⟨ProductCoordinateModel, hBf⟩ := hfB
  obtain ⟨TorsionUniformization_1, hBg⟩ := hgB
  have matrix_coordinate_polynomial_of_nondegenerate : Measurable (com_125.mat_100 p f) := hf.indicator com_125.Cone.mea_101
  have scaled_observable_preserves_invariant_tensors : Measurable (com_125.mat_100 p g) := hg.indicator com_125.Cone.mea_101
  refine Integrable.of_bound (matrix_coordinate_polynomial_of_nondegenerate.coe_nnreal_real.mul scaled_observable_preserves_invariant_tensors.coe_nnreal_real).aestronglyMeasurable
    ((ProductCoordinateModel : ℝ) * TorsionUniformization_1) ?_
  filter_upwards [ae_mem_fundamental_interval (p := p)] with μ hμ
  have h1 : com_125.mat_100 p f μ ≤ ProductCoordinateModel := by
    unfold com_125.mat_100
    exact (Set.indicator_le_self _ _ μ).trans (hBf μ hμ)
  have h2 : com_125.mat_100 p g μ ≤ TorsionUniformization_1 := by
    unfold com_125.mat_100
    exact (Set.indicator_le_self _ _ μ).trans (hBg μ hμ)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact_mod_cast mul_le_mul' h1 h2

private theorem sum_centered_weights_eq_zero (r : ℕ) : ∑ i : Fin (r + 1), ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation r i = 0 := by
  have h2 : (∑ i : Fin (r + 1), ((i : ℕ) : ℝ)) * 2 = ((r : ℝ) + 1) * r := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)) (r + 1)]
    have h := Finset.sum_range_id_mul_two (r + 1)
    rw [Nat.add_sub_cancel] at h
    have h' := congrArg (Nat.cast : ℕ → ℝ) h
    push_cast at h'
    linarith
  simp only [ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  linarith

private theorem centered_weight_rev (i : Fin (r + 1)) : ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation r (Fin.rev i) = -ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation r i := by
  have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.1 i.2
  have e : r + 1 - ((i : ℕ) + 1) = r - (i : ℕ) := by omega
  simp only [ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation, Fin.val_rev, e, Nat.cast_sub hi]
  ring
theorem sign_profile_distance (L : Non_100 p n) :
    3 * (sign_order_distance p n (sign_order_data_of_scalar_and_families r L.a L.b L.c) (sign_order_data_of_two_families r L.a L.b L.c) +
      sign_order_pairing p n (weighted_sign_order r L.a L.b) (sign_order_data_of_two_families r L.a L.b L.c)) - sign_order_measure p n (sign_order_data_of_two_families r L.a L.b L.c) =
      sign_order_distance p n (sign_order_data_of_two_families r L.a L.b L.c) (sign_order_data_of_two_families r L.a L.b L.c) := by
  have h_loc_17860 : sign_order_condition_1 n (sign_order_data_of_scalar_and_families r L.a L.b L.c) := sign_order_condition_of_triple L
  have h_loc_4551 : sign_order_condition_1 n (weighted_sign_order r L.a L.b) := sign_order_condition_of_pair L
  have h_le_1872 : sign_order_condition_1 n (sign_order_data_of_two_families r L.a L.b L.c) := PrimeIntegrability_1.profile_sign_order L
  set Y := sign_order_data_of_scalar_and_families r L.a L.b L.c with hY
  set X := weighted_sign_order r L.a L.b with hX
  set K := sign_order_data_of_two_families r L.a L.b L.c with hK
  have exists_uniform_lattice_bound_1 : ∀ {T : SignOrderData r}, sign_order_condition_1 n T → ∀ i j, ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, T i j μ ≤ B :=
    fun hT i j => by
      obtain ⟨-, ⟨B, hB⟩, -, -⟩ := hT i
      exact ⟨B, fun μ _ => hB j μ⟩
  have h_loc_6382 : ∀ {T : SignOrderData r}, sign_order_condition_1 n T → ∀ i j, Measurable (T i j) := fun hT i j => (hT i).1 j
  have transport_cartan_weight : Measurable fun μ : ℝ => μ.toNNReal := measurable_real_toNNReal
  have h_loc_20493 : ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, (fun μ : ℝ => μ.toNNReal) μ ≤ B :=
    ⟨(p : ℝ).toNNReal, fun μ hμ => Real.toNNReal_le_toNNReal hμ.2.le⟩
  have sublattice_degree_inequalities : ∀ i j, Integrable (fun μ => (com_125.mat_100 p (Y i j) μ : ℝ) * (com_125.mat_100 p (K i j) μ : ℝ)) (rea_101 p) :=
    fun i j => integrable_local_mean_mul (h_loc_6382 h_loc_17860 i j) (h_loc_6382 h_le_1872 i j) (exists_uniform_lattice_bound_1 h_loc_17860 i j) (exists_uniform_lattice_bound_1 h_le_1872 i j)
  have two_mul_I_ne_zero : ∀ i j, Integrable (fun μ => (com_125.mat_100 p (X i j) μ : ℝ) *
      (com_125.mat_100 p (K (Fin.rev i) j) μ : ℝ)) (rea_101 p) :=
    fun i j => integrable_local_mean_mul (h_loc_6382 h_loc_4551 i j) (h_loc_6382 h_le_1872 _ j) (exists_uniform_lattice_bound_1 h_loc_4551 i j) (exists_uniform_lattice_bound_1 h_le_1872 _ j)
  have modular_matrix_family : ∀ i j, Integrable (fun μ => (com_125.mat_100 p (K i j) μ : ℝ) *
      (com_125.mat_100 p (fun μ : ℝ => μ.toNNReal) μ : ℝ)) (rea_101 p) :=
    fun i j => integrable_local_mean_mul (h_loc_6382 h_le_1872 i j) transport_cartan_weight (exists_uniform_lattice_bound_1 h_le_1872 i j) h_loc_20493
  have h_loc_7389 : ∀ i j, Integrable (fun μ => (com_125.mat_100 p (K i j) μ : ℝ) * (com_125.mat_100 p (K i j) μ : ℝ)) (rea_101 p) :=
    fun i j => integrable_local_mean_mul (h_loc_6382 h_le_1872 i j) (h_loc_6382 h_le_1872 i j) (exists_uniform_lattice_bound_1 h_le_1872 i j) (exists_uniform_lattice_bound_1 h_le_1872 i j)
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ j μ, ∑ i : Fin (r + 1), (3 * ((com_125.mat_100 p (Y i j) μ : ℝ) * (com_125.mat_100 p (K i j) μ : ℝ)) +
      3 * ((com_125.mat_100 p (X i j) μ : ℝ) * (com_125.mat_100 p (K (Fin.rev i) j) μ : ℝ)) -
      2 * (ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation r i * ((com_125.mat_100 p (K i j) μ : ℝ) * (com_125.mat_100 p (fun μ : ℝ => μ.toNNReal) μ : ℝ)))) =
      ∑ i : Fin (r + 1), (com_125.mat_100 p (K i j) μ : ℝ) * (com_125.mat_100 p (K i j) μ : ℝ) := by
    intro j μ
    by_cases hm : μ ∈ ima_100 p
    swap
    · simp [com_125.mat_100, Set.indicator_of_notMem hm]
    simp only [com_125.mat_100, Set.indicator_of_mem hm]
    by_cases hh : μ ∈ real_parameter_region (L.a : ℝ)
    swap
    · have h0 : ∀ i, K i j μ = 0 := fun i => by
        simp only [hK, sign_order_data_of_two_families]
        exact Set.indicator_of_notMem hh _
      simp [h0]
    have ha' : (0 : ℝ) < L.a := NNReal.coe_pos.2 L.a_pos
    have h_loc_9494 : (0.76 : ℝ) * L.a ≤ μ := hh
    have hμ0 : 0 ≤ μ := by linarith
    have hB0 : (0 : ℝ) ≤ L.b j μ := NNReal.coe_nonneg _
    have analytic_geometry : (0 : ℝ) ≤ L.c j μ := NNReal.coe_nonneg _
    obtain ⟨m, h_le_3771⟩ : ∃ m : ℝ, m = min ((L.a : ℝ) * (L.b j μ : ℝ)) μ := ⟨_, rfl⟩
    obtain ⟨x, hxd⟩ : ∃ x : ℝ, x = max ((L.a : ℝ) * (L.b j μ : ℝ) - μ) 0 := ⟨_, rfl⟩
    obtain ⟨g, hgd⟩ : ∃ g : ℝ, g = prime_weight_term (L.a : ℝ) L.b j μ := ⟨_, rfl⟩
    obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 3 * (L.a : ℝ) * ((L.c j μ : ℝ) + (r : ℝ) * (L.b j μ : ℝ) / 2) := ⟨_, rfl⟩
    have hg' : g = max 0 (6 * m - 3 * (L.a : ℝ) * (L.b j μ : ℝ) - 2 * μ) := by rw [hgd, h_le_3771]; rfl
    have h_le_8669 : m + x = (L.a : ℝ) * (L.b j μ : ℝ) := by
      rw [h_le_3771, hxd]
      rcases le_total ((L.a : ℝ) * (L.b j μ : ℝ)) μ with h | h
      · rw [min_eq_left h, max_eq_right (by linarith)]; ring
      · rw [min_eq_right h, max_eq_left (by linarith)]; ring
    have hgg : g * (6 * m - 3 * (L.a : ℝ) * (L.b j μ : ℝ) - 2 * μ) = g ^ 2 := by
      rw [hg']
      rcases le_total (6 * m - 3 * (L.a : ℝ) * (L.b j μ : ℝ) - 2 * μ) 0 with h | h
      · rw [max_eq_left h]; ring
      · rw [max_eq_right h]; ring
    have hg0 : 0 ≤ g := by rw [hg']; exact le_max_left _ _
    have h_le_472 : g ≤ 3 * (L.a : ℝ) * (L.b j μ : ℝ) := by
      rw [hg']
      refine max_le (by positivity) ?_
      have : m ≤ (L.a : ℝ) * (L.b j μ : ℝ) := by rw [h_le_3771]; exact min_le_left _ _
      linarith
    have hρ : ∀ i : Fin (r + 1), -((r : ℝ) / 2) ≤ ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation r i ∧ ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation r i ≤ (r : ℝ) / 2 := fun i => by
      have hi : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 i.2
      have mul_vec_mem_kernel : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
      simp only [ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation]
      constructor <;> linarith
    have h_loc_7200 : ∀ i, (K i j μ : ℝ) = A + g * ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation r i := fun i => by
      have e : K i j μ = (A + g * ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation r i).toNNReal := by
        rw [hA, hgd]
        simp only [hK, sign_order_data_of_two_families]
        exact Set.indicator_of_mem hh _
      obtain ⟨h1, -⟩ := hρ i
      rw [e, Real.coe_toNNReal]
      rw [hA]
      nlinarith [mul_nonneg (sub_nonneg.2 h_le_472) (show (0 : ℝ) ≤ (r : ℝ) / 2 by positivity),
        mul_nonneg hg0 (show 0 ≤ ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation r i + (r : ℝ) / 2 by linarith), mul_nonneg ha'.le analytic_geometry]
    have h_loc_2056 : ∀ i : Fin (r + 1), (Y i j μ : ℝ) = ((r : ℝ) / 2 + ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation r i) * m + (L.a : ℝ) * L.c j μ :=
      fun i => by
        have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.1 i.2
        simp only [hY, sign_order_data_of_scalar_and_families, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_min,
          Real.coe_toNNReal _ hμ0, Nat.cast_sub hi, ← h_le_3771, ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation]
        ring
    have h_loc_5661 : ∀ i : Fin (r + 1), (X i j μ : ℝ) = ((r : ℝ) / 2 + ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation r i) * x := fun i => by
      have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.1 i.2
      simp only [hX, weighted_sign_order, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_sub_def,
        Real.coe_toNNReal _ hμ0, Nat.cast_sub hi, ← hxd, ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation]
      ring
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl (g := fun i => (3 * m * A + 3 * ((r : ℝ) / 2 * m + (L.a : ℝ) * L.c j μ) * g +
        3 * x * A - 3 * ((r : ℝ) / 2) * x * g - 2 * μ * A - 2 * A * g) * ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation r i) (fun i _ => by
        rw [h_loc_2056 i, h_loc_5661 i, h_loc_7200 i, h_loc_7200 (Fin.rev i), centered_weight_rev, Real.coe_toNNReal _ hμ0]
        linear_combination (3 * ((r : ℝ) / 2) * A - 3 * g * ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation r i ^ 2) * h_le_8669 +
          ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation r i ^ 2 * hgg - A * hA),
      ← Finset.mul_sum, sum_centered_weights_eq_zero, mul_zero]
  have hL : 3 * (sign_order_distance p n Y K + sign_order_pairing p n X K) - sign_order_measure p n K = ∑ j ∈ Finset.range n, ∫ μ, ∑ i : Fin (r + 1),
      (3 * ((com_125.mat_100 p (Y i j) μ : ℝ) * (com_125.mat_100 p (K i j) μ : ℝ)) +
      3 * ((com_125.mat_100 p (X i j) μ : ℝ) * (com_125.mat_100 p (K (Fin.rev i) j) μ : ℝ)) -
      2 * (ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation r i * ((com_125.mat_100 p (K i j) μ : ℝ) * (com_125.mat_100 p (fun μ : ℝ => μ.toNNReal) μ : ℝ)))) ∂rea_101 p := by
    have e : ∀ j, ∫ μ, ∑ i : Fin (r + 1),
        (3 * ((com_125.mat_100 p (Y i j) μ : ℝ) * (com_125.mat_100 p (K i j) μ : ℝ)) +
        3 * ((com_125.mat_100 p (X i j) μ : ℝ) * (com_125.mat_100 p (K (Fin.rev i) j) μ : ℝ)) -
        2 * (ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation r i * ((com_125.mat_100 p (K i j) μ : ℝ) * (com_125.mat_100 p (fun μ : ℝ => μ.toNNReal) μ : ℝ)))) ∂rea_101 p =
        ∑ i : Fin (r + 1), (3 * pri_101 p (com_125.mat_100 p (Y i j)) (com_125.mat_100 p (K i j)) +
          3 * pri_101 p (com_125.mat_100 p (X i j)) (com_125.mat_100 p (K (Fin.rev i) j)) -
          2 * (ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation r i * pri_101 p (com_125.mat_100 p (K i j)) (com_125.mat_100 p fun μ : ℝ => μ.toNNReal))) := fun j => by
      have hI : ∀ i, Integrable (fun μ => 3 * ((com_125.mat_100 p (Y i j) μ : ℝ) * (com_125.mat_100 p (K i j) μ : ℝ)) +
          3 * ((com_125.mat_100 p (X i j) μ : ℝ) * (com_125.mat_100 p (K (Fin.rev i) j) μ : ℝ))) (rea_101 p) :=
        fun i => ((sublattice_degree_inequalities i j).const_mul 3).add ((two_mul_I_ne_zero i j).const_mul 3)
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_sub (hI i) (((modular_matrix_family i j).const_mul (ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation r i)).const_mul 2),
          integral_add ((sublattice_degree_inequalities i j).const_mul 3) ((two_mul_I_ne_zero i j).const_mul 3),
          integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
        rfl
      · intro i _
        exact (hI i).sub (((modular_matrix_family i j).const_mul (ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation r i)).const_mul 2)
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_comm]
    unfold sign_order_pairing sign_order_distance sign_order_measure com_125.Cone.sum_100
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum, mul_add, Function.comp_apply]
  have hR : sign_order_distance p n K K = ∑ j ∈ Finset.range n, ∫ μ, ∑ i : Fin (r + 1),
      (com_125.mat_100 p (K i j) μ : ℝ) * (com_125.mat_100 p (K i j) μ : ℝ) ∂rea_101 p := by
    have e : ∀ j, ∫ μ, ∑ i : Fin (r + 1), (com_125.mat_100 p (K i j) μ : ℝ) * (com_125.mat_100 p (K i j) μ : ℝ) ∂rea_101 p =
        ∑ i : Fin (r + 1), pri_101 p (com_125.mat_100 p (K i j)) (com_125.mat_100 p (K i j)) := fun j => by
      rw [integral_finsetSum]
      · rfl
      · intro i _
        exact h_loc_7389 i j
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_comm]
    rfl
  rw [hL, hR]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact integral_congr_ae (Filter.Eventually.of_forall fun μ => exists_ad_nilpotent_eigenvector_of_row_pairings j μ)
private theorem zero_bounded_parameter_1 {Γ : Type} (Y : characteristic_locus → Γ) : bou_100 Y (0 : W.M.F) := by
  intro g _
  calc g • (0 : W.M.F) = g • ((0 : ℝ≥0) • (0 : W.M.F)) := by rw [MetricCone.nnreal_zero_smul]
    _ = (0 : ℝ≥0) • (g • (0 : W.M.F)) := smul_comm _ _ _
    _ = 0 := by rw [MetricCone.nnreal_zero_smul]

theorem marked_fiber_section_bound (hW : com_125.pri_102) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : Non_100 p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → marked_geometric_fiber)
    (hℓ : ∀ v, (ℓ v).exists_multiple_of_eigenvalue_mem p = v) {Δ : Type} {Z' : characteristic_locus → Δ} {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, bou_100 Z' (y v)) (int_109 : siegel_uniformization_1 Z) (h_loc_13163 : Indep Z Z') (s : marked_geometric_fiber) :
    isi_100 (optional_residue_weight S n (sign_order_data_of_two_families r L.a L.b L.c) Z s) ^ 2 ≤
      matrix_family_bilinear_form (marked_projective_value S L r N ℓ y Z s) (optional_residue_weight S n (sign_order_data_of_two_families r L.a L.b L.c) Z s) := by
  classical
  have h_loc_17860 : sign_order_condition_1 n (sign_order_data_of_scalar_and_families r L.a L.b L.c) := sign_order_condition_of_triple L
  have h_loc_4551 : sign_order_condition_1 n (weighted_sign_order r L.a L.b) := sign_order_condition_of_pair L
  have h_le_1872 : sign_order_condition_1 n (sign_order_data_of_two_families r L.a L.b L.c) := PrimeIntegrability_1.profile_sign_order L
  have h_loc_7226 : prime_sign_condition p (sign_order_data_of_two_families r L.a L.b L.c) := PrimeIntegrability_1.prime_sign_of_nonnegative_profile L
  obtain ⟨u, hud⟩ : ∃ u : OnePoint (ZMod p) → W.M.F, u = fun v => if v ∈ N then y v else 0 := ⟨_, rfl⟩
  have hu : ∀ v, admissible_parameter (u v) := by
    intro v
    rw [hud]
    dsimp only
    split_ifs with wed_100
    · exact (hy v wed_100).parameter_condition_of_local h_loc_13163.2.1
    · exact ⟨∅, zero_bounded_parameter_1 _⟩
  have key := ExtendedRiemannHypothesis_1.PrimeMeasureTheory.sign_order_family_bound_1 S hW hn int_109 h_le_1872 h_loc_7226 N (fun _ => sign_order_data_of_scalar_and_families r L.a L.b L.c)
    (fun _ => weighted_sign_order r L.a L.b) (fun _ => h_loc_17860) (fun _ => h_loc_4551) (fun _ => quadratic_profile_growth L)
    (fun _ i l μ _ _ => profile_successor_bound L i l μ) ℓ ℓ hℓ hℓ (fun _ _ => cubic_profile_growth L) u hu s
  simp only [Finset.sum_const, hN, nsmul_eq_mul, Nat.cast_ofNat] at key
  have outside_exceptional_primes : real_place_factor p N (fun v => optional_residue_weight S n (sign_order_data_of_scalar_and_families r L.a L.b L.c) Z (ℓ v) ⊞₂ optional_residue_weight S n (weighted_sign_order r L.a L.b) Z (ℓ v) ⊞₂
      u v) (s.exists_multiple_of_eigenvalue_mem p) = marked_projective_value S L r N ℓ y Z s := by
    unfold marked_projective_value
    apply ContinuousMeasureTheory_1.real_place_factor_congr_1
    intro v wed_100
    rw [combined_profile_bound, optional_residue_weight_add_1 S h_loc_17860 h_loc_4551 int_109]
    simp only [hud, if_pos wed_100]
  have hn2 : isi_100 (optional_residue_weight S n (sign_order_data_of_two_families r L.a L.b L.c) Z s) ^ 2 = sign_order_distance p n (sign_order_data_of_two_families r L.a L.b L.c) (sign_order_data_of_two_families r L.a L.b L.c) := by
    rw [← ExtendedRiemannHypothesis_1.PrimeMeasureTheory.pairing_residue_weights S h_le_1872 h_le_1872 int_109 s]
    unfold matrix_family_bilinear_form
    rw [dist_self]
    ring
  rw [hn2, ← sign_profile_distance L, ← outside_exceptional_primes]
  exact key

end ExtendedRiemannHypothesis_1.PrimePolynomialMeasure.ContinuousIntegrals_1
