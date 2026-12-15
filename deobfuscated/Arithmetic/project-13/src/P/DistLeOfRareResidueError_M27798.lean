import P.DistLeOfRareResidueError_M48730
import P.AbsEntryListProdLe_M06879
import P.LiftMonoBounds_M40786

section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w_arith.E.PrimeSums
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.number_field_zeta_condition.scale_lift_block_sum_laws MetricCone

abbrev weight_pairing_of_twisted_conjugacy (t : ℝ) : ℝ := t⁻¹ ^ 2
theorem weight_pairing_bounds {t : ℝ} (h : 3 ≤ t) : 0 < weight_pairing_of_twisted_conjugacy t ∧ weight_pairing_of_twisted_conjugacy t < 1 / 4 := by
  refine ⟨by positivity, ?_⟩
  rw [weight_pairing_of_twisted_conjugacy, inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]
  nlinarith
abbrev scale_index_1 (b : ℕ) (t : ℝ) : ℕ := ⌈t ^ b⌉₊
theorem pow_le_majorant {b : ℕ} {t : ℝ} : t ^ b ≤ scale_index_1 b t := Nat.le_ceil _
abbrev rational_place_approximation_data (A : DenseRationalPlaceSystem) (n : ℕ) (J t : ℝ) (Λ : Finset ℝ) : Type 1 :=
  ∀ p : Nat.Primes, J ^ 10 ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ 10 →
      PrimeLocalAnalysis.NormalizedMomentBounds (p := p) (A.res p) n (weight_pairing_of_twisted_conjugacy t) Λ

variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {n : ℕ} {J t : ℝ} {Λ : Finset ℝ} (𝒥 : rational_place_approximation_data A n J t Λ)

open Classical in
def CompatibleReductionLift (C : ℕ) (l : Λ) (j : Fin n) (z : ℝ) (L : characteristic_locus → ℤ) (y : A.M.F) (reduction_of_canonical_height_hypotheses : Finset ℕ) : Prop :=
  A.type_a_weight_parity_condition y ∧ y.mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ y.step (t + 2) = ⊥ ∧ y.step (-(t + 2)) = ⊤ ∧
    d.D y ≤ (1 + 3 / √t) * (j + 1) * PrimeLocalAnalysis.lo (weight_pairing_of_twisted_conjugacy t) l * PrimeLocalAnalysis.det_scaled_evaluations_eq_smul (weight_pairing_of_twisted_conjugacy t) * z + t ^ C ∧
    (reduction_of_canonical_height_hypotheses.card : ℝ) ≤ t⁻¹ ^ 5 * finite_place_sum_bound J ∧
    ∀ (p : Nat.Primes) h h', p.1 ∉ reduction_of_canonical_height_hypotheses → ∀ (E : characteristic_locus → ZMod ((p : ℕ) ^ n)) (I : Finset prime_measure_index), siegel_uniformization_1 E →
      RelationTerm.power_series_evaluation_condition (Setoid.ker E) I → RelationTerm.power_series_evaluation_condition (Setoid.ker L) I → PrimeLocalAnalysis.finite_event_weight I (fun ω => E ω ≠ L ω) ≤
          J⁻¹ ^ 4 →
      dist (A.map_105 p y) ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 =
          (l, j) then 1 else 0) ≤
        2 * t⁻¹ ^ 5

abbrev exists_integral_lift_of_integer (t : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, PrimeLocalAnalysis.lo (weight_pairing_of_twisted_conjugacy t) l ^ 2 * PrimeLocalAnalysis.det_scaled_evaluations_eq_smul (weight_pairing_of_twisted_conjugacy t)
abbrev frequency_weight_1 (t : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, PrimeLocalAnalysis.lo (weight_pairing_of_twisted_conjugacy t) l * PrimeLocalAnalysis.det_scaled_evaluations_eq_smul (weight_pairing_of_twisted_conjugacy t)

structure PrimeSumParameters_1 (b C : ℕ) (J t : ℝ) (Λ : Finset ℝ)
    (ζ : ∀ P : Nat.Primes, IndependentSum (p := P) (A.res P) n) : Prop where
  fil_101 : 3 ≤ t
  mem : ∀ l ∈ Λ, 0 < l ∧ PrimeLocalAnalysis.specialize_at_vanishing_parameter (weight_pairing_of_twisted_conjugacy t) l ≤ t ^ b
  card : (Λ.card : ℝ) ≤ 2 * t ^ 2
  exists_nonsingular_derivative_matrix : ∃ 𝒥 : rational_place_approximation_data A n J t Λ, (∀ P h h', (𝒥 P h h').normalized_moment_condition_1 ∧ @ζ P =
      @tendsto_centered_value_log _ _ _ _ _ _ _ (𝒥 P h h')) ∧
    ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : characteristic_locus → ℤ), C * t ≤ z → z ≤ 2 * J → PrimeLocalAnalysis.locus_weight_bound J z L →
      ∃ y reduction_of_canonical_height_hypotheses, CompatibleReductionLift d 𝒥 C l j z L y reduction_of_canonical_height_hypotheses

structure PrimeSumParameters (c : ℝ) (b C : ℕ) (J t κ : ℝ) (ζ : ∀ P : Nat.Primes, IndependentSum (p := P) (A.res P) n)
    (j : Fin n) (z : ℝ)
    (L : characteristic_locus → ℤ) (y : A.M.F) (reduction_of_canonical_height_hypotheses : Finset ℕ) (err : Nat.Primes → ℝ) : Prop where
  mean : |y.mul_volume_ball_le_lintegral_of_circle_average| ≤ 4 * t ^ 2
  error_bound_nonneg : ∀ P, 0 ≤ err P
  height : ∀ T : Finset Nat.Primes, d.D y + ∑ P ∈ T, err P * Real.log P ≤
    (1 + 3 / √t) * (j + 1) * κ * z +
      2 * t ^ 2 * (t ^ b * t ^ C + 2 * c * (t ^ (b + 5)) ^ 2)
  card_le_inverse_cube : (reduction_of_canonical_height_hypotheses.card : ℝ) ≤ 2 * t⁻¹ ^ 3 * finite_place_sum_bound J
  red : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 → P.1 ∉ reduction_of_canonical_height_hypotheses →
    ∀ E : Unit → characteristic_locus → ZMod ((P : ℕ) ^ n), (siegel_uniformization_1 fun ω α => E α ω) →
    (thi_100 fun ω => ∃ α, E α ω ≠ (L ω : ZMod _)) ≤ J⁻¹ ^ 4 →
             dist (A.map_105 P y) (ζ P E (Pi.single ((), j) 1)) ≤
      2 * t ^ 2 * (2 + t ^ b * (2 * t⁻¹ ^ 5) + √(8 * t ^ (b + 5) * err P))

variable {d 𝒥} {C : ℕ} {l : Λ} {j : Fin n} {z : ℝ} {L : characteristic_locus → ℤ} {y : A.M.F} {reduction_of_canonical_height_hypotheses : Finset ℕ}

theorem CompatibleReductionLift.exists_computable_growth_exponent (h : CompatibleReductionLift d 𝒥 C l j z L y reduction_of_canonical_height_hypotheses) : y.BoundedFiltration (t + 2) :=
  ⟨fun _ ha => top_le_iff.1 (h.2.2.2.1.ge.trans (y.anti ha)),
    fun _ ha => le_bot_iff.1 ((y.anti ha.le).trans h.2.2.1.le)⟩

open Classical in
theorem CompatibleReductionLift.dist_le_of_rare_residue_error (h : CompatibleReductionLift d 𝒥 C l j z L y reduction_of_canonical_height_hypotheses) (hL : Loc L) {P : Nat.Primes} (h₁ h₂)
    (hP : P.1 ∉ reduction_of_canonical_height_hypotheses)
    {E : Unit → characteristic_locus → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 fun ω α => E α ω)
    (hat : (thi_100 fun ω => ∃ α, E α ω ≠ (L ω : ZMod _)) ≤ J⁻¹ ^ 4) :
    dist (A.map_105 P y) ((𝒥 P h₁ h₂).comb E fun q => if q.2 = (l, j) then 1 else 0) ≤
        2 * t⁻¹ ^ 5 := by
  have hle_121 : siegel_uniformization_1 (E ()) := (PrimeLocalAnalysis.joint_iff_marginals_and_independence.1 hE).1 ()
  obtain ⟨I, hI⟩ := hle_121.1.exi_114 hL
  have deriv_adjoint_exponential : DependsOn (E ()) (I : Set prime_measure_index) := fun _ _ e => congrArg Prod.fst (hI e)
  have inst_normalized_inverse_data_linear : DependsOn L (I : Set prime_measure_index) := fun _ _ e => congrArg Prod.snd (hI e)
  have dep : DependsOn (fun ω => E () ω ≠ L ω) (I : Set prime_measure_index) := fun _ _ e => by
    simp only [deriv_adjoint_exponential e, inst_normalized_inverse_data_linear e]
  refine h.2.2.2.2.2.2 P h₁ h₂ hP (E ()) I hle_121 (PrimeLocalAnalysis.depends_on_iff_kernel_condition.1 deriv_adjoint_exponential)
      (PrimeLocalAnalysis.depends_on_iff_kernel_condition.1 inst_normalized_inverse_data_linear) ?_
  rw [← PrimeLocalAnalysis.event_weight_eq_finite_weight dep]
  exact (FinitePrimeMeasures.event_functional_mono fun ω hω => ⟨(), hω⟩).trans hat

theorem PrimeSumParameters_1.exists_bounded_filtration_of_box_bounds {c : ℝ} (hA : d.UniformBoxBounds c) {b : ℕ} {ζ} (h : PrimeSumParameters_1 d b C J t Λ ζ)
    (j : Fin n)
    (hz : C * t ≤ z) (hz' : z ≤ 2 * J) (size : PrimeLocalAnalysis.locus_weight_bound J z L) : ∃ y reduction_of_canonical_height_hypotheses err,
      (A.type_a_weight_parity_condition y ∧ weighted_atlas_transform.is_bounded_integral_filtration y ⌊t ^ (b + 5)⌋₊) ∧
          PrimeSumParameters d c b C J t (exists_integral_lift_of_integer t Λ) ζ j z L y reduction_of_canonical_height_hypotheses err := by
  classical
  obtain ⟨ht, mem, card, 𝒥, hζ, h⟩ := h
  obtain ⟨hη, complex_coordinates⟩ := weight_pairing_bounds ht
  have hΛ : ∀ l ∈ Λ, 0 ≤ PrimeLocalAnalysis.lo (weight_pairing_of_twisted_conjugacy t) l ∧ PrimeLocalAnalysis.lo (weight_pairing_of_twisted_conjugacy t) l ≤ t ^ b := fun l hl =>
    ⟨mul_nonneg (mem l hl).1.le (by linarith),
      le_trans (mul_le_mul_of_nonneg_left (by linarith) (mem l hl).1.le) (mem l hl).2⟩
  have hL := size.exists_column_choice_for_det_product
  choose y₀ h_loc_21291 lift using fun l => h l j z L hz hz' size
  choose y₁ fin scaled_pair_sum ht₁ mab_100 using fun l : Λ =>
    exists_scaled_filtration_approximation_1 d (lift l).1 (lift l).exists_computable_growth_exponent (PrimeLocalAnalysis.lo (weight_pairing_of_twisted_conjugacy t) l).toNNReal
  have coe : ∀ l : Λ, ((PrimeLocalAnalysis.lo (weight_pairing_of_twisted_conjugacy t) l).toNNReal : ℝ) = PrimeLocalAnalysis.lo (weight_pairing_of_twisted_conjugacy t) l :=
      fun l => Real.coe_toNNReal _ (hΛ l l.2).1
  simp only [coe] at scaled_pair_sum ht₁
  have t₀ : 0 < t := by linarith
  have h_loc_22378 : ((Finset.univ : Finset Λ).card : ℝ) ≤ 2 * t ^ 2 := by simpa using card
  have valuation_monomial_lt_comparison : ∀ {f : Λ → ℝ} {m : ℝ}, 0 ≤ m → (∀ l, f l ≤ m) → ∑ l, f l ≤ 2 * t ^ 2 * m :=
      fun hm hf =>
    (Finset.sum_le_card_nsmul _ _ _ fun l _ => hf l).trans
      ((nsmul_eq_mul _ _).trans_le (mul_le_mul_of_nonneg_right h_loc_22378 hm))
  have range := weighted_sum_le_of_margin ht b h_loc_22378
  have floor : (⌊t ^ (b + 5)⌋₊ : ℝ) ≤ t ^ (b + 5) := Nat.floor_le (by positivity)
  obtain ⟨y, err, prime_power_place_element, sum⟩ := exists_bounded_scalar_retraction d y₁ hA (r := ⌈t ^ b * (t + 2)⌉₊ + 1)
    (Nat.le_floor (by exact_mod_cast one_le_pow₀ (by linarith : 1 ≤ t))) fin
    (fun l => (scaled_pair_sum l).hei_100 (by gcongr; exact (hΛ l l.2).2)) Finset.univ range
  refine ⟨y, Finset.univ.biUnion h_loc_21291, err, ⟨sum.fin, prime_power_place_element.hei_100 range⟩, ?_, sum.error_bound_nonneg,
      fun T => ?_, ?_,
    fun P h₁ h₂ hP E hE hat => ?_⟩
  ·
    have one : ∀ l, |(y₁ l).mul_volume_ball_le_lintegral_of_circle_average| ≤ 2 := fun l => by
      have := (Mri_100.abs_sub_le_dist_of_normalized (RealScaleEstimates.pairing_singleton_eq_integral A) _ _).trans (mab_100 l)
      rwa [Mri_100.residue_weight_eq_succ, (lift l).2.1, mul_zero, sub_zero] at this
    rw [sum.mean]
    linarith [Finset.abs_sum_le_sum_abs (fun l => (y₁ l).mul_volume_ball_le_lintegral_of_circle_average) Finset.univ, valuation_monomial_lt_comparison zero_le_two one]
  ·
    have one : ∀ l : Λ, d.D (y₁ l) - (1 + 3 / √t) * (j + 1) *
        (PrimeLocalAnalysis.lo (weight_pairing_of_twisted_conjugacy t) l ^ 2 * PrimeLocalAnalysis.det_scaled_evaluations_eq_smul (weight_pairing_of_twisted_conjugacy t)) * z ≤
        t ^ b * t ^ C := fun l => by
      linarith [ht₁ l, mul_le_mul_of_nonneg_left (lift l).2.2.2.2.1 (hΛ l l.2).1,
        mul_le_mul_of_nonneg_right (hΛ l l.2).2 (pow_pos t₀ C).le]
    have all := valuation_monomial_lt_comparison (by positivity) one
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_coe_sort Λ fun l => PrimeLocalAnalysis.lo (weight_pairing_of_twisted_conjugacy t) l ^ 2 * PrimeLocalAnalysis.det_scaled_evaluations_eq_smul (weight_pairing_of_twisted_conjugacy t)] at all
    have height_margin_inequality : (Finset.univ : Finset Λ).card * (2 * c * (⌊t ^ (b + 5)⌋₊ : ℝ) ^ 2) ≤
        2 * t ^ 2 * (2 * c * (t ^ (b + 5)) ^ 2) := by
      have := hA.nonneg
      gcongr
    linarith [sum.height T]
  ·
    have union : ((Finset.univ.biUnion h_loc_21291).card : ℝ) ≤ ∑ l, ((h_loc_21291 l).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    refine union.trans ((valuation_monomial_lt_comparison (by positivity) fun l => (lift l).2.2.2.2.2.1).trans_eq ?_)
    change 2 * t ^ 2 * (t⁻¹ ^ 5 * _) = 2 * t⁻¹ ^ 3 * _
    field_simp
  ·
    have zero : (𝒥 P h₁ h₂).comb E 0 = 0 := by simpa using (𝒥 P h₁ h₂).valuation_witness_smul E 0 0 hE
    have main := sum.red P ((𝒥 P h₁ h₂).comb E)
      (fun l => (PrimeLocalAnalysis.lo (weight_pairing_of_twisted_conjugacy t) l).toNNReal • fun q => if q.2 =
          (l, j) then (1 : ℝ≥0) else 0) zero
      fun u v => (𝒥 P h₁ h₂).weierstrass_operator_add E u v hE
    have one : ∀ l : Λ, dist (A.map_105 P (y₁ l)) ((𝒥 P h₁ h₂).comb E
        ((PrimeLocalAnalysis.lo (weight_pairing_of_twisted_conjugacy t) l).toNNReal • fun q => if q.2 = (l, j) then (1 : ℝ≥0) else 0)) ≤
        2 + t ^ b * (2 * t⁻¹ ^ 5) := fun l => by
      have round := ((DenseRationalPlaceSystem.dist_map_to_residue_field_le P).dist_le_mul _ _).trans ((one_mul _).trans_le (mab_100 l))
      have red := (lift l).dist_le_of_rare_residue_error hL h₁ h₂ (fun hb =>
          hP (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ l, hb⟩)) hE hat
      rw [(𝒥 P h₁ h₂).valuation_witness_smul E _ _ hE]
      rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2] at round
      refine (dist_triangle _ _ _).trans (add_le_add round ?_)
      rw [MetricCone.dist_smul_smul, coe]
      exact mul_le_mul (hΛ l l.2).2 red dist_nonneg (by positivity)
    have local_derivation_defect : (Finset.univ : Finset Λ).card * √(8 * (⌊t ^ (b + 5)⌋₊ : ℝ) * err P) ≤
        2 * t ^ 2 * √(8 * t ^ (b + 5) * err P) := by
      have := sum.error_bound_nonneg P
      gcongr
    rw [(hζ P h₁ h₂).2, tendsto_centered_value_log, local_weight_eq_sum_indicators]
    linarith [valuation_monomial_lt_comparison (by positivity) one]

open Ari_102.Pri_101 Ari_102.Pri_101.PrimeResidues_6 in
theorem moment_bound_of_admissibility {b : ℕ} {θ : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hb : 3 ≤ b) (ht : 3 ≤ t)
    (small : 3 * weight_pairing_of_twisted_conjugacy t < 1 - θ) (range : t ^ b ≤ J) (blo_104 : 2 ≤ J)
    (exists_nonsingular_derivative_matrix : w_arith.Pri_100.moment_bound_condition d (fun p _ _ _ 𝒥 => moment_admissibility (p := p) 𝒥) n 10 2 b C J t) :
    ∃ ζ ζ' : ∀ P : Nat.Primes, IndependentSum (p := P) (A.res P) n,
        PrimeSumParameters_1 d b C J t (finite_evaluation_bound θ (weight_pairing_of_twisted_conjugacy t) (t ^ b)) ζ ∧
      ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
        IndependentSumNormalForm (weight_pairing_of_twisted_conjugacy t) (finite_evaluation_bound θ (weight_pairing_of_twisted_conjugacy t) (t ^ b)) (scale_index_1 b t) (ζ' P) (ζ P) := by
  classical
  obtain ⟨hη, complex_coordinates⟩ := weight_pairing_bounds ht
  have hL : 0 < t ^ b := by positivity
  have mem := evaluation_index_bounds h0 h1 hη complex_coordinates hL
  have pos : ∀ l ∈ finite_evaluation_bound θ (weight_pairing_of_twisted_conjugacy t) (t ^ b), 0 < l :=
      fun l hl => (half_pos hL).trans_le (mem l hl).1
  obtain ⟨𝒥, hKN, lifts⟩ := exists_nonsingular_derivative_matrix (finite_evaluation_bound θ (weight_pairing_of_twisted_conjugacy t) (t ^ b)) (fun l hl => ⟨(mem l hl).1,
    le_trans (le_mul_of_one_le_right (pos l hl).le (by linarith)) (mem l hl).2⟩)
        (specialization_le_lower_endpoint h0 hη complex_coordinates hL)
  have low : 27 ≤ t ^ b :=
    le_trans (by norm_num) ((pow_le_pow_left₀ (by norm_num) ht 3).trans
        (pow_le_pow_right₀ (by linarith) hb))
  have high : 2 * t ^ b ≤ J ^ 10 := by
    nlinarith [pow_le_pow_right₀ (by linarith : 1 ≤ J) (by norm_num : 2 ≤ 10)]
  choose ζ' extend_valuation_transfer using fun (P : Nat.Primes) (h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10) =>
    spectrum_bound_of_card_le (hKN P h.1 h.2).2 hη.le (finite_evaluation_bound_nonempty h0 h1 hη complex_coordinates hL small)
      (evaluation_sets_subset h0 h1 hη complex_coordinates low (high.trans h.1)) (card_mul_weight_le_two h0 h1 hη complex_coordinates)
          (lam := (scale_index_1 b t))
      fun l hl => (mem l hl).2.trans pow_le_majorant
  refine ⟨fun P => if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤
      2 * J ^ 10 then tendsto_centered_value_log (𝒥 P h.1 h.2) else fun _ _ => 0,
    fun P => if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then ζ' P h else fun _ _ => 0,
    ⟨ht, fun l hl => ⟨pos l hl, (mem l hl).2⟩, (evaluation_card_le h0 h1 hη complex_coordinates).trans_eq ?_, 𝒥,
      fun P h h' => ⟨(hKN P h h').1, ?_⟩, lifts⟩, fun P h h' => ?_⟩
  · rw [weight_pairing_of_twisted_conjugacy, inv_pow, div_inv_eq_mul]
  · funext σ _
    exact dite_eq_left ⟨h, h'⟩
  · refine (extend_valuation_transfer P ⟨h, h'⟩).congr ?_ ?_ <;> funext σ _ <;> exact dite_eq_left ⟨h, h'⟩

end w_arith.E.PrimeSums
