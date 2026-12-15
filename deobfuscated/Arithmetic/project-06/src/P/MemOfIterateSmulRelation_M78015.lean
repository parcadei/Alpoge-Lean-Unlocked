module
public import P.ModularActionEquivariance_M51616
public import P.ExistsFiniteFiberOffExceptionalSet_M57728
import all P.PairedResidueIndexCases_M20311
import all P.WittFiltrationFinsetProd_M22490
import all P.EventuallyDiscriminantNeAtInfty_M97143
import all P.LocalFactorCongruence_M58271

@[expose] public section

namespace PrimeValuations.E
open Corollaries_1 hiding prime_residue_space_2 modular_expansion_condition_1 residue_character_sum residue_kernel_1 modular_pair_value residue_theta_value residue_component_value residue_kernel modular_kernel
  residue_integer_value two_variable_modular_kernel paired_residue_value residue_pair_coefficient local_bivariate_series transform_residue_function polynomial_coefficient_product matrix_residue_weight_1 PrimeKernelExpansionData
open UpperHalfPlane Matrix Real Function.Periodic Filter Topology Asymptotics
open scoped MatrixGroups Manifold ModularForm

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : prime_residue_space_2 p} {F : PairedCoordinateIndices p → residue_ring_mod_nat p → ℍ → ℂ} {ψ : PairedCoordinateIndices p}
  {A r n : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → prime_complex_subring p}
  {m : PairedCoordinateIndices p → Fin r → Fin r → prime_complex_subring p} {R : PairedCoordinateIndices p → ℍ → ℍ → ℂ}

variable {ι : Type} [Fintype ι] {V : ι → PairedCoordinateIndices p}

def WeightReflectionOrbit (V : ι → PairedCoordinateIndices p) (t : ℕ × ℕ) : Prop :=
  (∀ z, (V z).GeneratedFunctionAlgebra t) ∧ ∀ g h : SL(2, ZMod p), ∃ e : ι ≃ ι, ∀ z, V (e z) = g.1 * V z * h.1
def paired_residue_index (V : ι → PairedCoordinateIndices p) (c : prime_residue_space_2 p) (a : ℕ) (b : ZMod p) (d : ℕ) : ℕ := ∑ ψ, 24 * (residue_character_sum c (V ψ) a b d).toNat
noncomputable def paired_coordinate_degree (c : prime_residue_space_2 p) (V : ι → PairedCoordinateIndices p) (Y : matrix_degree_condition_1) : ℤ := ∑ ψ, polynomial_coefficient_product c (V ψ) Y.adjugate
noncomputable def paired_residue_function (c : prime_residue_space_2 p) (N₀ : ℕ) (ψ : PairedCoordinateIndices p) (τ : ℍ) : ℂ := (p : ℂ) ^ (12 * algebraic_relation_of_cofinite_specializations 0 c ψ none) * paired_modular_sum 1 c ψ N₀ τ
def indexed_prime_residue_condition (t : ℕ × ℕ) (c : prime_residue_space_2 p) (N₀ : ℕ) : Prop := ∀ ψ : PairedCoordinateIndices p, ψ.GeneratedFunctionAlgebra t → ∀ (g : SL(2, ℤ)) τ,
  paired_residue_function c N₀ (g.1.map ((↑) : ℤ → ZMod p) * ψ) (g • τ) = paired_residue_function c N₀ ψ τ

theorem product_eq_product_local_factors (O : WeightReflectionOrbit V t) {L₁ : ι → ℂ} (hu₁ : ∀ ψ, IsMeromorphicUnitAtCusp p (paired_residue_function c N₀ (V ψ)) (L₁ ψ)) (hU : indexed_prime_residue_condition t c N₀) {σ : ℍ}
    (hσ : 1 / 3 < σ.im) : ∏ ψ, paired_residue_function c N₀ (V ψ) σ = ∏ ψ, L₁ ψ := by
  refine (IsMeromorphicUnitAtCusp.witt_filtration_finset_prod fun ψ _ => hu₁ ψ).modular_identity_extension (M := 1) (fun g τ => ?_) (fun _ _ => rfl) mdifferentiable_const
    one_ne_zero (fun τ _ => (mul_one _).symm) hσ
  obtain ⟨e, he⟩ := O.2 (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g) 1
  refine (Fintype.prod_equiv e _ _ fun ψ => ?_).symm
  rw [he, Matrix.SpecialLinearGroup.coe_one, PairedCoordinateIndices.paired_mul_one]
  exact (hU _ (O.1 ψ) g τ).symm

theorem coefficient_product_le_weight (H : modular_expansion_condition_1 t N₀ m₀ c F) (hψ : ψ.GeneratedFunctionAlgebra t) {X : matrix_degree_condition_1} (hX : 0 < X.det) :
    0 ≤ polynomial_coefficient_product c ψ X ∧ polynomial_coefficient_product c ψ X ≤ 2 * N₀ * wt t.1 t.2 ψ (dist_le_of_rare_residue_error p X) X.det := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hX.le
  have := H.negative_coefficient_bounds hψ (k := k) (by omega) (dist_le_of_rare_residue_error p X)
  rw [polynomial_coefficient_product, hk]
  split_ifs
  exacts [⟨le_rfl, (Int.cast_le.2 this.1).trans this.2⟩, this]

private theorem residue_character_sum_by_det (H : modular_expansion_condition_1 t N₀ m₀ c F) (O : WeightReflectionOrbit V t) {a d : ℕ} (ha : 0 < a) (hd : 0 < d)
    (b : ZMod p) : (paired_residue_index V c a b d : ℤ) = 24 *
      ∑ ψ, residue_character_sum c (V ψ) a b d := by
  rw [paired_residue_index, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ψ hψ => ?_
  rw [Nat.cast_mul, Int.toNat_of_nonneg (residue_character_sum_bounds H (O.1 ψ) ha hd b).1,
    Nat.cast_ofNat]

private theorem paired_residue_index_cases (H : modular_expansion_condition_1 t N₀ m₀ c F) (O : WeightReflectionOrbit V t) {a d : ℕ} (ha : 0 < a) (hd : 0 < d)
    (b : ZMod p) : 2 * p ∣ paired_residue_index V c a b d ∧ (m₀ < a * d → paired_residue_index V c a b d = 0) ∧
      (¬ p ∣ a → paired_residue_index V c a b d = paired_residue_index V c a 0 d) := by
  refine ⟨Int.natCast_dvd_natCast.1 ?_, fun h => Finset.sum_eq_zero fun ψ hψ => ?_, fun h => ?_⟩
  · rw [residue_character_sum_by_det H O ha hd]
    exact (Finset.dvd_sum fun ψ hψ =>
      (H.2.2 _ (O.1 ψ)).2.2.1 _ _).mul_left _
  · rw [residue_character_sum, (H.2.2 _ (O.1 ψ)).2.2.2.1 _ _
      (neg_lt_neg (by exact_mod_cast h))]
    rfl
  · have ha' : (a : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
    let u : SL(2, ZMod p) := ⟨!![1, (a : ZMod p)⁻¹ * b; 0, 1], by simp⟩
    obtain ⟨e, he⟩ := O.2 1 u
    have hu : prime_residue_element (p := p) a 0 d * u.1 = prime_residue_element a b d := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [u, prime_residue_element, Matrix.mul_apply, Fin.sum_univ_two, ha']
    refine (Fintype.sum_equiv e _ _ fun ψ => ?_).symm
    rw [residue_character_sum, residue_character_sum, he,
      ← (H.2.2 _ (O.1 ψ)).2.2.2.2.2.2.2.1 1 u _ (prime_residue_element a 0 d), ← hu]
    simp

private theorem triangular_matrix_index_eq (H : modular_expansion_condition_1 t N₀ m₀ c F) (O : WeightReflectionOrbit V t) {a b d : ℕ} (ha : 0 < a)
    (hb : b < d) : (24 * paired_coordinate_degree c V !![(a : ℤ), b; 0, d]).toNat =
      if b = 0 ∧ a = d ∧ p ∣ d then 0 else paired_residue_index V c d (-(b : ZMod p)) a := by
  have hd : 0 < d := Nat.zero_lt_of_lt hb
  have hiff : (∃ (k : ℤ) (g : SL(2, ℤ)), (!![(a : ℤ), b; 0, d]).adjugate = (p * k) • g.1) ↔
      b = 0 ∧ a = d ∧ p ∣ d := by
    constructor
    · rintro ⟨k, g, hg⟩
      have e := fun i j => congrFun (congrFun hg i) j
      have h_loc_19828 : (d : ℤ) = p * k * g 0 0 := by simpa using e 0 0
      have hei_103 : -(b : ℤ) = p * k * g 0 1 := by simpa using e 0 1
      have h_loc_5274 : (a : ℤ) = p * k * g 1 1 := by simpa using e 1 1
      have hk : (p : ℤ) * k ≠ 0 := fun h => by rw [h] at h_loc_19828; omega
      have hlo_156 : g 1 0 = 0 := (mul_eq_zero.1 (show (p * k : ℤ) * g 1 0 = 0 by
        simpa only [Matrix.smul_apply, smul_eq_mul] using
          (e 1 0).symm.trans (by simp))).resolve_left hk
      have dif_105 : g 0 0 * g 1 1 = 1 := by
        have := g.det_coe
        rwa [Matrix.det_fin_two, hlo_156, mul_zero, sub_zero] at this
      have hdb : (d : ℤ) ∣ b := ⟨-(g 1 1 * g 0 1), by
        rw [h_loc_19828]; linear_combination -hei_103 + (p * k * g 0 1) * dif_105⟩
      refine ⟨Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 hdb) hb, ?_,
        Int.natCast_dvd_natCast.1 ⟨k * g 0 0, by rw [h_loc_19828]; ring⟩⟩
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' dif_105 with h | h <;> simp only [h] at h_loc_19828 h_loc_5274 <;>
        omega
    · rintro ⟨rfl, rfl, k, rfl⟩
      refine ⟨k, 1, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp
  simp only [paired_coordinate_degree, polynomial_coefficient_product, hiff]
  split_ifs
  · simp
  · rw [← Int.toNat_natCast (paired_residue_index _ _ _ _ _), residue_character_sum_by_det H O hd ha]
    congr 4
    funext ψ
    rw [residue_character_sum]
    congr 1
    · simp [Matrix.det_fin_two]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [prime_residue_element]

theorem residue_integer_value_eq_divisor_sum (H : modular_expansion_condition_1 t N₀ m₀ c F) (O : WeightReflectionOrbit V t) :
    ∑ ψ, residue_integer_value c (V ψ) m₀ =
      (∑ a ∈ Finset.Icc 1 m₀, if p ∣ a then paired_residue_index V c a 0 a else 0 : ℕ) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have h1 : ∑ k ∈ Finset.Icc 1 m₀, paired_residue_index V c (p * k) 0 (p * k) =
      ∑ a ∈ Finset.Icc 1 m₀, if p ∣ a then paired_residue_index V c a 0 a else 0 := by
    refine Finset.sum_bij_ne_zero (fun k _ _ => p * k) (fun k hk h => ?_)
      (fun _ _ _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp0 h) (fun a ha h => ?_) fun _ _ _ => by simp
    · have hk' : 0 < p * k := Nat.mul_pos hp0 (Finset.mem_Icc.1 hk).1
      exact Finset.mem_Icc.2 ⟨hk', (Nat.le_mul_self _).trans
        (not_lt.1 fun h' => h ((paired_residue_index_cases H O hk' hk' 0).2.1 h'))⟩
    · obtain ⟨⟨k, rfl⟩, h⟩ := ite_ne_right_iff.1 h
      rw [Finset.mem_Icc] at ha
      exact ⟨k, Finset.mem_Icc.2 ⟨Nat.pos_of_mul_pos_left ha.1,
        (Nat.le_mul_of_pos_left k hp0).trans ha.2⟩, h, rfl⟩
  rw [← h1, Nat.cast_sum]
  simp only [residue_integer_value, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : 0 < p * k := Nat.mul_pos hp0 (Finset.mem_Icc.1 hk).1
  have h0 : prime_residue_element (p := p) (p * k : ℕ) 0 (p * k : ℕ) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [prime_residue_element]
  simp only [residue_character_sum_by_det H O hk' hk', Finset.mul_sum, residue_character_sum, h0, sq]

theorem residue_character_product_formula (H : modular_expansion_condition_1 t N₀ m₀ c F) (O : WeightReflectionOrbit V t) (T σ : ℂ) :
    ∏ ψ,
      (∏ a ∈ Finset.Icc 1 m₀, ∏ d ∈ Finset.Icc 1 m₀, ∏ b : ZMod p,
        (qParam p σ ^ d - ZMod.stdAddChar b * T ^ a) ^ residue_character_sum c (V ψ) a b d) ^ 24 =
      (∏ k ∈ Finset.Icc 1 m₀, ∏ x ∈ triple_indices k,
        (T ^ p - qParam 1 ((x.1 * σ + x.2.1) / x.2.2)) ^
          (24 * paired_coordinate_degree c V !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat) *
        (T ^ p - qParam 1 σ) ^
          ∑ a ∈ Finset.Icc 1 m₀, if p ∣ a then paired_residue_index V c a 0 a else 0 := by
  rw [prod_triple_indices_eq_nested_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  · simp only [← Finset.prod_pow]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun a ha => ?_
    have ha0 : 0 < a := (Finset.mem_Icc.1 ha).1
    have h1 : (T ^ p - qParam 1 σ) ^ (if p ∣ a then paired_residue_index V c a 0 a else 0) =
        ∏ d ∈ Finset.Icc 1 m₀, ∏ b ∈ Finset.range a, if b = 0 ∧ d = a ∧ p ∣ a then
          (T ^ p - qParam 1 σ) ^ paired_residue_index V c a 0 a else 1 := by
      simp [ite_and, ha0, ha]
    rw [h1, ← Finset.prod_mul_distrib, Finset.prod_comm]
    refine Finset.prod_congr rfl fun d hd => ?_
    have has_matrix_derivative_at_ratio : 0 < d := (Finset.mem_Icc.1 hd).1
    rw [← Finset.prod_mul_distrib, Finset.prod_comm]
    refine (Finset.prod_congr rfl fun b _ => ?_).trans ((prod_weighted_character_factors ha0 d (paired_residue_index V c a · d)
      (fun b => (paired_residue_index_cases H O ha0 has_matrix_derivative_at_ratio b).1)
      (fun h b => (paired_residue_index_cases H O ha0 has_matrix_derivative_at_ratio b).2.2 h) T σ).trans
      (Finset.prod_congr rfl fun b hb => ?_))
    · rw [paired_residue_index, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun ψ hψ => ?_
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le
        (residue_character_sum_bounds H (O.1 ψ) ha0 has_matrix_derivative_at_ratio b).1
      rw [hn, zpow_natCast, Int.toNat_natCast, ← pow_mul, mul_comm n]
    · rw [triangular_matrix_index_eq H O has_matrix_derivative_at_ratio (Finset.mem_range.1 hb)]
      split_ifs with h
      · obtain ⟨rfl, rfl, -⟩ := h
        simp [ha0.ne']
      · rw [mul_one]
  · intro a b d ha hb h
    rw [triangular_matrix_index_eq H O ha hb, (paired_residue_index_cases H O (Nat.zero_lt_of_lt hb) ha _).2.1
      (by rwa [mul_comm]), ite_self, pow_zero]

private theorem exists_fourier_coeff_growth_bound (H : modular_expansion_condition_1 t N₀ m₀ c F) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ ψ : PairedCoordinateIndices p, ψ.GeneratedFunctionAlgebra t → ∀ (m : ℤ) (X : residue_ring_mod_nat p),
      |(c ψ m X : ℝ)| ≤ C * exp (K * √(m : ℝ)) := by
  obtain ⟨C, K, h⟩ := H.coefficient_exponential_bound
  refine ⟨max C 0, max K 0, le_max_right _ _, le_max_right _ _, fun ψ hψ m X =>
    (h ψ hψ m X).trans ?_⟩
  have hK : K * √(m : ℝ) ≤ max K 0 * √(m : ℝ) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  exact mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr hK) (exp_pos _).le (le_max_right _ _)

theorem meromorphic_unit_at_cusp_exp_modular_pair (H : modular_expansion_condition_1 t N₀ m₀ c F) :
    ∃ Y : ℝ, ∀ σ : ℍ, Y < σ.im → ∀ ψ : PairedCoordinateIndices p, ψ.GeneratedFunctionAlgebra t →
      IsMeromorphicUnitAtCusp p (fun τ => Complex.exp (modular_pair_value c ψ τ σ)) 1 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨C, K, hC, hK, hc⟩ := exists_fourier_coeff_growth_bound H
  have hw : ((1 / 3 : ℝ) * Complex.I : ℂ).im = 1 / 3 := by simp
  obtain ⟨r, hr, hr1⟩ := exists_pos_radius_exp_mul_q_lt_one (p := p) hK (w := (1 / 3 : ℝ) * Complex.I)
    (by rw [hw]; norm_num)
  obtain ⟨Y, h_mem_1528, hY⟩ := exists_im_threshold_q_param (p := p) (K * (1 / (4 * r)))
  refine ⟨Y, fun σ hσ ψ hψ => ?_⟩
  set ρ := exp (K * r) * ‖qParam p ((1 / 3 : ℝ) * Complex.I)‖ with hρ
  have hU : IsOpen {z : ℂ | 1 / 3 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hb : ∀ x, ∀ z ∈ {z : ℂ | 1 / 3 < z.im}, ‖complex_series_term x z σ‖ ≤ 1 / 2 ∧ ‖residue_series_term_1 (fun _ => c ψ) 0 x z σ‖ ≤
      3 / 2 * C * (ρ ^ (x.1 + 1) * (1 * (1 / 2) ^ (x.2.2 + 1))) := fun x z hz => by
    refine double_q_series_estimate hC hK (hc ψ hψ) hr.le (by positivity) (by field_simp; rfl) ?_
      (hY σ hσ) hr1.le (by norm_num) (mul_le_of_le_one_left (by norm_num) hr1.le) x
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    rw [norm_qParam, norm_qParam, hw, Real.exp_le_exp, div_le_div_iff_of_pos_right hp]
    nlinarith [Real.pi_pos, show 1 / 3 < z.im from hz]
  have hs := summable_geometric_majorant (p := p) (by positivity) hr1 (by norm_num)
    (by norm_num : (1 / 2 : ℝ) < 1) C
  have hei_109 : DifferentiableOn ℂ (fun z => ∑' x, residue_series_term_1 (fun _ => c ψ) 0 x z σ) {z | 1 / 3 < z.im} :=
    Complex.differentiableOn_tsum_of_summable_norm hs (fun x z hz =>
      (differentiable_at_residue_series_term x (((hb x z hz).1).trans_lt
        (by norm_num))).differentiableWithinAt) hU fun x z hz => (hb x z hz).2
  have hlim : Tendsto (fun τ : ℍ => ∑' x, residue_series_term_1 (fun _ => c ψ) 0 x τ σ) atImInfty
      (𝓝 (∑' _ : ℕ × ZMod p × ℕ, 0)) := by
    refine tendsto_tsum_of_dominated_convergence hs (fun x => ?_)
      ((atImInfty_mem _).2 ⟨1, fun z hz x => (hb x z (show 1 / 3 < z.im by linarith)).2⟩)
    have h1 : Tendsto (fun τ : ℍ => 1 - complex_series_term x τ σ) atImInfty (𝓝 1) := by
      simpa [complex_series_term] using ((((qParam_tendsto_atImInfty hp).pow (x.1 + 1)).const_mul
        (ZMod.stdAddChar x.2.1)).mul_const (qParam p σ ^ (x.2.2 + 1))).const_sub 1
    simpa [residue_series_term_1] using (h1.clog Complex.one_mem_slitPlane).const_mul _
  refine ⟨fun τ hτ => (hei_109.cexp.differentiableAt (hU.mem_nhds hτ)).mdifferentiableAt.comp τ
    (mdifferentiable_coe τ), fun _ _ => Complex.exp_ne_zero _, one_ne_zero, 0, ?_⟩
  simpa [show ∀ τ, modular_pair_value c ψ τ σ = _ from fun τ => modular_pair_value_eq_tsum (c := fun _ => c ψ) (ψ := 0) τ σ] using hlim.cexp

theorem modular_family_mdiff (h : PrimeKernelExpansionData c m₀ N₀ t A r b β n m R) (hψ : ψ.GeneratedFunctionAlgebra t)
    (σ : ℍ) : MDiff (R ψ · σ) ∧ MDiff (R ψ σ) := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.pos.2.ne'
  have e : R ψ = fun τ₁ τ₂ => (n : ℂ)⁻¹ * ∑ i, ∑ i', (m ψ i i' : ℂ) * b i τ₁ * b i' τ₂ := by
    funext τ₁ τ₂
    rw [← h.tensor ψ τ₁ τ₂ hψ, inv_mul_cancel_left₀ hn]
  have hb : ∀ i, DifferentiableOn ℂ (fun z => b i (ofComplex z)) {z : ℂ | 0 < z.im} := fun i =>
    mdifferentiable_iff.mp (h.expansion i).1
  simp only [e, mdifferentiable_iff, Function.comp_def]
  exact ⟨.const_mul (.fun_sum fun i _ => .fun_sum fun _ _ => ((hb i).const_mul _).mul_const _) _,
    .const_mul (.fun_sum fun _ _ => .fun_sum fun i _ => (hb i).const_mul _) _⟩

private theorem sum_over_determinant_fiber (blo_104 : modular_discriminant_surj_and_orbit_fibers) (H : modular_expansion_condition_1 t N₀ m₀ c F) (O : WeightReflectionOrbit V t) {L₀ L₁ : ι → ℂ} (h_mem_1062 : ∀ ψ, IsMeromorphicUnitAtCusp p (paired_modular_sum 0 c (V ψ) N₀) (L₀ ψ))
    (hu₁ : ∀ ψ, IsMeromorphicUnitAtCusp p (paired_residue_function c N₀ (V ψ)) (L₁ ψ)) (hU : indexed_prime_residue_condition t c N₀)
    (h : PrimeKernelExpansionData c m₀ N₀ t A r b β n m R) : ∀ᶠ σ in atImInfty, ∀ τ : ℍ,
    ∏ ψ, R (V ψ) τ σ =
      ((∏ ψ, L₀ ψ) * ∏ ψ, L₁ ψ) *
        ∏ k ∈ Finset.Icc 1 m₀, ∏ x ∈ triple_indices k,
          (modular_discriminant τ - modular_discriminant (ofComplex ((x.1 * (σ : ℂ) + x.2.1) / x.2.2))) ^
            (24 * paired_coordinate_degree c V !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨Y₁, h_loc_480⟩ := meromorphic_unit_at_cusp_exp_modular_pair H
  obtain ⟨Y₂, h_loc_1239⟩ := q_difference_discriminant_factorization (p := p) blo_104
  choose! u hu using h_loc_1239
  choose! C hC using h.agree
  obtain ⟨B, hB⟩ := (Set.finite_range C).bddAbove
  refine (atImInfty_mem _).2 ⟨(m₀ + 1) * |Y₂| + |Y₁| + 3 * |B| + 1, fun σ hσ => ?_⟩
  have hpos : 0 ≤ m₀ * |Y₂| ∧ 0 ≤ |Y₂| ∧ 0 ≤ |Y₁| ∧ 0 ≤ |B| := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity
  have h_ne_zero_819 : 1 / 3 < σ.im := by linarith
  have h_lt_1193 : Y₂ < σ.im := by linarith [le_abs_self Y₂]
  set ρ : ℕ × ℕ × ℕ → ℍ := fun x => ofComplex ((x.1 * (σ : ℂ) + x.2.1) / x.2.2)
  set e : ℕ × ℕ × ℕ → ℕ := fun x => (24 * paired_coordinate_degree c V !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat
  set E := ∑ a ∈ Finset.Icc 1 m₀, if p ∣ a then paired_residue_index V c a 0 a else 0
  have hρ : ∀ k ∈ Finset.Icc 1 m₀, ∀ x ∈ triple_indices k,
      (ρ x : ℂ) = (x.1 * (σ : ℂ) + x.2.1) / x.2.2 ∧ Y₂ < (ρ x).im := fun k hk x hx => by
    simp only [triple_indices, Finset.mem_Icc, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at hk hx
    have ha : 0 < x.1 := Nat.pos_of_mul_pos_right (hx.2.1 ▸ hk.1)
    have hd : 0 < x.2.2 := Nat.zero_lt_of_lt hx.2.2
    refine ⟨(of_complex_affine_coe_and_im _ ha hd σ).1, ?_⟩
    have ha' : (1 : ℝ) ≤ x.1 := by exact_mod_cast ha
    have hd' : (x.2.2 : ℝ) ≤ m₀ := by exact_mod_cast (by omega : x.2.2 ≤ m₀)
    rw [(of_complex_affine_coe_and_im _ ha hd σ).2, lt_div_iff₀ (by exact_mod_cast hd)]
    nlinarith [le_abs_self Y₂, σ.im_pos, (Nat.cast_nonneg x.2.2 : (0 : ℝ) ≤ _)]
  have hg := (IsMeromorphicUnitAtCusp.witt_filtration_finset_prod (s := Finset.univ) fun ψ hψ =>
    (((((meromorphic_unit_at_cusp_q_param_zpow (-residue_component_value 0 c (V ψ) m₀)).mul (IsMeromorphicUnitAtCusp.const (zpow_ne_zero
      (-residue_component_value 1 c (V ψ) m₀) (qParam_ne_zero (h := p) σ)))).mul (h_loc_480 σ
      (by linarith [le_abs_self Y₁]) _ (O.1 ψ))).pow 24).mul
      (h_mem_1062 ψ)).mul (IsMeromorphicUnitAtCusp.const ((hu₁ ψ).ne_zero σ h_ne_zero_819))).mul
    ((IsMeromorphicUnitAtCusp.witt_filtration_finset_prod (s := Finset.Icc 1 m₀) fun k hk => IsMeromorphicUnitAtCusp.witt_filtration_finset_prod (s := triple_indices k)
      fun x hx => (hu _ (hρ k hk x hx).2).1.pow (e x)).mul ((hu σ h_lt_1193).1.pow E))
  obtain ⟨g, h_arg_11927, hg⟩ := (⟨_, rfl, hg⟩ : ∃ g, g = _ ∧ IsMeromorphicUnitAtCusp p g _)
  set M : ℍ → ℂ := fun τ => ∏ k ∈ Finset.Icc 1 m₀, ∏ x ∈ triple_indices k,
    (modular_discriminant τ - modular_discriminant (ρ x)) ^ e x with hM
  have h_loc_14898 : MDiff M := manifold_differentiable_prod fun _ _ => manifold_differentiable_prod fun _ _ =>
    (mdifferentiable_modular_discriminant.sub mdifferentiable_const).pow _
  have h_loc_13445 : MDiff fun τ => ∏ ψ, R (V ψ) τ σ :=
    manifold_differentiable_prod fun ψ hψ => (modular_family_mdiff h (O.1 ψ) σ).1
  have hrel : ∀ τ : ℍ, 1 / 3 < τ.im → modular_discriminant τ ≠ modular_discriminant σ → ∏ ψ, R (V ψ) τ σ = g τ * M τ := by
    intro τ hτ hj
    have hj' := sub_ne_zero.2 hj
    have h1 : ∏ ψ, residue_kernel_1 c (V ψ) m₀ τ σ ^ 24 = (∏ k ∈ Finset.Icc 1 m₀,
        ∏ x ∈ triple_indices k, u (ρ x) τ ^ e x) * M τ * (u σ τ * (modular_discriminant τ - modular_discriminant σ)) ^ E := by
      rw [← (hu σ h_lt_1193).2 τ hτ, hM, ← Finset.prod_mul_distrib]
      refine (residue_character_product_formula H O _ _).trans (congrArg (· * _) (Finset.prod_congr rfl fun k hk => ?_))
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun x hx => ?_
      rw [← mul_pow, ← (hu _ (hρ k hk x hx).2).2 τ hτ, (hρ k hk x hx).1]
    have h2 : ∏ ψ, (modular_discriminant τ - modular_discriminant σ) ^ residue_integer_value c (V ψ) m₀ = (modular_discriminant τ - modular_discriminant σ) ^ E := by
      rw [prod_zpow_eq_zpow_sum_2 _ _ hj', residue_integer_value_eq_divisor_sum H O, zpow_natCast]
    rw [mul_pow, ← mul_assoc, mul_right_comm _ (M τ), ← h2,
      ← div_eq_iff (h2 ▸ pow_ne_zero _ hj'), ← Finset.prod_div_distrib] at h1
    simp only [h_arg_11927]
    rw [mul_assoc, ← h1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ψ hψ => ?_
    rw [hC _ (O.1 ψ) τ σ
      ((hB ⟨_, rfl⟩).trans_lt (by nlinarith [le_abs_self B])) hj, two_variable_modular_kernel, residue_kernel,
      paired_residue_function]
    ring
  have first_period_eq : ∀ᶠ τ in atImInfty, M τ * (modular_discriminant τ - modular_discriminant σ) ≠ 0 := by
    filter_upwards [eventually_discriminant_ne_at_infty (modular_discriminant σ), (eventually_all_finset (Finset.Icc 1 m₀)).2
      fun k _ => (eventually_all_finset (triple_indices k)).2 fun x _ =>
        eventually_discriminant_ne_at_infty (modular_discriminant (ρ x))] with τ h₁ h₂
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k hk => Finset.prod_ne_zero_iff.2 fun x hx =>
      pow_ne_zero _ (sub_ne_zero.2 (h₂ k hk x hx))) (sub_ne_zero.2 h₁)
  have h_mem_2490 := fun τ => hg.modular_identity_extension (τ := τ)
    (N := fun τ => (∏ ψ, R (V ψ) τ σ) * (modular_discriminant τ - modular_discriminant σ)) (M := fun τ => M τ * (modular_discriminant τ - modular_discriminant σ))
    (fun γ τ => ?_) (fun γ τ => by simp only [hM, modular_discriminant_smul])
    (h_loc_14898.mul (mdifferentiable_modular_discriminant.sub mdifferentiable_const))
    (fun h0 => by simpa [congrFun h0] using first_period_eq.exists) fun τ hτ => ?_
  · refine eq_of_eventually_eq_at_cusp h_loc_13445 (mdifferentiable_const.mul h_loc_14898) ?_
    filter_upwards [eventually_discriminant_ne_at_infty (modular_discriminant σ),
      (tendsto_comap (f := im)).eventually (eventually_gt_atTop (1 / 3))] with τ h₁ h₂
    rw [hrel τ h₂ h₁, h_mem_2490 τ h₂, ← product_eq_product_local_factors O hu₁ hU h_ne_zero_819, ← Finset.prod_mul_distrib (f := L₀)]
    congr 1
    have h1 := residue_character_product_formula H O 0 σ
    have h2 : ∀ ψ : ι, ∏ a ∈ Finset.Icc 1 m₀, ∏ d ∈ Finset.Icc 1 m₀, ∏ b : ZMod p,
        (qParam p σ ^ d - ZMod.stdAddChar b * 0 ^ a) ^ residue_character_sum c (V ψ) a b d =
          qParam p σ ^ residue_component_value 1 c (V ψ) m₀ := fun ψ => by
      simp only [residue_component_value, ← prod_zpow_eq_zpow_sum_2 _ _ (qParam_ne_zero (h := p) σ)]
      refine Finset.prod_congr rfl fun a ha => Finset.prod_congr rfl fun d _ =>
        Finset.prod_congr rfl fun b _ => ?_
      rw [zero_pow (Nat.one_le_iff_ne_zero.1 (Finset.mem_Icc.1 ha).1), mul_zero, sub_zero,
        ite_eq_right one_ne_zero, _root_.zpow_mul, zpow_natCast]
    simp only [h2, zero_pow (Fact.out : p.Prime).ne_zero] at h1
    rw [Finset.prod_congr rfl fun k hk => Finset.prod_congr rfl fun x hx => by
      rw [(hρ k hk x hx).1], ← h1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ψ _ => ?_
    have := zpow_ne_zero (residue_component_value 1 c (V ψ) m₀) (qParam_ne_zero (h := p) σ)
    rw [_root_.zpow_neg]
    field_simp
  · obtain ⟨e, he⟩ := O.2 1 (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ)
    rw [modular_discriminant_smul, Fintype.prod_equiv e _ _ fun ψ => ?_]
    rw [he, Matrix.SpecialLinearGroup.coe_one, PairedCoordinateIndices.one_mul_paired_coordinates]
    exact (h.modular_action_equivariance _ γ 1 τ σ (O.1 ψ)).2
  · by_cases hj : modular_discriminant τ = modular_discriminant σ
    · simp [hj]
    · rw [hrel τ hτ hj, mul_assoc]

theorem PrimeKernelExpansionData.prod_eq (blo_104 : modular_discriminant_surj_and_orbit_fibers) (H : modular_expansion_condition_1 t N₀ m₀ c F) (O : WeightReflectionOrbit V t) {L₀ L₁ : ι → ℂ} (h_mem_1062 : ∀ ψ, IsMeromorphicUnitAtCusp p (paired_modular_sum 0 c (V ψ) N₀) (L₀ ψ))
    (hu₁ : ∀ ψ, IsMeromorphicUnitAtCusp p (paired_residue_function c N₀ (V ψ)) (L₁ ψ)) (hU : indexed_prime_residue_condition t c N₀)
    (h : PrimeKernelExpansionData c m₀ N₀ t A r b β n m R) (τ₁ τ₂ : ℍ) :
    ∏ ψ, R (V ψ) τ₁ τ₂ =
      ((∏ ψ, L₀ ψ) * ∏ ψ, L₁ ψ) *
        ∏ k ∈ Finset.Icc 1 m₀, ∏ x ∈ triple_indices k,
          (modular_discriminant τ₁ - modular_discriminant (ofComplex ((x.1 * (τ₂ : ℂ) + x.2.1) / x.2.2))) ^
            (24 * paired_coordinate_degree c V !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat := by
  refine eq_of_eventually_eq_at_cusp (manifold_differentiable_prod fun ψ hψ =>
    (modular_family_mdiff h (O.1 ψ) τ₁).2) (mdifferentiable_const.mul
      (manifold_differentiable_prod fun k hk => manifold_differentiable_prod fun x hx => ?_))
    ((sum_over_determinant_fiber blo_104 H O h_mem_1062 hu₁ hU h).mono fun σ hσ => hσ τ₁) τ₂
  simp only [triple_indices, Finset.mem_Icc, Finset.mem_filter] at hk hx
  exact (mdifferentiable_const.sub (mdifferentiable_modular_discriminant.comp (mdiff_affine_upper_half_plane _
    (Nat.pos_of_mul_pos_right (hx.2.1 ▸ hk.1)) (Nat.zero_lt_of_lt hx.2.2)))).pow _

private theorem coefficient_product_invariant (H : modular_expansion_condition_1 t N₀ m₀ c F) (hψ : ψ.GeneratedFunctionAlgebra t)
    (X : Matrix (Fin 2) (Fin 2) ℤ) (g : SL(2, ℤ)) :
    polynomial_coefficient_product c (ψ * g.1.map ((↑) : ℤ → ZMod p)) (X * g.1) = polynomial_coefficient_product c ψ X := by
  classical
  have hiff : (∃ (k : ℤ) (u : SL(2, ℤ)), X * g.1 = (p * k) • u.1) ↔
      ∃ (k : ℤ) (u : SL(2, ℤ)), X = (p * k) • u.1 := by
    constructor
    · rintro ⟨k, u, hu⟩
      refine ⟨k, u * g⁻¹, ?_⟩
      rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.smul_mul, ← hu, Matrix.mul_assoc,
        ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one,
        Matrix.mul_one]
    · rintro ⟨k, u, rfl⟩
      exact ⟨k, u * g, by rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.smul_mul]⟩
  obtain ⟨-, -, -, -, -, -, -, hinv, -⟩ := H.2.2 ψ hψ
  have h1 := hinv 1 (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g) (-X.det)
    (X.map ((↑) : ℤ → ZMod p))
  simp only [Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul, PairedCoordinateIndices.one_mul_paired_coordinates] at h1
  have is_unit_of_matrix_base_change : (X * g.1).map ((↑) : ℤ → ZMod p) =
      X.map ((↑) : ℤ → ZMod p) * g.1.map ((↑) : ℤ → ZMod p) :=
    Matrix.map_mul (f := Int.castRingHom (ZMod p))
  unfold polynomial_coefficient_product
  rw [Matrix.det_mul, g.2, mul_one, is_unit_of_matrix_base_change]
  exact if_congr hiff rfl h1

private theorem coefficient_product_eq_residue_weight (H : modular_expansion_condition_1 t N₀ m₀ c F) (O : WeightReflectionOrbit V t) (x : ℕ × ℕ × ℕ)
    (g : SL(2, ℤ)) :
    ∑ ψ, polynomial_coefficient_product c (V ψ) (matrix_of_triple x * g.1) =
      paired_coordinate_degree c V !![(x.1 : ℤ), x.2.1; 0, x.2.2] := by
  have hadj : (!![(x.1 : ℤ), x.2.1; 0, x.2.2] : Matrix (Fin 2) (Fin 2) ℤ).adjugate =
      matrix_of_triple x := by
    simp [matrix_of_triple, Matrix.adjugate_fin_two_of]
  let u : SL(2, ZMod p) := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g
  unfold paired_coordinate_degree
  rw [hadj]
  symm
  obtain ⟨e, he⟩ := O.2 1 u
  refine Fintype.sum_equiv e _ _ fun ψ => ?_
  rw [he, Matrix.SpecialLinearGroup.coe_one, PairedCoordinateIndices.one_mul_paired_coordinates]
  exact (coefficient_product_invariant H (O.1 ψ) _ g).symm

private theorem matrix_residue_sum_formula (blo_104 : modular_discriminant_surj_and_orbit_fibers) (hS : torsion_coordinate_polynomial_valuation_condition_1) (H : modular_expansion_condition_1 t N₀ m₀ c F) (O : WeightReflectionOrbit V t)
    (τ₁ τ₂ : ℍ) :
    ∃ s : Finset (Matrix (Fin 2) (Fin 2) ℤ), (∀ X ∈ s, PrescribedLocalFactors X τ₁ τ₂ ∧ -X ∉ s) ∧
      ∑ k ∈ Finset.Icc 1 m₀, ∑ x ∈ triple_indices k,
        (24 * paired_coordinate_degree c V !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat *
          (if modular_discriminant (ofComplex ((x.1 * (τ₂ : ℂ) + x.2.1) / x.2.2)) = modular_discriminant τ₁ then analytic_prime_index τ₁ else 0) =
      ∑ ψ,
        (24 * ∑ X ∈ s, polynomial_coefficient_product c (V ψ) X).toNat := by
  classical
  choose G hG hcard using fun x : ℕ × ℕ × ℕ =>
    discriminant_fiber_formula blo_104 hS τ₁ (ofComplex ((x.1 * (τ₂ : ℂ) + x.2.1) / x.2.2))
  let I : Finset (Σ _ : ℕ, Σ _ : ℕ × ℕ × ℕ, SL(2, ℤ)) :=
    (Finset.Icc 1 m₀).sigma fun k => (triple_indices k).sigma G
  let f : (Σ _ : ℕ, Σ _ : ℕ × ℕ × ℕ, SL(2, ℤ)) → Matrix (Fin 2) (Fin 2) ℤ :=
    fun i => matrix_of_triple i.2.1 * i.2.2.1
  have hI : ∀ i ∈ I, 0 < i.2.1.1 ∧ i.2.1.2.1 < i.2.1.2.2 ∧ i.2.1.1 * i.2.1.2.2 = i.1 ∧
      i.2.2 ∈ G i.2.1 := by
    intro i hi
    simp only [I, Finset.mem_sigma, triple_indices, Finset.mem_filter, Finset.mem_Icc] at hi
    obtain ⟨⟨hk, -⟩, ⟨-, hx, hb⟩, hg⟩ := hi
    exact ⟨Nat.pos_of_ne_zero fun h0 => by simp [h0] at hx; omega, hb, hx, hg⟩
  have h_loc_3012 : ∀ i ∈ I, PrescribedLocalFactors (f i) τ₁ τ₂ := fun i hi =>
    prescribed_local_factors_mul_2 (hI i hi).1 (Nat.zero_lt_of_lt (hI i hi).2.1) (hG _ _ (hI i hi).2.2.2).1
  have hinj : Set.InjOn f I := by
    rintro ⟨k, x, g⟩ hi ⟨k', x', g'⟩ hi' h
    obtain ⟨ha, hb, hk, -⟩ := hI _ hi
    obtain ⟨-, hb', hk', -⟩ := hI _ hi'
    obtain ⟨rfl, rfl⟩ := matrix_of_triple_factor_unique ha hb hb' h
    obtain rfl : k = k' := hk.symm.trans hk'
    rfl
  refine ⟨I.image f, fun X hX => ?_, ?_⟩
  · obtain ⟨⟨k, x, g⟩, hi, rfl⟩ := Finset.mem_image.mp hX
    refine ⟨h_loc_3012 _ hi, fun hc => ?_⟩
    obtain ⟨⟨k', x', g'⟩, hi', h⟩ := Finset.mem_image.mp hc
    obtain ⟨-, hb, -, hg⟩ := hI _ hi
    obtain ⟨ha', hb', -, hg'⟩ := hI _ hi'
    have h' : matrix_of_triple x' * g'.1 = matrix_of_triple x * (-g).1 := by
      rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.mul_neg]
      exact h
    obtain ⟨rfl, rfl⟩ := matrix_of_triple_factor_unique ha' hb' hb h'
    exact (hG _ _ hg).2 hg'
  have hpos : ∀ ψ : ι, (V ψ).GeneratedFunctionAlgebra t → ∀ i ∈ I, 0 ≤ polynomial_coefficient_product c (V ψ) (f i) := fun ψ hψ i hi =>
    (coefficient_product_le_weight H hψ (h_loc_3012 i hi).1).1
  apply Nat.cast_injective (R := ℤ)
  have hR : ∀ ψ ∈ Finset.univ,
      ((24 * ∑ X ∈ I.image f, polynomial_coefficient_product c (V ψ) X).toNat : ℤ) =
        ∑ i ∈ I, 24 * polynomial_coefficient_product c (V ψ) (f i) := by
    intro ψ hψ
    rw [Finset.sum_image hinj, Int.toNat_of_nonneg (mul_nonneg (by norm_num)
      (Finset.sum_nonneg (hpos ψ (O.1 ψ)))), Finset.mul_sum]
  rw [Nat.cast_sum, Nat.cast_sum, Finset.sum_congr rfl hR, Finset.sum_comm, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Nat.cast_sum, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun x hx => ?_
  have h_loc_5629 : ∀ g ∈ G x, ∑ ψ,
      24 * polynomial_coefficient_product c (V ψ) (f ⟨k, x, g⟩) =
        ((24 * paired_coordinate_degree c V !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat : ℤ) := by
    intro g hg
    have hi : (⟨k, x, g⟩ : Σ _ : ℕ, Σ _ : ℕ × ℕ × ℕ, SL(2, ℤ)) ∈ I := by
      simp only [I, Finset.mem_sigma]
      exact ⟨hk, hx, hg⟩
    rw [← coefficient_product_eq_residue_weight H O x g, Int.toNat_of_nonneg (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun ψ hψ => hpos ψ (O.1 ψ) _ hi)), Finset.mul_sum]
  rw [Finset.sum_congr rfl h_loc_5629, Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_mul, mul_comm]

theorem exists_bounded_meromorphic_cusp_unit (H : modular_expansion_condition_1 t N₀ m₀ c F) (hy : t.2 ≤ p ^ (4 - t.1)) (hψ : ψ.GeneratedFunctionAlgebra t) :
    ∃ L, ‖L‖ ≤ p ^ (12 * (2 * N₀) + 12 * (10 ^ 6 * N₀)) ∧ IsMeromorphicUnitAtCusp p (paired_residue_function c N₀ ψ) L := by
  have hp := (Fact.out : p.Prime).pos
  obtain ⟨L, a, e⟩ := exists_bounded_cusp_unit 1 c N₀ ψ
  refine ⟨_, ?_, (IsMeromorphicUnitAtCusp.const (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne'))).mul e⟩
  rw [norm_mul, norm_pow, Complex.norm_natCast, pow_add]
  gcongr
  · exact Nat.one_le_cast.2 hp
  have := (H.2.2 ψ hψ).2.2.2.2.2.1 (exists_character_of_lie_compatibility 0 none ![1, 0]) (lie_character_index_unique (by simp) _).1.2 (lie_character_index_unique (by simp) _).1.1
  have y : (t.2 : ℝ) / p ^ (4 - t.1) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hy) (by positivity)
  rw [algebraic_relation_of_cofinite_specializations, Int.toNat_le, ← Int.cast_le (R := ℝ), this]
  unfold wt
  push_cast
  rw [mul_comm (2 : ℝ) N₀]
  gcongr
  split_ifs <;> simp <;> linarith

def mem_of_iterate_smul_relation (ψ : PairedCoordinateIndices p) (z : SL(2, ZMod p) × SL(2, ZMod p)) : PairedCoordinateIndices p := (z.1⁻¹).1 * ψ * z.2.1

theorem relation_closure_subset (hψ : ψ.GeneratedFunctionAlgebra t) : WeightReflectionOrbit (mem_of_iterate_smul_relation ψ) t :=
  ⟨fun z => (hψ.left (by rw [(z.1⁻¹).2]; simp)).right (by rw [z.2.2]; simp), fun g h =>
    ⟨(Equiv.mulRight g⁻¹).prodCongr (Equiv.mulRight h), fun z => by
      rw [PairedCoordinateIndices.fiber_sum_eq_sum_indicator g.1, mem_of_iterate_smul_relation, mem_of_iterate_smul_relation, PairedCoordinateIndices.fiber_sum_eq_sum_indicator, PairedCoordinateIndices.fiber_sum_eq_sum_indicator]; exact (congrArg₂ (aeval_preserves_congruence · · ψ) (by simp) rfl).trans (PairedCoordinateIndices.aeval_congruence_comp _ _ _ _ _).symm⟩⟩

theorem PrimeKernelExpansionData.exists_prescribed_local_factors_bound (h : PrimeKernelExpansionData c m₀ N₀ t A r b β n m R) (H : modular_expansion_condition_1 t N₀ m₀ c F)
    (hy : t.2 ≤ p ^ (4 - t.1)) (hU : indexed_prime_residue_condition t c N₀) (hψ : ψ.GeneratedFunctionAlgebra t) (τ₁ τ₂ : ℍ) : ∃ s : Finset matrix_degree_condition_1,
      (∀ X ∈ s, PrescribedLocalFactors X τ₁ τ₂) ∧ valuation_pow_degree_le_of_total_degree_le (R ψ τ₁) τ₂ ≤ (24 * ∑ X ∈ s, polynomial_coefficient_product c ψ X).toNat := by
  have O := relation_closure_subset hψ
  obtain ⟨s, hs, hsum⟩ := matrix_residue_sum_formula combined_arithmetic_conditions.1 combined_arithmetic_conditions.2.2.2.2.2 H O τ₁ τ₂
  choose L₀ _ h_mem_1062 using fun z => exists_bounded_cusp_unit 0 c N₀ (mem_of_iterate_smul_relation ψ z)
  choose L₁ _ hu₁ using fun z => exists_bounded_meromorphic_cusp_unit H hy (O.1 z)
  have height_bound_prod := analytic_order_prod Finset.univ (fun z (w : ℂ) => R (mem_of_iterate_smul_relation ψ z) τ₁ (ofComplex w)) τ₂
    fun z _ => h.analytic_on_second_argument (O.1 z) τ₁ _ τ₂.im_pos
  simp only [h.prod_eq combined_arithmetic_conditions.1 H O h_mem_1062 hu₁ hU τ₁] at height_bound_prod
  rw [discriminant_difference_product combined_arithmetic_conditions.2.1 τ₁ τ₂ (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun z _ => (h_mem_1062 z).linear_map_ne_zero)
    (Finset.prod_ne_zero_iff.2 fun z _ => (hu₁ z).linear_map_ne_zero)), hsum] at height_bound_prod
  have := term_le_of_sum_le _ _ (fun z => (24 * ∑ X ∈ s, polynomial_coefficient_product c (mem_of_iterate_smul_relation ψ z) X).toNat) (Finset.mem_univ 1)
    (fun z _ => h.coefficient_sum_local_factors prime_residue_condition_holds_17 H (O.1 z) τ₁ τ₂ s hs) height_bound_prod.ge
  exact ⟨s, fun X a => (hs X a).1, by simpa [mem_of_iterate_smul_relation, valuation_pow_degree_le_of_total_degree_le] using this⟩

end PrimeValuations.E
