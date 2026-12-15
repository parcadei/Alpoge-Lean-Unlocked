module
public import P.ResidueCongrMul_M19170
public import P.ExistsSpecializationNonvanishing_M72888
public import P.AevalSmulOfIsHomogeneous_M11688
public import P.HeightBoundOfDegreewiseEstimate_M56592

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open NumberField Height Module MvPolynomial

namespace generating_point_field_extension_condition
variable {k : Type} [Field k] {r : ℕ} {h_arg_4678 : Type} {ρ : h_arg_4678 → MvPolynomial (Fin (r + 1)) k}

theorem polynomial_specialization_transfer (ω : HomogeneousCoefficientSystem ρ) {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)}
    {ξ : Fin (r + 1) → K} {ι' : Type} {σ : ι' → MvPolynomial (Fin (r + 1)) k} (hno : ω.pointed_polynomial_condition o ξ σ)
    (h_loc_23709 : ξ o = 1) : ∃ i, aeval ξ (σ i) ≠ 0 := by
  obtain ⟨i, w, -, hw⟩ := hno ⊤ o (fun _ => ValuationSubring.mem_top _) (by rw [h_loc_23709]; exact one_ne_zero)
    (fun _ => ValuationSubring.mem_top _)
  refine ⟨i, fun h0 => ?_⟩
  have hx : (fun l => ξ l / ξ o) = ξ := by
    funext l
    rw [h_loc_23709, div_one]
  have h_loc_10758 : ∀ w : List (Derivation k K K), w.foldr (fun D f => D f) (0 : K) = 0 := by
    intro w
    induction w with
    | nil => rfl
    | cons D w ih => simp [List.foldr, ih]
  rw [hx, h0, h_loc_10758, Valuation.map_zero] at hw
  exact absurd hw (not_le.2 zero_lt_one)

end generating_point_field_extension_condition

open generating_point_field_extension_condition in
theorem number_field_extension_condition_holds_6 : generating_point_field_extension_condition := by
  intro h_arg_5368 h_arg_1371 hInt h_arg_4282 k _ _ r ι _ ρ hρ ω G commuting_matrix_polynomial_relation nonvanishing_on_closed_ball_of_frequently K _ _ o ξ hg ι' _ σ e hσ h_mem_2244 hno ε hε
  classical
  obtain ⟨Φ⟩ := h_arg_5368 k r ι ρ hρ ω G commuting_matrix_polynomial_relation nonvanishing_on_closed_ball_of_frequently K o ξ hg
  obtain ⟨N, hPs⟩ := h_arg_1371 k r ι ρ hρ ω K o ξ Φ ι' σ e hσ hno
  let complex_parameter_set : Finset (Fin (r + 1)) := Finset.univ.filter fun b => ω.Λ b = ∅ ∧ ξ b ≠ 0
  have hIs : ∀ b ∈ complex_parameter_set, ω.projective_point_field_condition ξ fun F _ _ z t => ∃ T : Finset (FinitePlace F),
      (∀ w ∈ T, ∀ l, w (z.val (ξ l / ξ b)) ≤ 1) ∧
      t = ∑ w ∈ T, -Real.log (⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (σ i)))) := fun b hb => by
    obtain ⟨hb1, hb2⟩ := (Finset.mem_filter.1 hb).2
    exact hInt k r ι ρ hρ ω K o ξ Φ commuting_matrix_polynomial_relation b hb1 hb2 ι' σ (homogeneous_coefficient_system_bound_1 ω hρ hg.1 Φ h_mem_2244 hb1 hb2)
  obtain ⟨A₀, hA₀⟩ := hPs.add (HomogeneousCoefficientSystem.projective_point_field_condition.pol_100 complex_parameter_set hIs)
  obtain ⟨𝒢, h𝒢⟩ := hA₀ ε hε
  choose ConvexCoordinateChart hC using h𝒢
  obtain ⟨i₀, hi₀⟩ := polynomial_specialization_transfer ω hno hg.1.2.1
  choose indexed_series_transform BoundedMatrixComparison dyadic_quadratic_valuation_bound h_loc_7783 h_arg_10718 h_loc_13041 using fun g : K => exists_local_integral_of_valuation_mem (k := k) hg.2.1 hg.1.2.1 g
  let q : MvPolynomial (Fin (r + 1)) k := X o * (∏ b ∈ complex_parameter_set, X b) * σ i₀ * ∏ g ∈ 𝒢, indexed_series_transform g
  have hqhom : q.IsHomogeneous (1 + ∑ b ∈ complex_parameter_set, 1 + e + ∑ g ∈ 𝒢, dyadic_quadratic_valuation_bound g) :=
    (((isHomogeneous_X k o).mul (IsHomogeneous.prod _ _ _ fun b _ => isHomogeneous_X k b)).mul (hσ i₀)).mul
      (IsHomogeneous.prod _ _ _ fun g _ => h_loc_7783 g)
  have h_loc_10213 : aeval ξ q ≠ 0 := by
    simp only [q, map_mul, map_prod, aeval_X, hg.1.2.1, one_mul]
    exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun b hb => (Finset.mem_filter.1 hb).2.2) hi₀)
      (Finset.prod_ne_zero_iff.2 fun g _ => h_arg_10718 g)
  obtain ⟨MultiplicativeBifiltration, Int_101, hc⟩ := h_arg_4282 k r ι Unit ρ hρ ω G commuting_matrix_polynomial_relation nonvanishing_on_closed_ball_of_frequently (fun _ => q) (fun _ => ⟨_, hqhom⟩)
  refine ⟨q, _, |A₀| + N + e * |MultiplicativeBifiltration|, fun d => |ConvexCoordinateChart d| + e * |Int_101 d|, hqhom, h_loc_10213, ?_⟩
  intro F E _ _ _ _ _ _ _ _ z P hP
  have hbc := ω.coordinate_height_nonneg z
  have hD := HomogeneousCoefficientSystem.one_le_one_add_log_discr F
  have hh := logHeight_nonneg z
  have h_loc_5305 := logHeight_nonneg fun i => aeval z (σ i)
  have e0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have h_le_6830 : A₀ * ω.filtered_finite_place_log_norm_sum z ≤ |A₀| * ω.filtered_finite_place_log_norm_sum z := mul_le_mul_of_nonneg_right (le_abs_self _) hbc
  have hC' : ConvexCoordinateChart (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ≤
      |ConvexCoordinateChart (finrank ℚ F)| * (1 + Real.log |(discr F : ℝ)|) := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have h_loc_24874 : 0 ≤ (e : ℝ) * |MultiplicativeBifiltration| * ω.filtered_finite_place_log_norm_sum z := mul_nonneg (mul_nonneg e0 (abs_nonneg _)) hbc
  have h_le_7215 : 0 ≤ (e : ℝ) * |Int_101 (finrank ℚ F)| * (1 + Real.log |(discr F : ℝ)|) :=
    mul_nonneg (mul_nonneg e0 (abs_nonneg _)) (by linarith)
  have h_le_7926 : 0 ≤ |A₀| * ω.filtered_finite_place_log_norm_sum z := mul_nonneg (abs_nonneg _) hbc
  have lie_103 : 0 ≤ (N : ℝ) * ω.filtered_finite_place_log_norm_sum z := mul_nonneg (Nat.cast_nonneg _) hbc
  have analytic_geometry : 0 ≤ |ConvexCoordinateChart (finrank ℚ F)| * (1 + Real.log |(discr F : ℝ)|) := mul_nonneg (abs_nonneg _) (by linarith)
  have h_loc_7603 : 0 ≤ ε * logHeight z := mul_nonneg hε.le hh
  by_cases hqz : aeval z q = 0
  · have hon : P.power_series_evaluation_condition fun _ : Unit => q := (HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.affine_ratio_cover_compatibility (fun _ => ⟨_, hqhom⟩) hP).2 fun _ =>
      (aeval_algebraMap_eq_zero_iff_of_injective (B := E) (h := (algebraMap F E).injective)).2 hqz
    rcases hc F E z P hP hon with h | h
    · exact Or.inl h
    · right
      have h1 : MultiplicativeBifiltration * ω.filtered_finite_place_log_norm_sum z ≤ |MultiplicativeBifiltration| * ω.filtered_finite_place_log_norm_sum z := mul_le_mul_of_nonneg_right (le_abs_self _) hbc
      have h2 : Int_101 (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ≤
          |Int_101 (finrank ℚ F)| * (1 + Real.log |(discr F : ℝ)|) := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
      have h3 : (e : ℝ) * logHeight z ≤
          e * (|MultiplicativeBifiltration| * ω.filtered_finite_place_log_norm_sum z + |Int_101 (finrank ℚ F)| * (1 + Real.log |(discr F : ℝ)|)) :=
        mul_le_mul_of_nonneg_left (by linarith) e0
      nlinarith
  · right
    have h_ne_208 : z o ≠ 0 := fun h0 => hqz (by simp only [q, map_mul, aeval_X, h0, zero_mul])
    have hzρ : ∀ i, aeval z (ρ i) = 0 := fun i =>
      (aeval_algebraMap_eq_zero_iff_of_injective (B := E) (h := (algebraMap F E).injective)).1
        (HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.polynomial_window_estimate hρ hP i)
    obtain ⟨x, hx⟩ : ∃ x : Fin (r + 1) → F, x = fun l => z l / z o := ⟨_, rfl⟩
    have hxs : x = (z o)⁻¹ • z := by
      rw [hx]
      funext l
      simp [div_eq_inv_mul]
    have hxo : x o = 1 := by rw [hx]; exact div_self h_ne_208
    have hspec : ∀ p : MvPolynomial (Fin (r + 1)) k, aeval ξ p = 0 → aeval x p = 0 := by
      rw [hx]
      exact polynomial_system_solution_property ω hρ hg z hzρ h_ne_208
    have hxq : aeval x q ≠ 0 := by
      rw [hxs, aeval_smul_of_is_homogeneous hqhom]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h_ne_208)) hqz
    obtain ⟨block_witt_lift, hlo_100, h_mem_2162⟩ := exists_specialization_nonvanishing ξ x hspec q hxq
    have h_mem_1635 : ∀ l, ξ l ∈ block_witt_lift.A ∧ block_witt_lift.val (ξ l) = x l := fun l => by simpa using h_mem_2162 (X l)
    have hk : ∀ c : k, algebraMap k K c ∈ block_witt_lift.A ∧ block_witt_lift.val (algebraMap k K c) = algebraMap k F c := fun c => by
      simpa using h_mem_2162 (C c)
    have hA : ∀ p : MvPolynomial (Fin (r + 1)) k, aeval ξ p ∈ block_witt_lift.A := fun p => (h_mem_2162 p).1
    have hdvd : ∀ a, a ∣ q → (aeval ξ a)⁻¹ ∈ block_witt_lift.A := fun a ha => inv_aeval_mem_of_dvd block_witt_lift ξ hA hlo_100 ha h_loc_10213
    have h_loc_84 : ∀ b ∈ complex_parameter_set, ∀ p : MvPolynomial (Fin (r + 1)) k, aeval (fun l => ξ l / ξ b) p ∈ block_witt_lift.A ∧
        block_witt_lift.val (aeval (fun l => ξ l / ξ b) p) = aeval (fun l => x l / x b) p := by
      intro b hb p
      have h_mem_1352 := (Finset.mem_filter.1 hb).2.2
      have hinv : (ξ b)⁻¹ ∈ block_witt_lift.A := by
        have := hdvd (X b) ((((Finset.dvd_prod_of_mem X hb).mul_left (X o)).mul_right (σ i₀)).mul_right _)
        simpa using this
      have h_loc_16709 : block_witt_lift.val (ξ b)⁻¹ = (x b)⁻¹ := by rw [map_inv_of_mem block_witt_lift (h_mem_1635 b).1 hinv h_mem_1352, (h_mem_1635 b).2]
      have hy : ∀ l, ξ l / ξ b ∈ block_witt_lift.A ∧ block_witt_lift.val (ξ l / ξ b) = x l / x b := fun l => by
        refine ⟨by rw [div_eq_mul_inv]; exact block_witt_lift.A.mul_mem (h_mem_1635 l).1 hinv, ?_⟩
        rw [div_eq_mul_inv, residue_congr_mul block_witt_lift (h_mem_1635 l).1 hinv, (h_mem_1635 l).2, h_loc_16709, div_eq_mul_inv]
      obtain ⟨h1, h2⟩ := place_aeval block_witt_lift hk _ (fun l => (hy l).1) p
      refine ⟨h1, ?_⟩
      rw [h2]
      exact congrArg (fun y => aeval y p) (funext fun l => (hy l).2)
    have hme_101 : ∀ g ∈ 𝒢, g ∈ block_witt_lift.A := fun g hg' => by
      have hinv := hdvd (indexed_series_transform g) ((Finset.dvd_prod_of_mem indexed_series_transform hg').mul_left _)
      have : g = aeval ξ (BoundedMatrixComparison g) * (aeval ξ (indexed_series_transform g))⁻¹ := by rw [← h_loc_13041 g, mul_inv_cancel_right₀ (h_arg_10718 g)]
      rw [this]
      exact block_witt_lift.A.mul_mem (hA _) hinv
    have h_ne_zero_572 : aeval x (σ i₀) ≠ 0 := fun h0 => hxq (by simp only [q, map_mul, h0, mul_zero, zero_mul])
    obtain ⟨T₀, S, c, hT₀, hS, hsplit⟩ := approximate_translation_weight_bound ω σ hσ x hxo i₀ h_ne_zero_572
    have h_loc_13642 : ∀ w ∈ S, c w ∈ complex_parameter_set := fun w hw => by
      obtain ⟨h1, h2, -⟩ := hS w hw
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, fun h0 => h2 ?_⟩
      simpa using hspec (X (c w)) (by simpa using h0)
    have hle_123 : ∀ b ∈ complex_parameter_set, ∀ w ∈ S.filter (fun w => c w = b), ∀ l, w (block_witt_lift.val (ξ l / ξ b)) ≤ 1 := by
      intro b hb w hw l
      obtain ⟨h_loc_23872, h_loc_8932⟩ := Finset.mem_filter.1 hw
      have := (h_loc_84 b hb (X l)).2
      simp only [aeval_X] at this
      rw [this, ← h_loc_8932]
      exact (hS w h_loc_23872).2.2.1 l
    have h_loc_4959 : ∀ l, block_witt_lift.val (ξ l) = x l := fun l => (h_mem_1635 l).2
    have h_loc_14846 : ∀ i, block_witt_lift.val (aeval ξ (σ i)) = aeval x (σ i) := fun i => (h_mem_2162 (σ i)).2
    have ht₁ : (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log ((⨆ l, v (x l)) ^ e / ⨆ i, v (aeval x (σ i))) +
        ∑ w ∈ T₀, Real.log ((⨆ l, w (x l)) ^ e / ⨆ i, w (aeval x (σ i))) -
        N * ∑ w ∈ T₀, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) =
        ∑ v : InfinitePlace F, v.mult * Real.log ((⨆ l, v (block_witt_lift.val (ξ l))) ^ e / ⨆ i, v (block_witt_lift.val (aeval ξ (σ i)))) +
          ∑ w ∈ T₀, (Real.log ((⨆ l, w (block_witt_lift.val (ξ l))) ^ e / ⨆ i, w (block_witt_lift.val (aeval ξ (σ i)))) -
            N * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) := by
      simp only [h_loc_4959, h_loc_14846, Finset.sum_sub_distrib, Finset.mul_sum]
      ring
    let spec_sup_to_inverse : Fin (r + 1) → ℝ := fun b =>
      ∑ w ∈ S.filter (fun w => c w = b), -Real.log (⨆ i, w (block_witt_lift.val (aeval (fun l => ξ l / ξ b) (σ i))))
    have ht₂ : ∑ w ∈ S, -Real.log (⨆ i, w (aeval (fun l => x l / x (c w)) (σ i))) = ∑ b ∈ complex_parameter_set, spec_sup_to_inverse b := by
      rw [← Finset.sum_fiberwise_of_maps_to h_loc_13642]
      refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun w hw => ?_
      have h_loc_8932 := (Finset.mem_filter.1 hw).2
      have hcb := fun p => (h_loc_84 b hb p).2
      rw [h_loc_8932]
      simp only [hcb]
    have h_loc_3471 := hC (finrank ℚ F) F rfl block_witt_lift hme_101 (fun c => (hk c).1) _
      ⟨_, _, ⟨T₀, ht₁⟩, ⟨spec_sup_to_inverse, fun b hb => ⟨_, hle_123 b hb, rfl⟩, ht₂.le⟩, le_rfl⟩
    have h_loc_14681 : (fun l => block_witt_lift.val (ξ l)) = x := funext h_loc_4959
    rw [h_loc_14681] at h_loc_3471
    have h_cont_24 : ∑ w ∈ T₀, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ ω.filtered_finite_place_log_norm_sum x := by
      have h := ArithmeticExtensions_2.finite_place_comparison_of_empty_support ω x o hxo hg.1.1 (· ∈ T₀) hT₀
      have e1 : (∑ᶠ w : FinitePlace F, if w ∈ T₀ then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) =
          ∑ w ∈ T₀, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
        rw [finsum_eq_sum_of_support_subset _ (s := T₀) ?_]
        · exact Finset.sum_congr rfl fun w hw => if_pos hw
        · intro w hw
          by_contra h'
          exact (Function.mem_support.1 hw) (if_neg h')
      exact e1.symm.le.trans (by convert h)
    have hhx : logHeight x = logHeight z := by
      rw [hxs]
      exact logHeight_smul_eq_logHeight z (inv_ne_zero h_ne_208)
    have h_loc_5318 : logHeight (fun i => aeval x (σ i)) = logHeight (fun i => aeval z (σ i)) := by
      have : (fun i => aeval x (σ i)) = ((z o)⁻¹ ^ e) • fun i => aeval z (σ i) := by
        funext i
        rw [hxs, aeval_smul_of_is_homogeneous (hσ i)]
        rfl
      rw [this]
      exact logHeight_smul_eq_logHeight _ (pow_ne_zero _ (inv_ne_zero h_ne_208))
    have h_loc_11801 : ω.filtered_finite_place_log_norm_sum x = ω.filtered_finite_place_log_norm_sum z := by
      rw [hxs]
      exact coordinate_height_smul ω z (inv_ne_zero h_ne_208)
    rw [hhx, h_loc_11801] at h_loc_3471
    rw [hhx, h_loc_5318] at hsplit
    rw [h_loc_11801] at h_cont_24
    have h_le_2509 : (N : ℝ) * ∑ w ∈ T₀, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ N * ω.filtered_finite_place_log_norm_sum z :=
      mul_le_mul_of_nonneg_left h_cont_24 (Nat.cast_nonneg _)
    nlinarith

end Corollaries_1.LogCotangent_1
