import P.PolynomialLogHeightBound_M33156
import P.EffectiveFormBoundMono_M12997

noncomputable section
namespace w_arith.FieldPointFunctor.ArithmeticDegree
open AbcStatement_1 NumberField Height MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses w_arith.V.CoprimeSumHypotheses w_arith.AllDegreesForm_1
open w_arith.V.AffineRatioCover (number_field_polynomial_bound_10 arithmetic_mv_polynomial_condition_1 SeparatingFormFamily)

private theorem height_le_of_sum_bounds {m k g R : ℕ} {hp H S FS d E T : ℝ} (hd : 1 ≤ d) (hH : 0 ≤ H) (hR : 0 < R) (hm : m ≤ g)
    (hsum : hp ≤ k * H + FS + m * S + (m + 2) * d * Real.log R)
    (h_mem_2241 : FS ≤ m * ((1 / (g + 1) ^ 2 : ℝ) * H + d * E)) (hT : m * E + (m + 2) * R ≤ T) :
    hp / d ≤ m * (S / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + T := by
  have has_matrix_derivative_at_ratio : 0 < d := by linarith
  have hm' : (m : ℝ) ≤ g := by exact_mod_cast hm
  have hg : (0 : ℝ) < g + 1 := by positivity
  have h1 : (m : ℝ) * ((1 / (g + 1) ^ 2 : ℝ) * H) ≤ (1 / (g + 1) : ℝ) * H := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hH
    rw [mul_one_div, div_le_div_iff₀ (by positivity) hg, one_mul]
    nlinarith
  have exh_100 : Real.log R ≤ R := (Real.log_le_sub_one_of_pos (by exact_mod_cast hR)).trans (by linarith)
  have h2 : (m + 2 : ℝ) * d * Real.log R ≤ (m + 2) * d * R :=
    mul_le_mul_of_nonneg_left exh_100 (by positivity)
  have h3 : ((m : ℝ) * E + (m + 2) * R) * d ≤ T * d := mul_le_mul_of_nonneg_right hT has_matrix_derivative_at_ratio.le
  rw [div_le_iff₀ has_matrix_derivative_at_ratio]
  have e1 : (m * (S / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + T) * d =
      m * S + k * H + (1 / (g + 1) : ℝ) * H + T * d := by
    field_simp
    ring
  rw [e1]
  nlinarith

theorem invariant_family_arithmetic_estimate (hsum : number_field_polynomial_bound_10) (h_loc_18314 : arithmetic_mv_polynomial_condition_1) {a : ℕ} {G E : ℕ → ℕ} {C g : ℕ}
    (h_loc_18133 : exceptional_or_field_valued_lift a G) (hBC : invariant_family_placewise_coordinate_data G) (h_mem_1663 : local_height_error_bound E G) {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} {m k N : ℕ} {f : Fin N → P.K} {𝒞 : SeparatingFormFamily P m k f}
    {p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ} {s : P.K} (h_loc_16134 : admissible_multi_index P T) (h_loc_24806 : height_index_condition g P T)
    (h𝒞 : invariant_family_height_bound g 𝒞) (hps : ∀ i, s * f i = aeval P.x (p i)) (F : Type) [Field F] [NumberField F]
    {y : Fin (P.M + 1) → F} (hy : Specialises_1 P.x y) (ha : P.M + 1 ≤ a) (h_le_7478 : g ≤ G g) (h_le_5658 : G (G g) ≤ C)
    (h_loc_9028 : E g ≤ C) (analytic_geometry : 0 ≤ recursive_complexity_bound C F)
    (hC : ∀ R : ℕ, R ≤ 2 ^ G g → (m : ℝ) * recursive_complexity_bound (E g) F + (m + 2) * R ≤ recursive_complexity_bound C F) :
    Exceptional_1 C (y ∘ T) ∨
      logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤
        m * P.projective_height_1 y + (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) + recursive_complexity_bound C F := by
  classical
  have hm : m ≤ g := by have := h𝒞.1; omega
  have hme_102 := h_loc_18314 P F y
  have hh := logHeight_nonneg y
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  by_cases hf : f = 0
  ·
    refine .inr ?_
    have house_zero_2 : (fun i => aeval y (p i)) = 0 := by
      funext i
      exact hy _ (by rw [← hps i, hf, Pi.zero_apply, mul_zero])
    rw [house_zero_2, logHeight_zero, zero_div]
    have := mul_nonneg (Nat.cast_nonneg m) hme_102.2.1
    have : (0 : ℝ) ≤ (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) :=
      mul_nonneg (by positivity) (div_nonneg hh (by linarith))
    linarith
  rcases h_loc_18133 (G g) P T ha (w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses.multivariate_height_bound_1.pair_bound_mono h_le_7478 h_loc_24806) F y hy with hex | ⟨z, h_loc_12673, hzx⟩
  · exact .inl (w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses.multivariate_height_bound_1.exceptional_mono_1 h_le_5658 hex)
  have hzy : (fun b => z.val (P.x b)) = y := funext fun b => (hzx b).2
  obtain ⟨n, R, u, hn, h_le_389, h_mem_1557, hR, hu, blo_104, hb⟩ := hBC g P T m k N f 𝒞 hf h_loc_24806 h_loc_16134 h𝒞
  rcases h_mem_1663 g P T (Fin n) u h_loc_24806 h_loc_16134 (by simpa using hn) hu blo_104 F z h_loc_12673 with hex | hfr
  · refine .inl (w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses.multivariate_height_bound_1.exceptional_mono_1 h_loc_9028 ?_)
    rwa [show (fun i => z.val (P.x (T i))) = y ∘ T from funext fun i => (hzx (T i)).2] at hex
  obtain ⟨hy0, h_loc_7022, h_loc_19454, hg, local_derivative, h_arg_5162, hloc⟩ := hb F z h_loc_12673
  rw [hzy] at hg hloc
  refine .inr ?_
  have hfA : ∀ i, f i ∈ z.A := fun i => h_loc_12673 _ (h_mem_1557 i)
  have h_mem_2162 : ∀ i, aeval P.x (p i) ∈ z.A ∧ z.val (aeval P.x (p i)) = aeval y (p i) := fun i => by
    have := w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses.multivariate_height_bound_1.specialize_mv_polynomial z P.x (fun l => (hzx l).1) (p i)
    rw [hzy] at this
    exact this
  have h_loc_4251 : ∀ i j, aeval y (p i) * z.val (f j) = aeval y (p j) * z.val (f i) := fun i j => by
    have e : aeval P.x (p i) * f j = aeval P.x (p j) * f i := by rw [← hps i, ← hps j]; ring
    have := congrArg z.val e
    rwa [w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses.multivariate_height_bound_1.residue_congr_mul z (h_mem_2162 i).1 (hfA j),
      w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses.multivariate_height_bound_1.residue_congr_mul z (h_mem_2162 j).1 (hfA i), (h_mem_2162 i).2, (h_mem_2162 j).2] at this
  have hpf := w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses.multivariate_height_bound_1.log_height_le_of_proportional hy0 h_loc_4251
  have hy1 : y 0 = 1 := by
    have := hy (X 0 - 1) (by simp [P.x_zero])
    simpa [sub_eq_zero] using this
  have h_loc_2605 := hsum F (Fin n) (Fin P.n) (Fin N) (Fin (P.M + 1)) m k R (fun i => z.val (f i)) y
    (fun a => z.val (P.der_117 (u a))) (fun a i => z.val (u a i)) (AffineRatioCover.finite_place_point_condition_1 P y) local_derivative h_arg_5162
    hR hy0 (fun h => one_ne_zero (hy1.symm.trans (congrFun h 0))) h_loc_7022 h_loc_19454 (hme_102.2.2 hg) hloc
  have pairing_sub_left : ∑ l : Fin m, adelic_height (fun β => z.val (P.der_117 (u β)))
      (fun β i => z.val (u β i)) (local_derivative l) (h_arg_5162 l) ≤
        m * ((1 / (g + 1) ^ 2 : ℝ) * logHeight y + finrank ℚ F * recursive_complexity_bound (E g) F) := by
    calc _ ≤ ∑ _l : Fin m, ((1 / (g + 1) ^ 2 : ℝ) * logHeight y + finrank ℚ F * recursive_complexity_bound (E g) F) :=
          Finset.sum_le_sum fun l _ => by simpa [hzy] using hfr (local_derivative l) (h_arg_5162 l)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hme_102.1]
  exact height_le_of_sum_bounds hd hh hR hm (hpf.trans h_loc_2605) pairing_sub_left (hC R h_le_389)

end w_arith.FieldPointFunctor.ArithmeticDegree
