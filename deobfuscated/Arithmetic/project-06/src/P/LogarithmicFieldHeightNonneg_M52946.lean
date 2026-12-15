import P.FiniteIndexData_M55195
import P.OneLeMaximalWeight_M50014
import P.NumberFieldPolynomialBoundHolds_M93010

noncomputable section
namespace w_arith.AllDegreesForm_1.height_bound_with_error
open NumberField Module Height w_arith.V translated_modular_norm
open AbcStatement_1 (ht)
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion)
open w_arith.V.ArithmeticReduction (AdmissiblePolynomialFamily pos_log_eq_log_of_one_le one_le_maximal_weight abs_eq_one_of_inverse_and_max
  pos_log_eq_zero_or_ge_log_norm)

private theorem logarithmic_field_height_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ logarithmic_field_height F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  have hD' : (1 : ℝ) ≤ |(discr F : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hD
  have h1 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have h2 : 0 ≤ log_discriminant F := div_nonneg (Real.log_nonneg hD') (by positivity)
  unfold logarithmic_field_height
  positivity

private theorem finite_place_apply_integer_le_one_2 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (x : 𝓞 F) :
    w (x : F) ≤ 1 := by
  have h := FinitePlace.norm_le_one F w.maximalIdeal x
  rwa [FinitePlace.norm_embedding_eq] at h

theorem absolute_value_comparison_condition_holds : archimedean_bound_of_absolute_value_conditions := by
  intro h_arg_14732 h_arg_7869 h_loc_10724 h_loc_8230 h_loc_8485 γ Φ B _ _ s 𝓜 l D c W A hA F _ _ v a b wed_100
  classical
  have : Nonempty Φ := ⟨𝓜.normalized_coordinate_ratio 𝓜.root⟩
  have height_cons_one_le_sum : ∀ g, v g ≠ 0 := fun g h => by simpa [h] using wed_100 g
  choose fa period_pairing_add_left_1 using fun w : InfinitePlace F => Finite.exists_max fun g => w (v g)
  choose fb hfb using fun w : FinitePlace F => Finite.exists_max fun g => w (v g)
  have h_loc_2119 : ∀ w : InfinitePlace F, 1 ≤ w (v (fa w)) := fun w =>
    one_le_maximal_weight w.1 𝓜.inv v wed_100 (period_pairing_add_left_1 w)
  have h_loc_22799 : ∀ w : FinitePlace F, 1 ≤ w (v (fb w)) := fun w =>
    one_le_maximal_weight w.1 𝓜.inv v wed_100 (hfb w)
  obtain ⟨hsupp, hsum⟩ := h_arg_14732 F Φ v fa fb
  obtain ⟨n, hn⟩ : ∃ n : FinitePlace F → ℝ, n = fun w => Real.posLog (w (v (fb w))) := ⟨_, rfl⟩
  have h_loc_24556 : (Function.support n).Finite := by subst hn; exact hsupp
  have hsum' : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (v (fa w))) + ∑ᶠ w, n w ≤
      ∑ f, logHeight₁ (v f) := by subst hn; exact hsum
  have h_loc_25213 : ∀ w, n w = Real.log (w (v (fb w))) := fun w => by
    subst hn; exact pos_log_eq_log_of_one_le (h_loc_22799 w)
  have form_nonneg_of_mem : ∀ w, 0 ≤ n w := fun w => by subst hn; exact Real.posLog_nonneg
  set reduction_parameter_condition := ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (v (fa w))) with h_loc_23133
  have h_loc_21594 : 0 ≤ reduction_parameter_condition := Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  have h_loc_12523 : 0 ≤ ∑ᶠ w, n w := finsum_nonneg form_nonneg_of_mem
  set H := ∑ f, logHeight₁ (v f) with hH
  have h_le_2403 : ∑ᶠ w, n w ≤ H := by linarith
  have h_ne_zero_173 : 0 ≤ H := by linarith
  have h_loc_3032 : ∀ w : FinitePlace F, n w = 0 → ∀ g, w (v g) = 1 := by
    intro w h0 g
    have h1 : w (v (fb w)) ≤ 1 := not_lt.mp fun h => by
      have := Real.log_pos h
      rw [← h_loc_25213 w, h0] at this
      exact lt_irrefl _ this
    exact abs_eq_one_of_inverse_and_max w.1 𝓜.inv v wed_100 (hfb w) h1 g
  have h_loc_24454 : ∀ w, n w = 0 ∨ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w := fun w => by
    subst hn; exact pos_log_eq_zero_or_ge_log_norm h_arg_7869 w (height_cons_one_le_sum _)
  obtain ⟨m, S, hm0, h_arg_1345, hS, hnS, h_mem_2436⟩ := h_loc_8230 F n A hA h_loc_24556 h_loc_24454
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have h_ne_zero_861 : (0 : ℝ) < A := by linarith
  have tan_101 : ∀ w : InfinitePlace F, 0 ≤ Real.posLog (w (v (fa w))) / A := fun w =>
    div_nonneg Real.posLog_nonneg h_ne_zero_861.le
  obtain ⟨t, h_le_1525, polynomial_criterion_of_level_bounds⟩ := h_loc_8485 F (fun w => Real.posLog (w (v (fa w))) / A) tan_101
  have exc_101 : t ≠ 0 := by
    rintro rfl
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
    have h := (polynomial_criterion_of_level_bounds w).1
    simp only [map_zero, Real.log_zero, neg_zero] at h
    linarith [tan_101 w]
  have h_loc_24250 : (m : F) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hm0
  let u : Bool → Fˣ := fun j => cond j (Units.mk0 t exc_101) (Units.mk0 (m : F) h_loc_24250)
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_le_8303 : ∑ f, ht (v f) = H / finrank ℚ F := by rw [hH, Finset.sum_div]; rfl
  have hfE := logarithmic_field_height_nonneg F
  have h_loc_20960 : 0 ≤ H / finrank ℚ F := by positivity
  have h_loc_19600 : ∀ j, ht (u j : F) ≤ 3 * ∑ f, ht (v f) + 4 * logarithmic_field_height F := by
    rw [h_le_8303]
    intro j
    cases j
    · change ht ((m : 𝓞 F) : F) ≤ _
      have h1 := w_arith.V.is_adapted_family.ht_coe_le m
      have h2 : 3 * (∑ᶠ w, n w) / finrank ℚ F ≤ 3 * (H / finrank ℚ F) := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h_le_2403 (by positivity)) (by norm_num)
      linarith
    · change ht t ≤ _
      have h1 : ∑ w : InfinitePlace F, (w.mult : ℝ) * (Real.posLog (w (v (fa w))) / A) = reduction_parameter_condition / A := by
        rw [h_loc_23133, Finset.sum_div]
        exact Finset.sum_congr rfl fun w _ => by ring
      have h2 : reduction_parameter_condition / A ≤ H := (div_le_self h_loc_21594 hA1).trans (by linarith)
      have h3 : reduction_parameter_condition / A / finrank ℚ F ≤ H / finrank ℚ F := div_le_div_of_nonneg_right h2 (by positivity)
      rw [h1] at h_le_1525
      linarith
  have hinf : ∀ w : InfinitePlace F, ∃ κ : AdmissiblePolynomialFamily Φ B s, κ.BoundedAdjointLattice l c W A ∧
      (∀ i, w (κ.tower_1 𝓜 v u i) ≤ 1) ∧ Real.log (w (κ.local_exponent_sum_sub_correction 𝓜 l D v u)) ≤
        l * Real.log (w (v (𝓜.normalized_coordinate_ratio (a w)))) + (D + c + s) * Real.posLog (w (v (fa w))) +
          W * (Real.posLog (w (v (fa w))) / A + 3) := by
    intro w
    obtain ⟨hlo, hhi⟩ := polynomial_criterion_of_level_bounds w
    have h_lt_269 : 0 < w t := w.1.pos exc_101
    have hlt : w ((u true : Fˣ) : F) < 1 := by
      change w t < 1
      exact (Real.log_neg_iff h_lt_269).1 (by linarith [tan_101 w])
    have hp : Real.posLog (w (v (fa w))) = Real.log (w (v (fa w))) := pos_log_eq_log_of_one_le (h_loc_2119 w)
    have hA' : Real.log (w.1 (v (fa w))) ≤ A * -Real.log (w.1 ((u true : Fˣ) : F)) := by
      change Real.log (w (v (fa w))) ≤ A * -Real.log (w t)
      rw [← hp]
      calc Real.posLog (w (v (fa w))) = A * (Real.posLog (w (v (fa w))) / A) := (mul_div_cancel₀ _ h_ne_zero_861.ne').symm
        _ ≤ A * -Real.log (w t) := mul_le_mul_of_nonneg_left (by linarith) h_ne_zero_861.le
    obtain ⟨κ, hadm, h_le_893, hg⟩ :=
      (h_loc_10724 γ Φ B s 𝓜 l D c W A F w.1 v u (a w) (fa w) true wed_100 (period_pairing_add_left_1 w) hlt.le).1 hlt hA'
    refine ⟨κ, hadm, h_le_893, ?_⟩
    have hg' : Real.log (w (κ.local_exponent_sum_sub_correction 𝓜 l D v u)) ≤ l * Real.log (w (v (𝓜.normalized_coordinate_ratio (a w)))) +
        D * Real.log (w (v (fa w))) + W * -Real.log (w t) := hg
    rw [← hp] at hg'
    have h1 := mul_nonneg (by positivity : (0 : ℝ) ≤ c + s) (Real.posLog_nonneg (x := w (v (fa w))))
    have h2 := mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg W : (0 : ℝ) ≤ W)
    linarith
  obtain ⟨residue_parameter_endomorphism, htS⟩ : ∃ residue_parameter_endomorphism : FinitePlace F → ℝ, ∀ w, residue_parameter_endomorphism w = if w ∈ S then -Real.log (w (m : F)) else 0 :=
    ⟨_, fun _ => rfl⟩
  have hfin : ∀ w : FinitePlace F, ∃ κ : AdmissiblePolynomialFamily Φ B s, κ.BoundedAdjointLattice l c W A ∧
      (∀ i, w (κ.tower_1 𝓜 v u i) ≤ 1) ∧
      (∀ r : ℝ, 0 ≤ r →
        ((∃ i, w (v (𝓜.fr (b w) i)) ≠ 1) → r = Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) →
        l * (Real.log (w ((v (𝓜.normalized_coordinate_ratio (b w)))⁻¹)) - r) - (D + c + s) * n w - W * residue_parameter_endomorphism w ≤
          -Real.log (w (κ.local_exponent_sum_sub_correction 𝓜 l D v u))) ∧
      (w ∉ S → n w = 0 → Real.log (w (κ.local_exponent_sum_sub_correction 𝓜 l D v u)) = 0) := by
    intro w
    obtain ⟨hN2, com_102⟩ := h_arg_7869 F w
    have hN1 : (1 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast (by omega : 1 < Ideal.absNorm w.maximalIdeal.asIdeal)
    have hm1 : w ((u false : Fˣ) : F) ≤ 1 := finite_place_apply_integer_le_one_2 w m
    have h_loc_20707 : Real.log (w ((v (𝓜.normalized_coordinate_ratio (b w)))⁻¹)) = -Real.log (w (v (𝓜.normalized_coordinate_ratio (b w)))) := by
      rw [map_inv₀, Real.log_inv]
    have hcs := mul_nonneg (by positivity : (0 : ℝ) ≤ c + s) (form_nonneg_of_mem w)
    by_cases h_loc_23872 : w ∈ S
    · obtain ⟨hlt, hnA⟩ := hS w h_loc_23872
      have hA' : Real.log (w.1 (v (fb w))) ≤ A * -Real.log (w.1 ((u false : Fˣ) : F)) := by
        change Real.log (w (v (fb w))) ≤ A * -Real.log (w (m : F))
        rw [← h_loc_25213 w]; exact hnA
      obtain ⟨κ, hadm, h_le_893, hg⟩ :=
        (h_loc_10724 γ Φ B s 𝓜 l D c W A F w.1 v u (b w) (fb w) false wed_100 (hfb w) hm1).1 hlt hA'
      refine ⟨κ, hadm, h_le_893, fun r hr0 _ => ?_, fun h _ => absurd h_loc_23872 h⟩
      have hg' : Real.log (w (κ.local_exponent_sum_sub_correction 𝓜 l D v u)) ≤ l * Real.log (w (v (𝓜.normalized_coordinate_ratio (b w)))) +
          D * Real.log (w (v (fb w))) + W * -Real.log (w (m : F)) := hg
      rw [← h_loc_25213 w] at hg'
      rw [htS w, if_pos h_loc_23872, h_loc_20707]
      have := mul_nonneg (Nat.cast_nonneg l : (0 : ℝ) ≤ l) hr0
      linarith
    · by_cases hunit : ∀ i, w (v (𝓜.fr (b w) i)) = 1
      · obtain ⟨κ, hadm, h_le_893, hg⟩ :=
          (h_loc_10724 γ Φ B s 𝓜 l D c W A F w.1 v u (b w) (fb w) false wed_100 (hfb w) hm1).2.1 hunit
        have hg' : Real.log (w (κ.local_exponent_sum_sub_correction 𝓜 l D v u)) = l * Real.log (w (v (𝓜.normalized_coordinate_ratio (b w)))) +
            D * Real.log (w (v (fb w))) := hg
        refine ⟨κ, hadm, h_le_893, fun r hr0 _ => ?_, fun _ h0 => ?_⟩
        · rw [← h_loc_25213 w] at hg'
          rw [htS w, if_neg h_loc_23872, h_loc_20707]
          have := mul_nonneg (Nat.cast_nonneg l : (0 : ℝ) ≤ l) hr0
          linarith
        · have hu := h_loc_3032 w h0
          simp [hg', hu]
      · push Not at hunit
        have hn' : n w ≠ 0 := fun h0 => by
          obtain ⟨i, hi⟩ := hunit
          exact hi (h_loc_3032 w h0 _)
        obtain ⟨hu, hnA⟩ := (hnS w h_loc_23872).resolve_left hn'
        have hlt : w ((u false : Fˣ) : F) < 1 := by
          change w (m : F) < 1
          rw [hu]; exact inv_lt_one_of_one_lt₀ hN1
        have h_loc_5751 : -Real.log (w (m : F)) = Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
          rw [hu, Real.log_inv, neg_neg]
        have hA' : Real.log (w.1 (v (fb w))) ≤ A * -Real.log (w.1 ((u false : Fˣ) : F)) := by
          change Real.log (w (v (fb w))) ≤ A * -Real.log (w (m : F))
          rw [← h_loc_25213 w, h_loc_5751]; exact hnA
        have ten_101 : ∀ i, ∃ e : ℤ, w.1 (v (𝓜.fr (b w) i)) = w.1 ((u false : Fˣ) : F) ^ e := fun i => by
          obtain ⟨e, he⟩ := com_102 _ (height_cons_one_le_sum (𝓜.fr (b w) i))
          exact ⟨e, by change w (v (𝓜.fr (b w) i)) = w (m : F) ^ e; rw [he, hu, inv_zpow']⟩
        obtain ⟨κ, hadm, h_le_893, hg⟩ :=
          (h_loc_10724 γ Φ B s 𝓜 l D c W A F w.1 v u (b w) (fb w) false wed_100 (hfb w) hm1).2.2 hlt hA' ten_101
        refine ⟨κ, hadm, h_le_893, fun r _ hr => ?_, fun _ h0 => absurd h0 hn'⟩
        have hg' : Real.log (w (κ.local_exponent_sum_sub_correction 𝓜 l D v u)) ≤ l * (Real.log (w (v (𝓜.normalized_coordinate_ratio (b w)))) +
            -Real.log (w (m : F))) + (D + c + s) * Real.log (w (v (fb w))) := hg
        rw [← h_loc_25213 w, h_loc_5751] at hg'
        rw [htS w, if_neg h_loc_23872, h_loc_20707, hr hunit]
        linarith
  choose a' ha' using hinf
  choose b' hb' using hfin
  refine ⟨u, a', b', h_loc_19600, fun w => ⟨(ha' w).1, (ha' w).2.1⟩, fun w => ⟨(hb' w).1, (hb' w).2.1⟩, ?_⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset (FinitePlace F), T = h_loc_24556.toFinset ∪ S := ⟨_, rfl⟩
  have hoff : ∀ w, w ∉ T → w ∉ S ∧ n w = 0 := by
    intro w hw
    rw [hT, Finset.mem_union, Set.Finite.mem_toFinset, Function.mem_support, not_or, not_not] at hw
    exact ⟨hw.2, hw.1⟩
  have hST : S ⊆ T := hT ▸ Finset.subset_union_right
  have key : ∀ f : FinitePlace F → ℝ, (∀ w, w ∉ T → f w = 0) → ∑ᶠ w, f w = ∑ w ∈ T, f w :=
    fun f hf => finsum_eq_sum_of_support_subset f fun w hw => by
      by_contra h
      exact hw (hf w h)
  unfold adelic_height place_selection_height
  rw [key _ (fun w hw => ?_), key _ (fun w hw => ?_)]
  all_goals try (obtain ⟨h1, h0⟩ := hoff w hw; beta_reduce; first
    | exact (hb' w).2.2.2 h1 h0
    | (have hu := h_loc_3032 w h0
       rw [if_neg (fun ⟨i, hi⟩ => hi (hu _)), map_inv₀, hu, inv_one, Real.log_one, sub_zero]))
  have hd : (finrank ℚ F : ℝ) = ∑ x : InfinitePlace F, (x.mult : ℝ) := by
    rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ x : InfinitePlace F, (x.mult : ℝ) * Real.log (x ((a' x).local_exponent_sum_sub_correction 𝓜 l D v u)) ≤
      -(l * ((x.mult : ℝ) * Real.log (x ((v (𝓜.normalized_coordinate_ratio (a x)))⁻¹)))) +
        (D + c + s) * ((x.mult : ℝ) * Real.posLog (x (v (fa x)))) +
        W * ((x.mult : ℝ) * Real.posLog (x (v (fa x))) / A + 3 * x.mult) := by
    intro x
    have h1 := mul_le_mul_of_nonneg_left (ha' x).2.2 (Nat.cast_nonneg x.mult : (0 : ℝ) ≤ x.mult)
    rw [map_inv₀, Real.log_inv, mul_div_assoc]
    linarith
  have hI := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => exists_ad_nilpotent_eigenvector_of_row_pairings x
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.sum_div, ← hd,
    ← h_loc_23133] at hI
  have hF : ∑ w ∈ T, Real.log (w ((b' w).local_exponent_sum_sub_correction 𝓜 l D v u)) ≤
      -(l * ∑ w ∈ T, (Real.log (w ((v (𝓜.normalized_coordinate_ratio (b w)))⁻¹)) -
        @ite ℝ (∃ i, w (v (𝓜.fr (b w) i)) ≠ 1) (Classical.propDecidable _)
          (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0)) +
      (D + c + s) * ∑ w ∈ T, n w + W * ∑ w ∈ T, residue_parameter_endomorphism w := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have hr0 : (0 : ℝ) ≤ @ite ℝ (∃ i, w (v (𝓜.fr (b w) i)) ≠ 1) (Classical.propDecidable _)
        (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0 := by
      split_ifs
      · exact Real.log_natCast_nonneg _
      · exact le_rfl
    have := (hb' w).2.2.1 _ hr0 fun h => if_pos h
    linarith
  have h_le_4595 : ∑ᶠ w, n w = ∑ w ∈ T, n w := key n fun w hw => (hoff w hw).2
  have htT : ∑ w ∈ T, residue_parameter_endomorphism w = ∑ w ∈ S, -Real.log (w (m : F)) := by
    rw [← Finset.sum_subset hST fun w _ hw => by rw [htS w, if_neg hw]]
    exact Finset.sum_congr rfl fun w hw => by rw [htS w, if_pos hw]
  have h_ne_zero_699 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have h_loc_6768 : (0 : ℝ) ≤ D + c + s := by positivity
  have h_loc_18716 : reduction_parameter_condition / A + ∑ w ∈ T, residue_parameter_endomorphism w ≤ 3 * H / A := by
    rw [htT]
    have h1 : reduction_parameter_condition / A + 2 * (∑ᶠ w, n w) / A = (reduction_parameter_condition + 2 * ∑ᶠ w, n w) / A := by ring
    have h2 : (reduction_parameter_condition + 2 * ∑ᶠ w, n w) / A ≤ 3 * H / A := div_le_div_of_nonneg_right (by linarith) h_ne_zero_861.le
    linarith
  have hW := mul_le_mul_of_nonneg_left h_loc_18716 h_ne_zero_699
  have h_loc_19178 : (D + c + s) * (reduction_parameter_condition + ∑ w ∈ T, n w) ≤ (D + c + s) * H :=
    mul_le_mul_of_nonneg_left (by linarith) h_loc_6768
  linarith

end w_arith.AllDegreesForm_1.height_bound_with_error
