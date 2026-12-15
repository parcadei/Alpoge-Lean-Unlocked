import P.EquivariantRadialContraction_M76444

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.RingExpr

open Filter Module IntermediateFieldIndependence_2 IntermediateField DynamicalSetting_1
open scoped Classical Pointwise

namespace FiniteFieldSubsets

theorem addition_formula_derivatives {m n : ℕ} {ε x y h c : ℝ} (hε : 0 < ε) (hm : 1 < ε * m) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hh : 0 ≤ h) (combine_arithmetic_bounds : ((m * n + 1 : ℕ) : ℝ) * x ≤ ((m * n : ℕ) : ℝ) * y + n * h + c) :
    x - y ≤ ε * h + |c| := by
  have hc := le_abs_self c
  have hc0 := abs_nonneg c
  have h_loc_7603 := mul_nonneg hε.le hh
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at combine_arithmetic_bounds
    linarith
  · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hm' : (1 : ℝ) ≤ m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0
        simp at hm
        linarith
      · exact_mod_cast h0
    push_cast at combine_arithmetic_bounds
    have hN : (1 : ℝ) ≤ m * n := by nlinarith
    have h1 : 0 ≤ n * h * (ε * m - 1) := mul_nonneg (mul_nonneg (by linarith) hh) (by linarith)
    have h2 : 0 ≤ (m * n - 1) * |c| := mul_nonneg (by linarith) hc0
    have h3 : (m * n : ℝ) * (x - y) ≤ (m * n) * (ε * h + |c|) := by nlinarith
    exact le_of_mul_le_mul_left h3 (by linarith)

variable {I : Type} {U : Filter I} {K : Type} [Field K] {φ : I → K → base_field}

theorem eventual_height_comparison (hH : ∀ S T : Finset K, (∃ s ∈ S, s ≠ 0) → (∃ s ∈ T, s ≠ 0) →
      (∀ᶠ i in U, 0 ≤ power_series_lift_of_generators (φ i) S ∧ power_series_lift_of_generators (φ i) (S * T) = power_series_lift_of_generators (φ i) S + power_series_lift_of_generators (φ i) T) ∧
      (BoundedArithmeticTheta S T → ∃ C, ∀ᶠ i in U, power_series_lift_of_generators (φ i) S ≤ power_series_lift_of_generators (φ i) T + C))
    (h1 : ∀ f i, power_series_lift_of_generators (φ i) {f} = 0) (R : Finset K) {r : K} (hr : r ∈ R) (hr0 : r ≠ 0) :
    ∀ k : ℕ, ∀ᶠ i in U, power_series_lift_of_generators (φ i) (R ^ k) = k * power_series_lift_of_generators (φ i) R := by
  intro k
  induction k with
  | zero => exact Eventually.of_forall fun i => by rw [pow_zero, ← Finset.singleton_one, h1]; simp
  | succ k ih =>
    filter_upwards [ih, (hH (R ^ k) R ⟨r ^ k, Finset.pow_mem_pow hr, pow_ne_zero _ hr0⟩ ⟨r, hr, hr0⟩).1]
      with i hi hi'
    rw [pow_succ, hi'.2, hi]
    push_cast
    ring

end FiniteFieldSubsets

open FiniteFieldSubsets in
theorem polynomial_core_property : index_block_hypothesis := by
  intro hA hH hM h_loc_3106 h_mem_1889 I U K _ _ _ φ κ _ a hφ halg A f hf h_loc_21451 ε hε
  obtain ⟨S, T, hSA, h_mem_380, ⟨s0, h_le_159, hs0⟩, ⟨t0, h_arg_944, exc_101⟩, hfe⟩ := hf
  have hSn : ∃ s ∈ S, s ≠ 0 := ⟨s0, h_le_159, hs0⟩
  have h_loc_13634 : ∃ s ∈ T, s ≠ 0 := ⟨t0, h_arg_944, exc_101⟩
  have h_loc_24424 : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t →
      ∀ i : K →+* Ω, mul_volume_ball_le_lintegral_of_circle_average (fun b : AbsoluteValueExtensionPoint L t => Real.log (supported_on.ana_100 ⟨Ω, i, measure_estimate_of_continuous_graph b.1⟩ T)) ≤
        mul_volume_ball_le_lintegral_of_circle_average fun b : AbsoluteValueExtensionPoint L t => Real.log (supported_on.ana_100 ⟨Ω, i, measure_estimate_of_continuous_graph b.1⟩ S) := by
    intro L Ω _ _ _ t ht i
    have h0 := h_loc_21451 L Ω t ht i
    have heq : (fun b : AbsoluteValueExtensionPoint L t => f ⟨Ω, i, measure_estimate_of_continuous_graph b.1⟩) = fun b =>
        Real.log (supported_on.ana_100 ⟨Ω, i, measure_estimate_of_continuous_graph b.1⟩ S) - Real.log (supported_on.ana_100 ⟨Ω, i, measure_estimate_of_continuous_graph b.1⟩ T) :=
      funext fun b => holds_of_eventually_generic i hfe (measure_estimate_of_continuous_graph b.1)
    rw [heq] at h0
    have h_mem_2445 := ((hM K L Ω t ht i).2 S s0 h_le_159 hs0).1
    have hTs := ((hM K L Ω t ht i).2 T t0 h_arg_944 exc_101).1
    have scaled_det_eq_of_mem_span := hA.mean L Ω t ht
    have hsub := scaled_det_eq_of_mem_span.map₂ (fun x y => x - y) _ _ (by simp) h_mem_2445 hTs
    have log_height_add_le_of_finrank_le := scaled_det_eq_of_mem_span.valuation_extension_condition_77.add _ _ hsub hTs
    have e2 : ((fun b : AbsoluteValueExtensionPoint L t => Real.log (supported_on.ana_100 ⟨Ω, i, measure_estimate_of_continuous_graph b.1⟩ S) -
        Real.log (supported_on.ana_100 ⟨Ω, i, measure_estimate_of_continuous_graph b.1⟩ T)) + fun b : AbsoluteValueExtensionPoint L t => Real.log (supported_on.ana_100 ⟨Ω, i, measure_estimate_of_continuous_graph b.1⟩ T)) =
        fun b : AbsoluteValueExtensionPoint L t => Real.log (supported_on.ana_100 ⟨Ω, i, measure_estimate_of_continuous_graph b.1⟩ S) := by
      funext b
      simp
    rw [e2] at log_height_add_le_of_finrank_le
    linarith
  have : Fintype κ := Fintype.ofFinite κ
  set H : Finset K := insert 1 (Finset.univ.image a) with h_arg_11003
  have h_loc_9798 : (1 : K) ∈ H := Finset.mem_insert_self _ _
  have hadj : adjoin ℚ (H : Set K) = adjoin ℚ (Set.range a) := by
    apply le_antisymm
    · rw [adjoin_le_iff]
      intro x hx
      rw [h_arg_11003, Finset.coe_insert, Set.mem_insert_iff] at hx
      rcases hx with rfl | hx
      · exact one_mem _
      · simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ] at hx
        exact subset_adjoin _ _ hx
    · rw [adjoin_le_iff]
      rintro x ⟨j, rfl⟩
      exact subset_adjoin _ _ (by simp [h_arg_11003])
  have h_loc_16612 : Algebra.IsAlgebraic (adjoin ℚ (H : Set K)) K := by
    rw [hadj]
    exact halg
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have h_loc_14761 : 1 < ε * m := by
    rw [div_lt_iff₀ hε] at hm
    linarith
  obtain ⟨g, n, hg, hdom⟩ := h_loc_3106 K S T H m h_loc_9798 hSn h_loc_13634 h_loc_16612 h_loc_24424
  obtain ⟨hle_101, hle_122, h_le_447⟩ := hH I U K φ κ a hφ halg
  have h_loc_22134 : ∃ s ∈ {g} * T ^ (m * n + 1), s ≠ 0 :=
    ⟨g * t0 ^ (m * n + 1), Finset.mul_mem_mul (Finset.mem_singleton_self g) (Finset.pow_mem_pow h_arg_944),
      mul_ne_zero hg (pow_ne_zero _ exc_101)⟩
  have h_loc_13118 : ∃ s ∈ S ^ (m * n) * H ^ n, s ≠ 0 :=
    ⟨s0 ^ (m * n) * 1 ^ n, Finset.mul_mem_mul (Finset.pow_mem_pow h_le_159) (Finset.pow_mem_pow h_loc_9798),
      by simp [hs0]⟩
  have h_le_6175 : ∃ s ∈ H, s ≠ 0 := ⟨1, h_loc_9798, one_ne_zero⟩
  have hgn : ∃ s ∈ ({g} : Finset K), s ≠ 0 := ⟨g, Finset.mem_singleton_self g, hg⟩
  have h_mem_1963 : ∀ (R : Finset K) (r : K), r ∈ R → r ≠ 0 → ∀ k : ℕ, ∃ s ∈ R ^ k, s ≠ 0 :=
    fun R r hr hr0 k => ⟨r ^ k, Finset.pow_mem_pow hr, pow_ne_zero _ hr0⟩
  obtain ⟨C', hC'⟩ := (hle_101 _ _ h_loc_22134 h_loc_13118).2 hdom
  have residue_coordinate_1 := (hle_101 {g} (T ^ (m * n + 1)) hgn (h_mem_1963 T t0 h_arg_944 exc_101 _)).1
  have split_variable_equiv := (hle_101 (S ^ (m * n)) (H ^ n) (h_mem_1963 S s0 h_le_159 hs0 _) (h_mem_1963 H 1 h_loc_9798 one_ne_zero _)).1
  have matrix_tuple_value := eventual_height_comparison hle_101 hle_122 T h_arg_944 exc_101 (m * n + 1)
  have pS := eventual_height_comparison hle_101 hle_122 S h_le_159 hs0 (m * n)
  have h_loc_20596 := eventual_height_comparison hle_101 hle_122 H h_loc_9798 one_ne_zero n
  have scale_cutoff_1 := (hle_101 S T hSn h_loc_13634).1
  have coordinate_not_mem := (hle_101 T S h_loc_13634 hSn).1
  have exponential_growth_index := (hle_101 H S h_le_6175 hSn).1
  have scaled_pairing_coeff_square_bound := h_le_447 κ a
  have tot := h_mem_1889 I U K φ κ a hφ halg S T hSn h_loc_13634 f hfe
  refine ⟨|C'|, S ∪ T, ?_, ?_⟩
  · rw [Finset.coe_union]
    exact Set.union_subset hSA h_mem_380
  filter_upwards [hC', residue_coordinate_1, split_variable_equiv, matrix_tuple_value, pS, h_loc_20596, scale_cutoff_1, coordinate_not_mem, exponential_growth_index, scaled_pairing_coeff_square_bound, tot] with
    i hC h_arg_4143 h_arg_5967 h_arg_296 h_arg_3134 h_arg_8378 h_arg_3488 h_arg_6770 h_arg_6224 h_arg_12821 h_arg_12224
  intro E _ _ _ T' combine_arithmetic_bounds
  obtain ⟨hsupp, h_le_3987⟩ := h_arg_12224 E T' combine_arithmetic_bounds
  refine ⟨hsupp, ?_⟩
  rw [h_le_3987]
  have h_le_115 : ((m * n + 1 : ℕ) : ℝ) * power_series_lift_of_generators (φ i) T ≤ ((m * n : ℕ) : ℝ) * power_series_lift_of_generators (φ i) S +
      n * power_series_lift_of_generators (φ i) H + C' := by
    rw [h_arg_4143.2, h_arg_5967.2, h_arg_296, h_arg_3134, h_arg_8378, hle_122] at hC
    linarith
  have hk := addition_formula_derivatives hε h_loc_14761 h_arg_6770.1 h_arg_3488.1 h_arg_6224.1 h_le_115
  have h_loc_10365 : power_series_lift_of_generators (φ i) H = ht fun j => φ i (a j) := h_arg_12821
  rw [h_loc_10365] at hk
  have hd : (0 : ℝ) ≤ finrank ℚ E := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left hk hd
  linarith

end w_arith.ValuedFieldExtensions_5.RingExpr
