module
public import P.AuxiliaryRelationPolynomial_M00268
import P.AbsIntCastLe_M97729

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial NumberField Height Module PolynomialHeight_1

private def core_degree_bound (N r : ℕ) : ℕ := 2 * N + r + 1

private def scaled_square_add_twice_core_degree_bound (N p r : ℕ) : ℕ := p * (N * N + 2 * core_degree_bound N r)

private def ternary_function_degree_bound (N p r : ℕ) : ℕ := (1 + N) * scaled_square_add_twice_core_degree_bound N p r + N

private def number_field_extension_degree_bound (N p r : ℕ) : ℕ := N * (N + 1) ^ (2 * N) + N * (2 * N * ternary_function_degree_bound N p r)

private def integral_size_bound_2 (N p r : ℕ) : ℕ := p * (N * number_field_extension_degree_bound N p r + 2 * core_degree_bound N r)

private def integral_degree_bound_5 (N p b r : ℕ) : ℕ :=
  b * (N * (integral_size_bound_2 N p r + number_field_extension_degree_bound N p r) + 2 * core_degree_bound N r)

private def combined_extension_degree_bound_1 (N m p b r : ℕ) : ℕ :=
  m * (0 + 2 * core_degree_bound N r) + scaled_square_add_twice_core_degree_bound N p r + ternary_function_degree_bound N p r + integral_size_bound_2 N p r +
    integral_degree_bound_5 N p b r

section Computability

variable {α : Type} [Primcodable α] {f g : α → ℕ}

private lemma computable_pointwise_add_1 (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private lemma computable_mul (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private lemma computable_pow (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg

variable {N m p b r : α → ℕ}

private lemma computable_core_degree_bound_3 (hN : Computable N) (hr : Computable r) :
    Computable fun a => core_degree_bound (N a) (r a) := by
  unfold core_degree_bound
  exact computable_pointwise_add_1 (computable_pointwise_add_1 (computable_mul (Computable.const 2) hN) hr)
    (Computable.const 1)

private lemma computable_integral_parameter (hN : Computable N) (hp : Computable p) (hr : Computable r) :
    Computable fun a => scaled_square_add_twice_core_degree_bound (N a) (p a) (r a) := by
  unfold scaled_square_add_twice_core_degree_bound
  exact computable_mul hp (computable_pointwise_add_1 (computable_mul hN hN)
    (computable_mul (Computable.const 2) (computable_core_degree_bound_3 hN hr)))

private lemma computable_recursive_degree_bound_2 (hN : Computable N) (hp : Computable p) (hr : Computable r) :
    Computable fun a => ternary_function_degree_bound (N a) (p a) (r a) := by
  unfold ternary_function_degree_bound
  exact computable_pointwise_add_1 (computable_mul (computable_pointwise_add_1 (Computable.const 1) hN)
    (computable_integral_parameter hN hp hr)) hN

private lemma computable_integral_bound_3 (hN : Computable N) (hp : Computable p) (hr : Computable r) :
    Computable fun a => number_field_extension_degree_bound (N a) (p a) (r a) := by
  unfold number_field_extension_degree_bound
  exact computable_pointwise_add_1 (computable_mul hN (computable_pow
    (computable_pointwise_add_1 hN (Computable.const 1)) (computable_mul (Computable.const 2) hN)))
    (computable_mul hN (computable_mul (computable_mul (Computable.const 2) hN)
      (computable_recursive_degree_bound_2 hN hp hr)))

private lemma computable_integral_index (hN : Computable N) (hp : Computable p)
    (hr : Computable r) : Computable fun a => integral_size_bound_2 (N a) (p a) (r a) := by
  unfold integral_size_bound_2
  exact computable_mul hp (computable_pointwise_add_1
    (computable_mul hN (computable_integral_bound_3 hN hp hr))
    (computable_mul (Computable.const 2) (computable_core_degree_bound_3 hN hr)))

private lemma computable_integral_degree_bound (hN : Computable N) (hp : Computable p) (hb : Computable b)
    (hr : Computable r) : Computable fun a => integral_degree_bound_5 (N a) (p a) (b a) (r a) := by
  unfold integral_degree_bound_5
  exact computable_mul hb (computable_pointwise_add_1 (computable_mul hN (computable_pointwise_add_1
    (computable_integral_index hN hp hr) (computable_integral_bound_3 hN hp hr)))
    (computable_mul (Computable.const 2) (computable_core_degree_bound_3 hN hr)))

private lemma computable_integral_parameter_2 (hN : Computable N) (hm : Computable m)
    (hp : Computable p) (hb : Computable b) (hr : Computable r) :
    Computable fun a => combined_extension_degree_bound_1 (N a) (m a) (p a) (b a) (r a) := by
  unfold combined_extension_degree_bound_1
  exact computable_pointwise_add_1 (computable_pointwise_add_1 (computable_pointwise_add_1 (computable_pointwise_add_1
    (computable_mul hm (computable_pointwise_add_1 (Computable.const 0)
      (computable_mul (Computable.const 2) (computable_core_degree_bound_3 hN hr))))
    (computable_integral_parameter hN hp hr)) (computable_recursive_degree_bound_2 hN hp hr))
    (computable_integral_index hN hp hr)) (computable_integral_degree_bound hN hp hb hr)

end Computability

private lemma cone_bound_of_integral_solution {c₀ ComplexMatrixIdentities FP ComplexMatrixHypotheses FS BoundedIntegralSolution : ℕ → ℕ}
    (h_arg_12521 : relative_arithmetic_growth c₀ ComplexMatrixIdentities) (h_arg_8129 : nat_endofunction_condition FP)
    (h_arg_10175 : uniform_arithmetic_growth_1 ComplexMatrixHypotheses) (h_arg_7332 : nat_endofunction_growth_condition FS)
    (h_arg_366 : uniform_ideal_growth BoundedIntegralSolution) {𝒞 : Cone} {N g d K C₀ : ℕ} (a₀ : 𝒞.θ) (α : 𝒞.A)
    (hsize : 𝒞.jacobian_level_condition N) (hg : g ≤ N) (hd : d ≤ N) (hK : K ≤ N) (hC₀ : C₀ ≤ N)
    {E h_loc_14391 SubspaceDivisorData val_166 ExtendedAuxiliaryPolynomialBounds BoundedProjectionData CA C : ℝ} (hE : E = 2 * N + BoundedIntegralSolution N + 1)
    (h_loc_1433 : h_loc_14391 = |(ComplexMatrixIdentities N : ℝ)| * (0 + 2 * E)) (h_le_1259 : SubspaceDivisorData = |(FP N : ℝ)| * (N * N + 2 * E))
    (h_loc_5678 : val_166 = (1 + N) * SubspaceDivisorData + N)
    (h_loc_13343 : ExtendedAuxiliaryPolynomialBounds = ((N * (N + 1) ^ (2 * N) : ℕ) : ℝ) + N * (2 * N * val_166))
    (hCs : BoundedProjectionData = |(FP N : ℝ)| * (N * ExtendedAuxiliaryPolynomialBounds + 2 * E))
    (hCA : CA = |(ComplexMatrixHypotheses N : ℝ)| * (N * (BoundedProjectionData + ExtendedAuxiliaryPolynomialBounds) + 2 * E)) (hC : h_loc_14391 + SubspaceDivisorData + val_166 + BoundedProjectionData + CA ≤ C) :
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D : WeightedCoefficientTable 𝒞 L L') (n : ℤ) (S : Finset ℕ),
      𝒞.cone_height_condition d K a₀ α t y → D.parameter_pair_specialization_condition g t y → D.coordinate_height_condition C₀ t y →
      (∀ v, logHeight ![(1 : L'), D.exi_109 t y v] / finrank ℚ L' ≤ C₀ * (number_field_family_height t + 1)) →
      (∀ q ∈ S, q.Prime) → D.uniform_mordell_bound_1 S n t y →
      ∑ q ∈ S, Real.log q ≤ C₀ * (number_field_family_height t + 1) →
      ∃ bounded_power_series_subring : WeightedCoefficientTable 𝒞 L L', bounded_power_series_subring.parameter_pair_specialization_condition g t y ∧ bounded_power_series_subring.specialization_index_and_degree_conditions S (c₀ N) t y ∧
        logHeight ![(1 : L'), bounded_power_series_subring.extension_field] / finrank ℚ L' ≤ C * (number_field_family_height t + 1) ∧
        logHeight ![(1 : L), bounded_power_series_subring.exists_rational_intertwiner_of_weight_vanishing] / finrank ℚ L ≤ C * (number_field_family_height t + 1) ∧
        logHeight ![(1 : L), bounded_power_series_subring.s / D.s] / finrank ℚ L ≤ C * (number_field_family_height t + 1) ∧
        (∀ v, logHeight ![(1 : L'), bounded_power_series_subring.exi_109 t y v] / finrank ℚ L' ≤ C * (number_field_family_height t + 1)) ∧
        logHeight ![(1 : L'), bounded_power_series_subring.G] / finrank ℚ L' ≤ C * (number_field_family_height t + 1) ∧
        ∀ f, logHeight ![(1 : L'), bounded_power_series_subring.A f] / finrank ℚ L' ≤ C * (number_field_family_height t + 1) := by
  have h_loc_23854 := (h_arg_12521 N d hd).2
  have hD := h_arg_366 𝒞 N d hsize hd
  have h_loc_3728 := h_arg_7332 𝒞 N hsize
  obtain ⟨-, -, -, -, -, -, h_le_4186, h_irred_9, h_lt_355, -, h_arg_3129, -, h_loc_14161, -, -⟩ := hsize
  have h_loc_736 := h_arg_8129 N d 𝒞.θ hd h_le_4186
  have h_loc_23987 := h_arg_8129 N d 𝒞.Φ hd h_lt_355
  have hB := h_arg_10175 N d g 𝒞.Φ hd hg h_lt_355
  have lie_103 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h_le_1955 : (C₀ : ℝ) ≤ N := by exact_mod_cast hC₀
  have h_loc_7097 : (0 : ℝ) ≤ C₀ := Nat.cast_nonneg C₀
  have h_loc_11596 : (Fintype.card 𝒞.θ : ℝ) ≤ N := by exact_mod_cast h_le_4186
  have h_loc_15129 : (Fintype.card 𝒞.Φ : ℝ) ≤ N := by exact_mod_cast h_lt_355
  have h_le_8635 : Fintype.card (𝒞.θ ⊕ 𝒞.η) ≤ 2 * N := by rw [Fintype.card_sum]; omega
  have h_mem_2323 : (Fintype.card (𝒞.θ ⊕ 𝒞.η) : ℝ) ≤ 2 * N := by exact_mod_cast h_le_8635
  have h_loc_1940 : 0 ≤ E := by rw [hE]; positivity
  have h_le_217 : 0 ≤ h_loc_14391 := by rw [h_loc_1433]; exact mul_nonneg (abs_nonneg _) (by linarith)
  have h_le_3627 : 0 ≤ SubspaceDivisorData := by
    rw [h_le_1259]; exact mul_nonneg (abs_nonneg _) (add_nonneg (mul_nonneg lie_103 lie_103) (by linarith))
  have h_le_2314 : 0 ≤ val_166 := by rw [h_loc_5678]; exact add_nonneg (mul_nonneg (by linarith) h_le_3627) lie_103
  have h_loc_15257 : (0 : ℝ) ≤ ((N * (N + 1) ^ (2 * N) : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_le_7265 : 0 ≤ ExtendedAuxiliaryPolynomialBounds := by
    rw [h_loc_13343]; exact add_nonneg h_loc_15257 (mul_nonneg lie_103 (mul_nonneg (by linarith) h_le_2314))
  have h_le_5865 : 0 ≤ BoundedProjectionData := by
    rw [hCs]; exact mul_nonneg (abs_nonneg _) (add_nonneg (mul_nonneg lie_103 h_le_7265) (by linarith))
  have h_le_8277 : 0 ≤ CA := by
    rw [hCA]
    exact mul_nonneg (abs_nonneg _)
      (add_nonneg (mul_nonneg lie_103 (add_nonneg h_le_5865 h_le_7265)) (by linarith))
  have h_loc_3842 : (K : ℝ) + |(BoundedIntegralSolution N : ℝ)| ≤ E := by
    have hKN : (K : ℝ) ≤ N := by exact_mod_cast hK
    rw [abs_of_nonneg (Nat.cast_nonneg _), hE]
    linarith
  have h_loc_9028 : (C₀ : ℝ) + 1 ≤ E := by
    rw [hE]
    linarith [(Nat.cast_nonneg (BoundedIntegralSolution N) : (0 : ℝ) ≤ BoundedIntegralSolution N)]
  intro L L' _ _ _ _ _ t y D n S hlo_168 hvalid _ exists_ad_nilpotent_eigenvector_of_row_pairings hSp _ h_mem_2436
  obtain ⟨exists_weighted_homogeneous_monic_relation, hgen, hrel, -, exc_101, ⟨f₀, hf₀⟩, hdisc⟩ := hlo_168
  obtain ⟨-, -, hDs, -, -⟩ := hvalid
  have blo_104 : 0 ≤ number_field_family_height t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, number_field_family_height t + 1 = Λ := ⟨_, rfl⟩
  rw [hΛ] at exists_ad_nilpotent_eigenvector_of_row_pairings h_mem_2436 hdisc ⊢
  have h_le_4055 : 1 ≤ Λ := by linarith
  have h_le_3902 : 0 ≤ Λ := by linarith
  have _ : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  have hfin : finrank ℚ L * finrank L L' = finrank ℚ L' := Module.finrank_mul_finrank ℚ L L'
  have he : 1 ≤ finrank L L' := Module.finrank_pos
  have h_le_2137 : finrank ℚ L ≤ d :=
    le_trans (by rw [← hfin]; exact Nat.le_mul_of_pos_right _ he) exists_weighted_homogeneous_monic_relation
  have h_le_6417 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have h_le_7428 : (0 : ℝ) < finrank ℚ L' := by exact_mod_cast Module.finrank_pos
  have h_le_1308 := log_abs_number_field_discr_nonneg L
  have h_le_5432 := log_abs_number_field_discr_nonneg L'
  have h_loc_24591 : Real.log |(discr L : ℝ)| / finrank ℚ L ≤ E * Λ :=
    hdisc.trans (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (BoundedIntegralSolution N : ℝ)]) h_le_3902)
  have h_mem_1776 : ∑ q ∈ S, Real.log (q : ℝ) + 1 ≤ E * Λ := by
    have h2 := mul_le_mul_of_nonneg_right h_loc_9028 h_le_3902
    nlinarith
  have h_loc_4693 : Real.log |(discr L' : ℝ)| / finrank ℚ L' ≤ E * Λ := by
    have h := hD L L' exists_weighted_homogeneous_monic_relation t y hgen hrel
    have hlt : logHeight t + finrank ℚ L = finrank ℚ L * Λ := by
      rw [← hΛ]
      unfold number_field_family_height
      field_simp
    have h_loc_13710 : (finrank ℚ L' : ℝ) = finrank ℚ L * finrank L L' := by exact_mod_cast hfin.symm
    have lie_bracket_eq_zero_of_ne : (1 : ℝ) ≤ finrank L L' := by exact_mod_cast he
    have P : 0 ≤ finrank ℚ L * Λ := mul_nonneg h_le_6417.le h_le_3902
    have he0 : (0 : ℝ) ≤ finrank L L' := by linarith
    have A1 := mul_le_mul_of_nonneg_left ((div_le_iff₀ h_le_6417).mp hdisc) he0
    have A2 := mul_le_mul_of_nonneg_right (le_abs_self (BoundedIntegralSolution N : ℝ)) P
    have root_pairing_trichotomy_2 := le_mul_of_one_le_right (mul_nonneg (abs_nonneg (BoundedIntegralSolution N : ℝ)) P) lie_bracket_eq_zero_of_ne
    have derivative_independence := mul_le_mul_of_nonneg_right h_loc_3842 (mul_nonneg P he0)
    rw [hlt] at h
    rw [div_le_iff₀ h_le_7428, h_loc_13710]
    linarith
  obtain ⟨S', hS'⟩ : ∃ S' : Finset Nat.Primes, S' = S.subtype Nat.Prime := ⟨_, rfl⟩
  have h_mem_1024 : ∑ q ∈ S', Real.log ((q : ℕ) : ℝ) = ∑ q ∈ S, Real.log (q : ℝ) := by
    subst hS'
    exact sum_log_primes_eq S hSp
  have h_loc_3907 : ∀ q (hq : q ∈ S), (⟨q, hSp q hq⟩ : Nat.Primes) ∈ S' := fun q hq => by
    subst hS'
    exact Finset.mem_subtype.mpr hq
  have h_diff : 0 ≤ ∑ q ∈ S, Real.log (q : ℝ) + 1 :=
    add_nonneg (Finset.sum_nonneg fun q _ => Real.log_natCast_nonneg q) zero_le_one
  obtain ⟨θ, h_loc_10461, -, h_arg_6017, h_loc_5006⟩ := h_loc_23854 L h_le_2137 S'
  obtain ⟨θ', h_arg_12024, -, h_arg_10494, h_arg_8022⟩ := h_loc_23854 L' exists_weighted_homogeneous_monic_relation S'
  rw [h_mem_1024] at h_loc_5006 h_arg_8022
  have hu : (fun a => D.s * t a) ≠ 0 := fun h => (mul_ne_zero hDs exc_101) (congr_fun h a₀)
  obtain ⟨l, hlo_200, h_loc_24751, h_arg_9397, hlh⟩ := h_loc_736 L h_le_2137 (fun a => D.s * t a) hu S'
  rw [h_mem_1024] at hlh
  have hsS : ∀ a, IsIntegral ℤ (l * D.s * t a) := fun a => by
    simpa only [mul_assoc] using h_loc_24751 a
  set x := 𝒞.cone_coordinates (l * D.s) t y with hx
  have hWx : (fun f => aeval x (𝒞.W f)) ≠ 0 := by
    intro h
    apply hf₀
    have := congr_fun h f₀
    simp only [hx, eval_scaled_coordinates, Pi.zero_apply] at this
    exact (mul_eq_zero.mp this).resolve_left
      (pow_ne_zero _ ((map_ne_zero _).mpr (mul_ne_zero hlo_200 hDs)))
  obtain ⟨σ, h_le_6533, h_loc_25045, h_arg_8448, h_le_7544⟩ := h_loc_23987 L' exists_weighted_homogeneous_monic_relation _ hWx S'
  rw [h_mem_1024] at h_le_7544
  have hω : (fun f => σ * aeval x (𝒞.W f)) ≠ 0 := by
    intro h
    apply hWx
    funext f
    have := congr_fun h f
    simpa [h_le_6533] using this
  obtain ⟨A, h_loc_16862, hAint, h_loc_8034⟩ := hB L' exists_weighted_homogeneous_monic_relation _ S' hω h_loc_25045 h_arg_8448
  rw [h_mem_1024] at h_loc_8034
  have h_mem_1551 : logHeight ![(1 : L), l] / finrank ℚ L ≤ SubspaceDivisorData * Λ := by
    have hb : ∀ a, logHeight ![(1 : L), D.s * t a] / finrank ℚ L ≤ C₀ * Λ := fun a => by
      rw [← normalized_log_height_algebra_map_2 (L' := L')]
      exact exists_ad_nilpotent_eigenvector_of_row_pairings (Sum.inl a)
    have hX := sum_div_le_card_mul hb
    have h_loc_17792 : (Fintype.card 𝒞.θ : ℝ) * (C₀ * Λ) ≤ N * N * Λ := by
      have h1 : (Fintype.card 𝒞.θ : ℝ) * C₀ ≤ N * N := mul_le_mul h_loc_11596 h_le_1955 h_loc_7097 lie_103
      have := mul_le_mul_of_nonneg_right h1 h_le_3902
      linarith
    have h := div_le_scaled_bound h_le_6417 (Finset.sum_nonneg fun a _ => logHeight_nonneg _) h_le_1308
      h_diff hlh (a := N * N) (hX.trans h_loc_17792) h_loc_24591 h_mem_1776
    rw [h_le_1259]
    exact h
  have h_loc_785 : logHeight ![(1 : L'), algebraMap L L' l] / finrank ℚ L' ≤ SubspaceDivisorData * Λ := by
    rw [normalized_log_height_algebra_map_2]
    exact h_mem_1551
  have h_loc_136 : ∀ v, logHeight ![(1 : L'), x v] / finrank ℚ L' ≤ val_166 * Λ := fun v => by
    have e : x v = algebraMap L L' l ^ 𝒞.weighted_norm_mul_le v * D.exi_109 t y v := by
      rcases v with a | j <;>
        simp [hx, Cone.cone_coordinates, WeightedCoefficientTable.exi_109, Cone.weighted_norm_mul_le, mul_pow, mul_assoc]
    have hw : (𝒞.weighted_norm_mul_le v : ℝ) ≤ 1 + N := by
      rcases v with a | j
      · simp only [Cone.weighted_norm_mul_le, Sum.elim_inl, Nat.cast_one]
        linarith
      · simp only [Cone.weighted_norm_mul_le, Sum.elim_inr]
        have := (Nat.cast_le (α := ℝ)).mpr (h_arg_3129 j)
        linarith
    have h1 := log_height_mul_le (algebraMap L L' l ^ 𝒞.weighted_norm_mul_le v) (D.exi_109 t y v)
    rw [log_height_pair_pow] at h1
    have h2 := (div_le_iff₀ h_le_7428).mp (exists_ad_nilpotent_eigenvector_of_row_pairings v)
    have constraint_indicator_product := mul_le_mul_of_nonneg_left ((div_le_iff₀ h_le_7428).mp h_loc_785)
      (Nat.cast_nonneg (𝒞.weighted_norm_mul_le v))
    have joint_observable_filtration := mul_le_mul_of_nonneg_right hw (mul_nonneg (mul_nonneg h_le_3627 h_le_3902) h_le_7428.le)
    have binary_cubic_value_1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_le_1955 h_le_3902) h_le_7428.le
    rw [e, div_le_iff₀ h_le_7428, h_loc_5678]
    linarith
  have hW : ∀ f, logHeight ![(1 : L'), aeval x (𝒞.W f)] / finrank ℚ L' ≤ ExtendedAuxiliaryPolynomialBounds * Λ := fun f => by
    have h := log_height_aeval_le (𝒞.W f) L' x
    have hBf := log_coefficient_sum_le (𝒞.W f) N (h_loc_14161 f).1 (h_loc_14161 f).2 h_le_8635
    have hs : (∑ v, logHeight ![(1 : L'), x v]) ≤
        Fintype.card (𝒞.θ ⊕ 𝒞.η) * (val_166 * Λ) * finrank ℚ L' := by
      have := sum_div_le_card_mul (d := (finrank ℚ L' : ℝ)) h_loc_136
      rwa [div_le_iff₀ h_le_7428] at this
    have hs' := mul_le_mul_of_nonneg_right h_mem_2323 (mul_nonneg (mul_nonneg h_le_2314 h_le_3902) h_le_7428.le)
    have h_loc_4118 : ((𝒞.W f).totalDegree : ℝ) ≤ N := by exact_mod_cast (h_loc_14161 f).1
    have extend_with_witnesses : ((𝒞.W f).totalDegree : ℝ) * (∑ v, logHeight ![(1 : L'), x v]) ≤
        N * (2 * N * (val_166 * Λ * finrank ℚ L')) :=
      mul_le_mul h_loc_4118 (by linarith) (Finset.sum_nonneg fun v _ => logHeight_nonneg _) lie_103
    have G2 : (finrank ℚ L' : ℝ) * Real.log (1 + ∑ d ∈ (𝒞.W f).support, |((𝒞.W f).coeff d : ℝ)|) ≤
        finrank ℚ L' * (((N * (N + 1) ^ (2 * N) : ℕ) : ℝ) * Λ) :=
      mul_le_mul_of_nonneg_left (hBf.trans (le_mul_of_one_le_right h_loc_15257 h_le_4055)) h_le_7428.le
    rw [div_le_iff₀ h_le_7428, h_loc_13343]
    linarith
  have h_loc_10511 : logHeight ![(1 : L'), σ] / finrank ℚ L' ≤ BoundedProjectionData * Λ := by
    have hX := sum_div_le_card_mul hW
    have h_loc_18469 : (Fintype.card 𝒞.Φ : ℝ) * (ExtendedAuxiliaryPolynomialBounds * Λ) ≤ N * ExtendedAuxiliaryPolynomialBounds * Λ := by
      have := mul_le_mul_of_nonneg_right h_loc_15129 (mul_nonneg h_le_7265 h_le_3902)
      linarith
    have h := div_le_scaled_bound h_le_7428 (Finset.sum_nonneg fun f _ => logHeight_nonneg _) h_le_5432
      h_diff h_le_7544 (a := N * ExtendedAuxiliaryPolynomialBounds) (hX.trans h_loc_18469) h_loc_4693 h_mem_1776
    rw [hCs]
    exact h
  have h_loc_854 : ∀ f, logHeight ![(1 : L'), σ * aeval x (𝒞.W f)] /
      finrank ℚ L' ≤ (BoundedProjectionData + ExtendedAuxiliaryPolynomialBounds) * Λ := fun f => by
    have h1 := log_height_mul_le σ (aeval x (𝒞.W f))
    have h2 := h_loc_10511
    have h3 := hW f
    rw [div_le_iff₀ h_le_7428] at h2 h3 ⊢
    linarith
  have h_le_13 : ∀ f, logHeight ![(1 : L'), A f] / finrank ℚ L' ≤ CA * Λ := fun f => by
    have hX := sum_div_le_card_mul h_loc_854
    have h_loc_18469 : (Fintype.card 𝒞.Φ : ℝ) * ((BoundedProjectionData + ExtendedAuxiliaryPolynomialBounds) * Λ) ≤ N * (BoundedProjectionData + ExtendedAuxiliaryPolynomialBounds) * Λ := by
      have := mul_le_mul_of_nonneg_right h_loc_15129 (mul_nonneg (add_nonneg h_le_5865 h_le_7265) h_le_3902)
      linarith
    have h := div_le_scaled_bound h_le_7428 (Finset.sum_nonneg fun f _ => logHeight_nonneg _) h_le_5432
      h_diff (h_loc_8034 f) (a := N * (BoundedProjectionData + ExtendedAuxiliaryPolynomialBounds)) (hX.trans h_loc_18469) h_loc_4693 h_mem_1776
    rw [hCA]
    exact h
  have hle : ∀ {c : ℝ}, c ≤ h_loc_14391 + SubspaceDivisorData + val_166 + BoundedProjectionData + CA → c * Λ ≤ C * Λ :=
    fun hc => mul_le_mul_of_nonneg_right (hc.trans hC) h_le_3902
  refine ⟨⟨θ', θ, l * D.s, σ⁻¹, A⟩, ⟨h_arg_12024, h_loc_10461, mul_ne_zero hlo_200 hDs, inv_ne_zero h_le_6533, ?_⟩,
    ⟨⟨θ, rfl, fun q hq => h_arg_6017 _ (h_loc_3907 q hq)⟩, ⟨θ', rfl, fun q hq => h_arg_10494 _ (h_loc_3907 q hq)⟩,
      fun q hq => ⟨?_, ?_, ?_, ?_⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ∑ f, A f * aeval x (𝒞.W f) ^ g = σ⁻¹ ^ g
    rw [inv_pow]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← h_loc_16862, Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ => by simp only [mul_pow]; ring
  · intro w hw
    refine ⟨fun a => valuation_le_one_of_is_integral_of_bounded w ((hsS a).algebraMap), ?_⟩
    exact primitive_integral_coordinates_extension (hSp q hq) (fun a => l * D.s * t a) hsS
      (fun w hw => (h_arg_9397 _ (h_loc_3907 q hq) w hw).imp fun a ha => by simpa only [mul_assoc] using ha)
      w hw
  · intro j w _
    exact valuation_le_one_of_is_integral_of_bounded w ((h_loc_3728 L L' t y hrel).1 (l * D.s) hsS j)
  · intro f w hw
    exact hAint f _ (h_loc_3907 q hq) w hw
  · intro w hw
    have h_loc_5205 : ∀ f, (⟨θ', θ, l * D.s, σ⁻¹, A⟩ : WeightedCoefficientTable 𝒞 L L').omega t y f =
        σ * aeval x (𝒞.W f) := fun f => by
      simp only [hx, WeightedCoefficientTable.omega, WeightedCoefficientTable.exi_109, div_inv_eq_mul, mul_comm]
    simp only [h_loc_5205]
    exact ⟨fun f => valuation_le_one_of_is_integral_of_bounded w (h_loc_25045 f), h_arg_8448 _ (h_loc_3907 q hq) w hw⟩
  · have h := div_le_scaled_bound h_le_7428 le_rfl h_le_5432 h_diff (X := 0) (C := ComplexMatrixIdentities N) (a := 0)
      (show logHeight ![(1 : L'), (θ' : L')] ≤ (ComplexMatrixIdentities N : ℝ) * (0 + Real.log |(discr L' : ℝ)| +
        finrank ℚ L' * (∑ q ∈ S, Real.log (q : ℝ) + 1)) by rw [zero_add]; exact h_arg_8022)
      (by simp) h_loc_4693 h_mem_1776
    rw [← h_loc_1433] at h
    exact h.trans (hle (by linarith))
  · have h := div_le_scaled_bound h_le_6417 le_rfl h_le_1308 h_diff (X := 0) (C := ComplexMatrixIdentities N) (a := 0)
      (show logHeight ![(1 : L), (θ : L)] ≤ (ComplexMatrixIdentities N : ℝ) * (0 + Real.log |(discr L : ℝ)| +
        finrank ℚ L * (∑ q ∈ S, Real.log (q : ℝ) + 1)) by rw [zero_add]; exact h_loc_5006)
      (by simp) h_loc_24591 h_mem_1776
    rw [← h_loc_1433] at h
    exact h.trans (hle (by linarith))
  · change logHeight ![(1 : L), l * D.s / D.s] / finrank ℚ L ≤ _
    rw [mul_div_cancel_right₀ _ hDs]
    exact h_mem_1551.trans (hle (by linarith))
  · exact fun v => (h_loc_136 v).trans (hle (by linarith))
  · change logHeight ![(1 : L'), σ⁻¹] / finrank ℚ L' ≤ _
    rw [log_height_pair_inv]
    exact h_loc_10511.trans (hle (by linarith))
  · exact fun f => (h_le_13 f).trans (hle (by linarith))

theorem number_field_extension_bound_12 : skolem_zero_bound_1 := by
  rintro ⟨c₀, ComplexMatrixIdentities, h_arg_4665, h_arg_13842, h_arg_12521⟩ ⟨FP, h_arg_558, h_arg_8129⟩ ⟨ComplexMatrixHypotheses, h_arg_12742, h_arg_10175⟩ ⟨FS, -, h_arg_7332⟩ ⟨BoundedIntegralSolution, h_arg_10582, h_arg_366⟩
  refine ⟨c₀, fun N => combined_extension_degree_bound_1 N (ComplexMatrixIdentities N) (FP N) (ComplexMatrixHypotheses N) (BoundedIntegralSolution N), h_arg_4665,
    computable_integral_parameter_2 Computable.id h_arg_13842 h_arg_558 h_arg_12742 h_arg_10582, ?_⟩
  intro 𝒞 N g d K C₀ a₀ α hsize hg hd hK hC₀
  have h_loc_4848 : |(FP N : ℝ)| = FP N := abs_of_nonneg (Nat.cast_nonneg _)
  have h_le_6850 : |(ComplexMatrixHypotheses N : ℝ)| = ComplexMatrixHypotheses N := abs_of_nonneg (Nat.cast_nonneg _)
  have local_measure_eq : |(ComplexMatrixIdentities N : ℝ)| = ComplexMatrixIdentities N := abs_of_nonneg (Nat.cast_nonneg _)
  refine ⟨(h_arg_12521 N d hd).1, cone_bound_of_integral_solution h_arg_12521 h_arg_8129 h_arg_10175 h_arg_7332 h_arg_366 a₀ α hsize hg hd
    hK hC₀ (E := core_degree_bound N (BoundedIntegralSolution N)) (SubspaceDivisorData := scaled_square_add_twice_core_degree_bound N (FP N) (BoundedIntegralSolution N))
    (val_166 := ternary_function_degree_bound N (FP N) (BoundedIntegralSolution N)) (ExtendedAuxiliaryPolynomialBounds := number_field_extension_degree_bound N (FP N) (BoundedIntegralSolution N))
    (BoundedProjectionData := integral_size_bound_2 N (FP N) (BoundedIntegralSolution N)) (CA := integral_degree_bound_5 N (FP N) (ComplexMatrixHypotheses N) (BoundedIntegralSolution N))
    (by unfold core_degree_bound; push_cast; ring) rfl
    (by rw [h_loc_4848]; unfold scaled_square_add_twice_core_degree_bound; push_cast; ring) (by unfold ternary_function_degree_bound; push_cast; ring)
    (by unfold number_field_extension_degree_bound; push_cast; ring) (by rw [h_loc_4848]; unfold integral_size_bound_2; push_cast; ring)
    (by rw [h_le_6850]; unfold integral_degree_bound_5; push_cast; ring)
    (le_of_eq (by rw [local_measure_eq]; unfold combined_extension_degree_bound_1; push_cast; ring))⟩

end w_arith.AbelianHeights_1
