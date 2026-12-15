module

public import P.FiniteFamilyArithmeticBound_M78582
public import P.GaloisExponentProfileApply_M01336
public import P.EventuallyExistsGaloisUltrascale_M51831

@[expose] public section

namespace ExtendedRiemannHypothesis_1.siegel_family_valued_extension_condition

open com_125 com_125.Field.Quantitative_1 ExtendedRiemannHypothesis_1.NumberFieldGaloisGroup
open scoped NNReal

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem separated_start_fiber_bound {G ι : Type} [Fintype G] [Fintype ι] (scaled_pair_sum : ι → G) (start : ι → ℕ)
    {η β l : ℝ} (hη : 0 < η) (hβ : 0 < β) (hl : 0 ≤ l) (hw : ∀ i, (start i : ℝ) * η + β ≤ l)
    (hd : ∀ i j, i ≠ j → scaled_pair_sum i = scaled_pair_sum j →
      (start i : ℝ) * η + β < start j * η ∨ (start j : ℝ) * η + β < start i * η) :
    (Fintype.card ι : ℝ) ≤ Fintype.card G * (l / β + 1) := by
  classical
  have key : ∀ a b : ι, (start a : ℝ) * η + β < start b * η →
      ⌊(start a : ℝ) * η / β⌋₊ < ⌊(start b : ℝ) * η / β⌋₊ := by
    intro a b hab
    have h0 : 0 ≤ (start a : ℝ) * η / β := by positivity
    have h1 : (start a : ℝ) * η / β + 1 ≤ (start b : ℝ) * η / β := by
      rw [div_add_one hβ.ne', div_le_div_iff_of_pos_right hβ]
      linarith
    calc ⌊(start a : ℝ) * η / β⌋₊ < ⌊(start a : ℝ) * η / β⌋₊ + 1 := Nat.lt_succ_self _
      _ = ⌊(start a : ℝ) * η / β + 1⌋₊ := (Nat.floor_add_one h0).symm
      _ ≤ ⌊(start b : ℝ) * η / β⌋₊ := Nat.floor_le_floor h1
  have bounded_field_representation_one : ∀ g : G, (((Finset.univ.filter fun i => scaled_pair_sum i = g).card : ℕ) : ℝ) ≤ l / β + 1 := by
    intro g
    have is_unit_of_matrix_base_change : ∀ i ∈ Finset.univ.filter (fun i => scaled_pair_sum i = g),
        ⌊(start i : ℝ) * η / β⌋₊ ∈ Finset.range (⌊l / β⌋₊ + 1) := by
      intro i _
      rw [Finset.mem_range, Nat.lt_succ_iff]
      apply Nat.floor_le_floor
      rw [div_le_div_iff_of_pos_right hβ]
      linarith [hw i]
    have hinj : Set.InjOn (fun i => ⌊(start i : ℝ) * η / β⌋₊)
        (Finset.univ.filter (fun i => scaled_pair_sum i = g) : Set ι) := by
      intro i hi j hj hij
      by_contra eva_108
      have hi' : scaled_pair_sum i = g := (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2
      have hj' : scaled_pair_sum j = g := (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).2
      rcases hd i j eva_108 (hi'.trans hj'.symm) with h | h
      · exact (key i j h).ne hij
      · exact (key j i h).ne hij.symm
    have hc := Finset.card_le_card_of_injOn _ (fun i hi => is_unit_of_matrix_base_change i hi) hinj
    rw [Finset.card_range] at hc
    have hfl := Nat.floor_le (div_nonneg hl hβ.le)
    calc (((Finset.univ.filter fun i => scaled_pair_sum i = g).card : ℕ) : ℝ) ≤ ((⌊l / β⌋₊ + 1 : ℕ) : ℝ) := by
          exact_mod_cast hc
      _ ≤ l / β + 1 := by push_cast; linarith
  have hcard : Fintype.card ι = ∑ g : G, (Finset.univ.filter fun i => scaled_pair_sum i = g).card :=
    Finset.card_eq_sum_card_fiberwise (fun i _ => Finset.mem_coe.2 (Finset.mem_univ (scaled_pair_sum i)))
  rw [hcard, Nat.cast_sum]
  calc ∑ g : G, (((Finset.univ.filter fun i => scaled_pair_sum i = g).card : ℕ) : ℝ) ≤ ∑ _g : G, (l / β + 1) :=
        Finset.sum_le_sum fun g _ => bounded_field_representation_one g
    _ = Fintype.card G * (l / β + 1) := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

open Classical in
theorem indexed_growth_integral_estimate (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (q : ℕ) [NeZero q] (D : IndexedGrowthParameters F)
    {h_loc_4083 K₀ c : ℕ} {B x h η β ε δ a' galois_integral_label A has_scaled_derivative_denominators intermediate_field_matrix_condition_8 M : ℝ} (hx : 1 < x) (hg : g.β = h) (h_mem_1242 : g.η = η)
    (hK : (g.K : ℝ) * η = Real.log x) (h_loc_2816 : GaloisSupportBounds D h_loc_4083 K₀ η β) (hh : 0 < h)
    (hε : 0 < ε) (hδ : 0 < δ) (h_loc_4856 : 0 ≤ has_scaled_derivative_denominators) (intermediate_field_matrix_2 : 0 ≤ intermediate_field_matrix_condition_8)
    (h_arg_4524 : ∀ h' : ℝ, h ≤ h' → h' ≤ h * x → GaloisScaleEstimate w c B x sc h')
    (h_le_2117 : ∀ a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0, (∀ τ, nonnegative_function_family_bound sc.n (a τ)) → (∀ τ, g.is_ball_bound (a τ)) →
      (∀ τ m μ, a τ m μ ≤ 1) → Nonempty (w.scaled_measure_family sc q a))
    (h_loc_1800 : ∀ n : ℕ, x ^ ε ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) → ∀ h' : ℝ, GaloisScaleEstimate w c B x sc h' →
      ∀ τ : L ≃ₐ[ℚ] L, ∀ J : ∀ ν : Fin (D.is_admissible_complex_vector n) ⊕ Fin (D.Int_101 n), w.scaled_measure_family sc ((fun _ => q) ν)
          fun τ' => RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation (extend_galois_weights L (D.g n) (D.g' n) τ ν τ')) h' η,
        scaled_measure_bound w J (x ^ a')
          (h' * (∑ ν : Fin (D.is_admissible_complex_vector n) ⊕ Fin (D.Int_101 n), ∑ τ' : L ≃ₐ[ℚ] L,
              RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation (extend_galois_weights L (D.g n) (D.g' n) τ ν τ')) η n 0 h_loc_4083) * Real.log q +
            D.is_admissible_complex_vector n * h' * n ^ 2 * (has_scaled_derivative_denominators * Real.log n + δ / 2 * Real.log x))
          (x ^ (-(A + 2))))
    (h_loc_18400 : ∀ (ν β' : Type) [Fintype ν] [DecidableEq ν] [Fintype β'] [DecidableEq β'] (eval_sum_elim_eq_algebra_map_mul : ν → β'),
      (Fintype.card ν : ℝ) ≤ x ^ galois_integral_label → (Fintype.card β' : ℝ) ≤ x ^ galois_integral_label →
      (∀ b, ((Finset.univ.filter fun n => eval_sum_elim_eq_algebra_map_mul n = b).card : ℝ) ≤ x) →
      ∀ (start num : ν → ℕ) (ψ : ν → (L ≃ₐ[ℚ] L) → ℕ → ℕ),
      (∀ n τ j, ψ n τ j ≤ num n) → (∀ n, (num n : ℝ) ≤ x) →
      (∀ n τ (j : ℕ), β < ((j : ℝ) + 1) * η → ψ n τ j = 0) →
      (∀ n, (start n : ℝ) * η + β ≤ Real.log x) →
      (∀ n n', n ≠ n' → eval_sum_elim_eq_algebra_map_mul n = eval_sum_elim_eq_algebra_map_mul n' → ∀ τ, (∃ j, ψ n τ j ≠ 0) → (∃ j, ψ n' τ j ≠ 0) →
        (start n : ℝ) * η + β < start n' * η ∨ (start n' : ℝ) * η + β < start n * η) →
      ∀ D' : ℝ, ∀ J : ∀ n : ν, w.scaled_measure_family sc ((fun _ => q) n) fun τ' =>
          RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation (integer_index_bound_3 g.K (start n) (ψ n τ'))) h η,
        scaled_measure_bound w J (x ^ galois_integral_label) D' (x ^ (-A)) →
        ∑ b, shifted_function_average (galois_prime_weight L) K₀ (Real.log x) (galois_weight_function_1 L η eval_sum_elim_eq_algebra_map_mul start ψ b) ≤
          D' / (h * x) - Real.log q * ∑ b, interval_log_integral (Real.log x) (galois_weight_function_1 L η eval_sum_elim_eq_algebra_map_mul start ψ b) +
            ∑ b, (interval_log_integral (Real.log x) (galois_weight_function_1 L η eval_sum_elim_eq_algebra_map_mul start ψ b) *
                paired_integrals_eq_diagonal (Real.log x) (galois_weight_function_1 L η eval_sum_elim_eq_algebra_map_mul start ψ b) / Fintype.card (L ≃ₐ[ℚ] L) +
              Real.log x ^ 2 * interval_log_integral (Real.log x) (galois_weight_function_1 L η eval_sum_elim_eq_algebra_map_mul start ψ b)) +
            intermediate_field_matrix_condition_8 * ∑ n, (num n : ℝ) ^ 2 * Real.exp (-((start n : ℝ) * η)) +
            Fintype.card β' / Real.sqrt x)
    (hKc : ∀ n : ℕ, 1 ≤ D.is_admissible_complex_vector n ∧ 2 * D.is_admissible_complex_vector n ≤ Fintype.card F)
    (hQ : ∀ n : ℕ, D.Q n = Fintype.card F / D.is_admissible_complex_vector n)
    (hBc : ∀ n : ℕ, (D.Int_101 n : ℝ) ≤ has_scaled_derivative_denominators * D.is_admissible_complex_vector n)
    (hgx : ∀ n t k, D.g n t k ≤ n) (h_le_6544 : (h_loc_4083 : ℝ) * η + η ≤ β)
    (hβ : 0 < β) (hM : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (Real.log x / β + 1) ≤ M) (h_le_69 : M ≤ x)
    (coordinate_polynomial_5 : M ≤ Fintype.card F)
    (h_loc_18314 : M * (Fintype.card F : ℝ) ^ 2 * (1 + has_scaled_derivative_denominators) * (2 * Real.log x * x ^ a' + 1) ≤ x ^ galois_integral_label)
    (hT : M * (Fintype.card F : ℝ) ^ 2 * (1 + has_scaled_derivative_denominators) * x ^ a' ≤ sc.T)
    (hxa : 1 ≤ x ^ a')
    (extension_size_le : w.extension_set_of_finset ^ 10 ≤ sc.T) (h_le_2120 : w.extension_set_of_finset ≤ Real.log x) (hΛ : sc.T ^ 40 ≤ sc.ω.Λ)
    (hlo_101 : 4 * Real.log x * (x ^ (-(A + 2)) + 1 / sc.T) ≤ x ^ (-A))
    (h_loc_1563 : ∀ n : ℕ, x ^ ε ≤ n → (1 + has_scaled_derivative_denominators) * (intermediate_field_matrix_condition_8 + Fintype.card (L ≃ₐ[ℚ] L) ^ 2) ≤ Real.log n)
    (h_arg_12734 : ∀ n : ℕ, x ^ ε ≤ n →
      Fintype.card (L ≃ₐ[ℚ] L) * has_scaled_derivative_denominators * Real.log x ^ 2 ≤ δ / 2 * Real.log x * n)
    (h_arg_8989 : Real.log x ^ 2 ≤ x ^ ε)
    (h_loc_15056 : Real.log x * sc.T ^ 3 / (h * x) + (1 + M * has_scaled_derivative_denominators) / Real.sqrt x ≤ x ^ ε) :
    ∀ (ι : Type) [Fintype ι] (scaled_pair_sum : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ),
      (∀ i, x ^ ε ≤ num i ∧ (num i : ℝ) ≤ x ^ (0.9 : ℝ)) →
      (∀ i, (start i : ℝ) * η + β ≤ Real.log x) →
      (∀ i j, i ≠ j → scaled_pair_sum i = scaled_pair_sum j →
        (start i : ℝ) * η + β < start j * η ∨ (start j : ℝ) * η + β < start i * η) →
      shifted_function_average (galois_prime_weight L) K₀ (Real.log x)
          (scaled_interval_sum η (polynomial_representation_bound (fun n => Fin (D.is_admissible_complex_vector n)) (galois_coordinate_value D h_loc_4083) D.ρ) scaled_pair_sum num start) ≤
        interval_log_integral (Real.log x)
            (scaled_interval_sum η (polynomial_representation_bound (fun n => Fin (D.is_admissible_complex_vector n)) (galois_coordinate_value D h_loc_4083) D.ρ) scaled_pair_sum num start) *
          paired_integrals_eq_diagonal (Real.log x)
            (scaled_interval_sum η (polynomial_representation_bound (fun n => Fin (D.is_admissible_complex_vector n)) (galois_coordinate_value D h_loc_4083) D.ρ) scaled_pair_sum num start) /
            Fintype.card (L ≃ₐ[ℚ] L) +
        ∑ i, (num i : ℝ) ^ 2 * Real.exp (-((start i : ℝ) * η)) *
          ((has_scaled_derivative_denominators + 1) * Real.log (num i) + δ * Real.log x) +
        Real.exp (ε * Real.log x) * (1 + interval_log_integral (Real.log x)
          (scaled_interval_sum η (polynomial_representation_bound (fun n => Fin (D.is_admissible_complex_vector n)) (galois_coordinate_value D h_loc_4083) D.ρ) scaled_pair_sum num start)) := by
  intro ι _ scaled_pair_sum num start hnum hstart hdisj
  classical
  have hx0 : 0 < x := by linarith
  have h_le_2154 : 0 < Real.log x := Real.log_pos hx
  have hη : 0 < η := h_loc_2816.inv_sq_pos
  have continuous_matrix_eq : (1 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := by exact_mod_cast Fintype.card_pos
  have hM1 : 1 ≤ M :=
    le_trans (one_le_mul_of_one_le_of_one_le continuous_matrix_eq (by linarith [div_pos h_le_2154 hβ])) hM
  have first_period_eq : 0 ≤ M := by linarith
  have dimension_eq : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hF0 : (0 : ℝ) ≤ Fintype.card F := by linarith
  have dimension_eq_1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ 2 := one_le_pow₀ dimension_eq
  have hxe : 1 ≤ x ^ ε := Real.one_le_rpow hx.le hε.le
  have h_loc_24386 : 0 ≤ x ^ a' := by linarith
  have adj_101 : 0 ≤ sc.T := le_trans (by positivity) extension_size_le
  have h_le_1564 : (Fintype.card ι : ℝ) ≤ M :=
    (separated_start_fiber_bound scaled_pair_sum start hη hβ h_le_2154.le hstart hdisj).trans hM
  have h_loc_15719 : Fintype.card ι ≤ Fintype.card F := by exact_mod_cast h_le_1564.trans coordinate_polynomial_5
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h_loc_15719
  have h_le_3265 : ∀ k, 1 ≤ num k := fun k => by
    have : (1 : ℝ) ≤ num k := hxe.trans (hnum k).1
    exact_mod_cast this
  have h_loc_14910 : x ^ (0.9 : ℝ) ≤ x := by
    calc x ^ (0.9 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num)
      _ = x := Real.rpow_one x
  have h_loc_17671 : ∀ k, (num k : ℝ) ≤ x := fun k => (hnum k).2.trans h_loc_14910
  have hs : ∀ k, start k + h_loc_4083 ≤ g.K := by
    intro k
    have h1 : ((start k : ℝ) + h_loc_4083 + 1) * η ≤ (g.K : ℝ) * η := by
      calc ((start k : ℝ) + h_loc_4083 + 1) * η = (start k : ℝ) * η + ((h_loc_4083 : ℝ) * η + η) := by ring
        _ ≤ Real.log x := by linarith [hstart k, h_le_6544]
        _ = (g.K : ℝ) * η := hK.symm
    have h2 : (start k : ℝ) + h_loc_4083 + 1 ≤ g.K := le_of_mul_le_mul_right h1 hη
    have : start k + h_loc_4083 + 1 ≤ g.K := by exact_mod_cast h2
    omega
  have h_ne_zero_467 : ∀ k, D.Q (num k) * D.is_admissible_complex_vector (num k) ≤ Fintype.card F := fun k => by
    rw [hQ]; exact Nat.div_mul_le_self _ _
  have h_le_3189 : ∀ (f : ι → ℝ) (c : ℝ), 0 ≤ c → (∀ k, f k ≤ c) → ∑ k, f k ≤ M * c := by
    intro f c hc hf
    calc ∑ k, f k ≤ ∑ _k : ι, c := Finset.sum_le_sum fun k _ => hf k
      _ = Fintype.card ι * c := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ ≤ M * c := mul_le_mul_of_nonneg_right h_le_1564 hc
  have hper : ∀ k, (Fintype.card F : ℝ) * ((D.Q (num k) : ℝ) * ((D.is_admissible_complex_vector (num k) : ℝ) +
        (D.Int_101 (num k) : ℝ))) ≤ (Fintype.card F : ℝ) ^ 2 * (1 + has_scaled_derivative_denominators) ∧
      (Fintype.card F : ℝ) * ((D.Q (num k) : ℝ) * (D.Int_101 (num k) : ℝ)) ≤
        (Fintype.card F : ℝ) ^ 2 * has_scaled_derivative_denominators ∧
      (Fintype.card F : ℝ) * (D.Q (num k) : ℝ) ≤ (Fintype.card F : ℝ) ^ 2 := by
    intro k
    have hB := hBc (num k)
    have hq : (D.Q (num k) : ℝ) * D.is_admissible_complex_vector (num k) ≤ Fintype.card F := by exact_mod_cast h_ne_zero_467 k
    have hK1 : (1 : ℝ) ≤ D.is_admissible_complex_vector (num k) := by exact_mod_cast (hKc (num k)).1
    have h_ne_zero_368 : (0 : ℝ) ≤ D.Q (num k) := Nat.cast_nonneg _
    have e1 := mul_le_mul_of_nonneg_left hB (mul_nonneg hF0 h_ne_zero_368)
    have e2 := mul_le_mul_of_nonneg_left hq hF0
    have spe_100 := mul_le_mul_of_nonneg_left hq (mul_nonneg hF0 h_loc_4856)
    have finite_prime_condition_of_max_valuation_diff := mul_le_mul_of_nonneg_left hK1 (mul_nonneg hF0 h_ne_zero_368)
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  have h_loc_18014 : (Fintype.card (growth_parameter_space D num) : ℝ) ≤ M * ((Fintype.card F : ℝ) ^ 2 * (1 + has_scaled_derivative_denominators)) := by
    rw [affine_parameter_card]; push_cast
    exact h_le_3189 _ _ (mul_nonneg (sq_nonneg _) (by linarith)) fun k => (hper k).1
  have h_loc_9729 : (Fintype.card (indexed_growth_space D num) : ℝ) ≤ (Fintype.card F : ℝ) ^ 2 * (1 + M * has_scaled_derivative_denominators) := by
    rw [extended_parameter_card]; push_cast
    have := h_le_3189 _ _ (mul_nonneg (sq_nonneg _) h_loc_4856) fun k => (hper k).2.1
    linarith
  have h_loc_14249 : (Fintype.card (Σ k : ι, F × Fin (D.Q (num k))) : ℝ) ≤
      M * (Fintype.card F : ℝ) ^ 2 := by
    simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]; push_cast
    exact h_le_3189 _ _ (sq_nonneg _) fun k => (hper k).2.2
  have hP0 : 0 ≤ M * (Fintype.card F : ℝ) ^ 2 * (1 + has_scaled_derivative_denominators) :=
    mul_nonneg (mul_nonneg first_period_eq (sq_nonneg _)) (by linarith)
  have h_loc_15676 : M * (Fintype.card F : ℝ) ^ 2 * (1 + has_scaled_derivative_denominators) ≤
      M * (Fintype.card F : ℝ) ^ 2 * (1 + has_scaled_derivative_denominators) * (2 * Real.log x * x ^ a' + 1) :=
    le_mul_of_one_le_right hP0 (by linarith [mul_nonneg h_le_2154.le h_loc_24386])
  have h_loc_10745 : (Fintype.card (growth_parameter_space D num) : ℝ) ≤ x ^ galois_integral_label := by linarith
  have h_le_8291 : (Fintype.card (indexed_growth_space D num) : ℝ) ≤ x ^ galois_integral_label := by
    have field_condition_of_matrix_valuation := mul_le_mul_of_nonneg_right hM1 (sq_nonneg (Fintype.card F : ℝ))
    have frame_sub_ne_zero := mul_nonneg (mul_nonneg first_period_eq (sq_nonneg (Fintype.card F : ℝ))) h_loc_4856
    linarith
  have hN : (Fintype.card (growth_parameter_space D num) : ℝ) ≤ sc.T := by
    have := le_mul_of_one_le_right hP0 hxa
    linarith
  have hRT : (Fintype.card (Σ k : ι, F × Fin (D.Q (num k))) : ℝ) * x ^ a' ≤ sc.T := by
    have integral_polynomial_hypothesis_of_aux_conditions := mul_le_mul_of_nonneg_right h_loc_14249 h_loc_24386
    have eval_zero_combination_eq_sq := mul_nonneg (mul_nonneg (mul_nonneg first_period_eq (sq_nonneg (Fintype.card F : ℝ))) h_loc_24386) h_loc_4856
    linarith
  have h_loc_9611 : ∀ k, h ≤ galois_scale_error h η g.K (start k) h_loc_4083 ∧
      galois_scale_error h η g.K (start k) h_loc_4083 ≤ h * x := by
    intro k
    have hz : (0 : ℤ) ≤ (g.K : ℤ) - start k - h_loc_4083 := by have := hs k; omega
    have hz' : (((g.K : ℤ) - start k - h_loc_4083 : ℤ) : ℝ) * η ≤ Real.log x := by
      rw [← hK]
      apply mul_le_mul_of_nonneg_right _ hη.le
      push_cast
      linarith [(Nat.cast_nonneg (start k) : (0 : ℝ) ≤ start k),
        (Nat.cast_nonneg h_loc_4083 : (0 : ℝ) ≤ h_loc_4083)]
    unfold galois_scale_error
    constructor
    · have : 0 ≤ (((g.K : ℤ) - start k - h_loc_4083 : ℤ) : ℝ) * η :=
        mul_nonneg (by exact_mod_cast hz) hη.le
      exact le_mul_of_one_le_right hh.le (Real.one_le_exp this)
    · have := Real.exp_le_exp.2 hz'
      rw [Real.exp_log hx0] at this
      exact mul_le_mul_of_nonneg_left this hh.le
  have hsn : sc.n = ⌈x⌉₊ := (h_arg_4524 h le_rfl (le_mul_of_one_le_right hh.le hx.le)).n_eq
  have h_loc_4346 : ∀ (n : growth_parameter_space D num) (τ' : L ≃ₐ[ℚ] L),
      nonnegative_function_family_bound sc.n (RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation (integer_index_bound_3 g.K (start n.1) (galois_exponent_profile L D num scaled_pair_sum h_loc_4083 n τ'))) h η) ∧
      g.is_ball_bound (RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation (integer_index_bound_3 g.K (start n.1) (galois_exponent_profile L D num scaled_pair_sum h_loc_4083 n τ'))) h η) ∧
      ∀ j μ, RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation (integer_index_bound_3 g.K (start n.1) (galois_exponent_profile L D num scaled_pair_sum h_loc_4083 n τ'))) h η j μ ≤ 1 := by
    intro n τ'
    have hbound : ∀ i, integer_index_bound_3 g.K (start n.1) (galois_exponent_profile L D num scaled_pair_sum h_loc_4083 n τ') i ≤ num n.1 := by
      intro i
      unfold integer_index_bound_3
      split_ifs
      · exact galois_exponent_profile_apply L D h_loc_2816 num scaled_pair_sum n τ' _
      · exact Nat.zero_le _
    have hsupp : ∀ i, integer_index_bound_3 g.K (start n.1) (galois_exponent_profile L D num scaled_pair_sum h_loc_4083 n τ') i ≠ 0 →
        0 ≤ i ∧ i < g.K := by
      intro i hi
      unfold integer_index_bound_3 at hi
      split_ifs at hi with hc
      · obtain ⟨hc1, nor_101⟩ := hc
        constructor <;> omega
      · exact absurd rfl hi
    obtain ⟨h1, h2, h3⟩ := exists_galois_profile_approximation g _ hbound hsupp
    rw [hg, h_mem_1242] at h1 h2 h3
    refine ⟨?_, h2, h3⟩
    obtain ⟨a1, a2, a3, le_one_sub_inv_mul⟩ := h1
    refine ⟨a1, a2, a3, fun m hm => le_one_sub_inv_mul m ?_⟩
    have : (num n.1 : ℝ) ≤ ⌈x⌉₊ := (h_loc_17671 n.1).trans (Nat.le_ceil x)
    have : num n.1 ≤ ⌈x⌉₊ := by exact_mod_cast this
    omega
  obtain ⟨J⟩ : Nonempty (∀ n : growth_parameter_space D num, w.scaled_measure_family sc ((fun _ => q) n) fun τ' =>
      RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation (integer_index_bound_3 g.K (start n.1) (galois_exponent_profile L D num scaled_pair_sum h_loc_4083 n τ'))) h η) :=
    ⟨fun n => Classical.choice (h_le_2117
      (fun τ' => RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation (integer_index_bound_3 g.K (start n.1) (galois_exponent_profile L D num scaled_pair_sum h_loc_4083 n τ'))) h η)
      (fun τ' => (h_loc_4346 n τ').1) (fun τ' => (h_loc_4346 n τ').2.1) (fun τ' => (h_loc_4346 n τ').2.2))⟩
  have h_loc_21504 := galois_growth_support_bound L D (⇑e) num start scaled_pair_sum hh hη h_loc_2816.g_supp h_loc_2816.support_index_bounds hs w sc q
    (R := x ^ a') (ε := x ^ (-(A + 2)))
    (fun k => galois_scale_error h η g.K (start k) h_loc_4083 *
        (∑ ν : Fin (D.is_admissible_complex_vector (num k)) ⊕ Fin (D.Int_101 (num k)), ∑ τ' : L ≃ₐ[ℚ] L,
          RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation (extend_galois_weights L (D.g (num k)) (D.g' (num k)) (scaled_pair_sum k) ν τ'))
            η (num k) 0 h_loc_4083) * Real.log q +
      D.is_admissible_complex_vector (num k) * galois_scale_error h η g.K (start k) h_loc_4083 * (num k : ℝ) ^ 2 *
        (has_scaled_derivative_denominators * Real.log (num k) + δ / 2 * Real.log x))
    (fun k J' => h_loc_1800 (num k) (hnum k).1 (hnum k).2 _ (h_arg_4524 _ (h_loc_9611 k).1 (h_loc_9611 k).2) (scaled_pair_sum k) J')
    hxa (Real.rpow_nonneg hx0.le _) hRT hN extension_size_le hΛ J
  have h_loc_14013 : 2 * w.extension_set_of_finset * (Fintype.card (Σ k : ι, F × Fin (D.Q (num k))) : ℝ) * x ^ a' + 1 ≤
      x ^ galois_integral_label := by
    have e1 : 2 * w.extension_set_of_finset * ((Fintype.card (Σ k : ι, F × Fin (D.Q (num k))) : ℝ) * x ^ a') ≤
        2 * Real.log x * ((Fintype.card (Σ k : ι, F × Fin (D.Q (num k))) : ℝ) * x ^ a') :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (Nat.cast_nonneg _) h_loc_24386)
    have e2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_loc_14249 h_loc_24386)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) h_le_2154.le)
    have spe_100 := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h_le_2154.le first_period_eq)
      (sq_nonneg (Fintype.card F : ℝ))) h_loc_24386) h_loc_4856
    have finite_prime_condition_of_max_valuation_diff := mul_le_mul_of_nonneg_right hM1 (sq_nonneg (Fintype.card F : ℝ))
    have integral_polynomial_hypothesis_of_aux_conditions := mul_nonneg (mul_nonneg first_period_eq (sq_nonneg (Fintype.card F : ℝ))) h_loc_4856
    linarith
  have h_le_5723 : 4 * w.extension_set_of_finset * (x ^ (-(A + 2)) + 1 / sc.T) ≤ x ^ (-A) := by
    have hnn : 0 ≤ x ^ (-(A + 2)) + 1 / sc.T :=
      add_nonneg (Real.rpow_nonneg hx0.le _) (div_nonneg zero_le_one adj_101)
    exact (mul_le_mul_of_nonneg_right (by linarith) hnn).trans hlo_101
  have h_loc_21921 := finite_family_error_transfer L h_loc_21504 h_loc_14013 le_rfl h_le_5723
  have h_mem_2153 : ∀ (n : growth_parameter_space D num) (τ : L ≃ₐ[ℚ] L) (j : ℕ), β < ((j : ℝ) + 1) * η →
      galois_exponent_profile L D num scaled_pair_sum h_loc_4083 n τ j = 0 := by
    intro n τ j hj
    apply galois_interval_index_bound L D h_loc_2816 num scaled_pair_sum
    by_contra hlt
    push_neg at hlt
    have h1 : j + 1 ≤ h_loc_4083 := hlt
    have h2 : ((j : ℝ) + 1) ≤ h_loc_4083 := by exact_mod_cast h1
    have := mul_le_mul_of_nonneg_right h2 hη.le
    linarith [h_loc_2816.weight_sequence_bounds]
  have hle_105 := h_loc_18400 (growth_parameter_space D num) (indexed_growth_space D num) (affine_difference_map D (⇑e) num) h_loc_10745 h_le_8291
    (fun b => le_trans (Nat.cast_le.2 (card_affine_difference_fiber_le D (⇑e) num b)) (h_le_1564.trans h_le_69))
    (fun n => start n.1) (fun n => num n.1) (galois_exponent_profile L D num scaled_pair_sum h_loc_4083)
    (fun n τ j => galois_exponent_profile_apply L D h_loc_2816 num scaled_pair_sum n τ j) (fun n => h_loc_17671 n.1) h_mem_2153
    (fun n => hstart n.1)
    (fun n n' eva_108 hb τ h1 h2 => by
      obtain ⟨hk, level_ne_one, exc_100⟩ := galois_profile_of_affine_difference_eq L D (⇑e) num scaled_pair_sum h_loc_4083 n n' eva_108 hb τ h1 h2
      exact hdisj n.1 n'.1 hk (level_ne_one.trans exc_100.symm))
    _ J h_loc_21921
  have h_loc_9143 := estimate_of_galois_support_bounds L D (⇑e) e.injective scaled_pair_sum num start (K := g.K) (h := h) (lq := Real.log q)
    (intermediate_field_matrix_condition_8 := has_scaled_derivative_denominators) (CC := intermediate_field_matrix_condition_8) (finite_size_condition_1 := has_scaled_derivative_denominators) (δ := δ / 2) (extension_set_of_finset := w.extension_set_of_finset * sc.T ^ 3)
    h_loc_2816 hx hK hs hh h_loc_4856 intermediate_field_matrix_2 h_loc_4856 (by linarith) h_le_3265 h_ne_zero_467 (fun k => hBc (num k)) hle_105
  have hE : 0 ≤ interval_log_integral (Real.log x) (galois_weight_function L D h_loc_4083 η scaled_pair_sum num start) := by
    unfold interval_log_integral
    exact Finset.sum_nonneg fun τ _ => intervalIntegral.integral_nonneg h_le_2154.le fun u _ =>
      mul_nonneg (galois_interval_weight_nonneg L D h_loc_4083 η scaled_pair_sum num start τ u) (Real.exp_pos _).le
  have h_loc_5629 : ∀ k, (num k : ℝ) ^ 2 * Real.exp (-((start k : ℝ) * η)) *
        (has_scaled_derivative_denominators * Real.log (num k) + δ / 2 * Real.log x +
          (1 + has_scaled_derivative_denominators) * (intermediate_field_matrix_condition_8 + Fintype.card (L ≃ₐ[ℚ] L) ^ 2)) +
      Fintype.card (L ≃ₐ[ℚ] L) * has_scaled_derivative_denominators * Real.log x ^ 2 * num k *
        Real.exp (-((start k : ℝ) * η)) ≤
      (num k : ℝ) ^ 2 * Real.exp (-((start k : ℝ) * η)) *
        ((has_scaled_derivative_denominators + 1) * Real.log (num k) + δ * Real.log x) := by
    intro k
    have h1 := h_loc_1563 (num k) (hnum k).1
    have h2 := h_arg_12734 (num k) (hnum k).1
    have hex := Real.exp_pos (-((start k : ℝ) * η))
    have form_nonneg_of_mem : (0 : ℝ) ≤ num k := Nat.cast_nonneg _
    have A1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (sq_nonneg (num k : ℝ)) hex.le)
    have A2 := mul_le_mul_of_nonneg_right h2 (mul_nonneg form_nonneg_of_mem hex.le)
    linarith
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h_loc_5629 k
  have h_loc_33 := mul_le_mul_of_nonneg_right h_arg_8989 hE
  have hlast : (w.extension_set_of_finset * sc.T ^ 3 / (h * x) + Fintype.card (indexed_growth_space D num) / Real.sqrt x) /
      (Fintype.card F : ℝ) ^ 2 ≤ x ^ ε := by
    have dimension_eq_1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ 2 := one_le_pow₀ dimension_eq
    have hhx : 0 < h * x := mul_pos hh hx0
    have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
    have combined_bound_eq : 0 ≤ sc.T ^ 3 := pow_nonneg adj_101 3
    have a1 : w.extension_set_of_finset * sc.T ^ 3 / (h * x) ≤ Real.log x * sc.T ^ 3 / (h * x) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h_le_2120 combined_bound_eq) hhx.le
    have a3 : 0 ≤ Real.log x * sc.T ^ 3 / (h * x) := div_nonneg (mul_nonneg h_le_2154.le combined_bound_eq) hhx.le
    have evr_100 : w.extension_set_of_finset * sc.T ^ 3 / (h * x) / (Fintype.card F : ℝ) ^ 2 ≤
        Real.log x * sc.T ^ 3 / (h * x) :=
      (div_le_div_of_nonneg_right a1 (by positivity)).trans (div_le_self a3 dimension_eq_1)
    have blm_100 : (Fintype.card (indexed_growth_space D num) : ℝ) / Real.sqrt x / (Fintype.card F : ℝ) ^ 2 ≤
        (1 + M * has_scaled_derivative_denominators) / Real.sqrt x := by
      rw [div_div, div_le_div_iff₀ (by positivity) hsx]
      linarith [mul_le_mul_of_nonneg_right h_loc_9729 hsx.le]
    rw [add_div]
    linarith
  have h_le_1241 : Real.exp (ε * Real.log x) = x ^ ε := by rw [Real.rpow_def_of_pos hx0, mul_comm]
  have h_mem_1851 : scaled_interval_sum η (polynomial_representation_bound (fun n => Fin (D.is_admissible_complex_vector n)) (galois_coordinate_value D h_loc_4083) D.ρ) scaled_pair_sum num start =
      galois_weight_function L D h_loc_4083 η scaled_pair_sum num start := rfl
  rw [h_le_1241, h_mem_1851]
  linarith

end ExtendedRiemannHypothesis_1.siegel_family_valued_extension_condition
