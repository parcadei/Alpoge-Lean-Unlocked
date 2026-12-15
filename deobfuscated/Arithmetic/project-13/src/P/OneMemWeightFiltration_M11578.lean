import P.TransformMemWeightedSubmodule_M62678
import P.ExistsNonzeroIntegerSpecialization_M38878
import P.LocalSqErrorCutoffEstimate_M31250
import P.MemBinaryPadicWeightFiltrationOfLe_M64377

noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open w_arith.E.finsupp_integer_weight_compatibility (augmented_variable_index aeval_sum_eq_zero_iff exists_integral_lift_of_integer trace_projected_ad_mul_ad transform_filtered_polynomial augmented_weights weighted_polynomial_atlas_transform augmented_variable_hom IsRelativeDerivation_1)

namespace polynomial_witness_of_weight_and_ring

theorem null_of_level_le {ι κ φ : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ)
    (r : WittCoordinateLift p κ (Pol_101 K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ) (U : ℕ → φ → Pol_101 K fun _ : ι => n)
    {j m : ℕ} (hjm : j ≤ m) : null p K n k r τ γ U j ≤ null p K n k r τ γ U m := by
  induction hjm with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (le_sup_left : _ ≤ null p K n k r τ γ U _ ⊔ _)

end polynomial_witness_of_weight_and_ring

theorem polynomial_family_bound_holds_1 : polynomial_witness_of_weight_and_ring := by
  intro h_arg_1876 h_arg_12345 ι κ _ _ n s k _ _ hn hnk hs τ γ u g p _ ρ E hτ hg hρ m z' h_le_8158 h_loc_5765
  have key : ∀ j ≤ s, ∀ F ∈ weighted_poly_filtration p n k ρ u g τ γ j,
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) (fun l => m ^ exists_integral_lift_of_integer n k τ l * z' (Sum.inl l)) F = 0 := by
    intro j
    induction j with
    | zero =>
      intro _ F hF
      rw [(Submodule.mem_bot _).1 hF, map_zero]
    | succ j ih =>
      intro hj F hF
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hF
      rw [map_add, ih (by omega) a ha, zero_add]
      obtain ⟨hle, h_loc_13536⟩ := h_arg_1876 ι κ n s k hn hnk hs τ γ u g p ρ E hτ hg hρ j (by omega) b hb
      exact h_arg_12345 ι s n k hn τ p (IsRelativeDerivation_1 n k γ j) b hle m z' h_le_8158
        (h_loc_5765 _ (polynomial_witness_of_weight_and_ring.null_of_level_le p _ n (trace_projected_ad_mul_ad k) _ _ _ _ (by omega : j + 1 ≤ s) h_loc_13536))
  exact key s le_rfl

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility

end

noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
open w_arith.E.finsupp_integer_weight_compatibility (packing_parameter_bound_1 exists_integral_lift_of_integer trace_projected_ad_mul_ad level_operator_weight transform_filtered_polynomial IsRelativeDerivation_1 triple_packing_mul_cube inv_forty_mul_sixth_power diagonal_homeomorph)

private theorem coe_packing_parameter_bound (n k : ℕ) : (packing_parameter_bound_1 n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  unfold packing_parameter_bound_1
  push_cast
  ring

private theorem ceil_packing_parameter_mul_le {n k : ℕ} {x : ℝ} (hx : x ≤ (k : ℝ) ^ 2 / 4) :
    ⌈(packing_parameter_bound_1 n k : ℝ) * x⌉₊ ≤ (n + 1) * k ^ 4 := by
  apply Nat.ceil_le.2
  rw [coe_packing_parameter_bound]
  push_cast
  have hpos : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hx hpos]

private theorem relative_derivation_le {n k : ℕ} {γ : ℕ → ℝ} {i : ℕ} (hk : 1 ≤ k) (hn : n ≤ k)
    (hγ : γ i ≤ (k : ℝ) ^ 2 / 4) : IsRelativeDerivation_1 n k γ i ≤ 3 * k ^ 5 := by
  have hc := ceil_packing_parameter_mul_le (n := n) hγ
  have a1 : (n + 1) * k ^ 4 ≤ 2 * k ^ 5 := by
    calc (n + 1) * k ^ 4 ≤ (2 * k) * k ^ 4 := Nat.mul_le_mul (by omega) le_rfl
      _ = 2 * k ^ 5 := by ring
  have a2 : n * k ≤ k ^ 5 := by
    calc n * k ≤ k * k := Nat.mul_le_mul hn le_rfl
      _ = k ^ 2 := by ring
      _ ≤ k ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  unfold IsRelativeDerivation_1
  linarith

private theorem level_weight_mul_le {n k : ℕ} {γ : ℕ → ℝ} {i : ℕ} (hk : 1 ≤ k) (hn : n ≤ k)
    (h_ne_zero_669 : 0 ≤ γ i)
    (hγ : γ i ≤ (k : ℝ) ^ 2 / 4) : level_operator_weight n k * (IsRelativeDerivation_1 n k γ i : ℝ) ≤ transform_filtered_polynomial k γ i := by
  have hK : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hK0 : (k : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hlo_118 : (0 : ℝ) < (packing_parameter_bound_1 n k : ℝ) := by rw [coe_packing_parameter_bound]; positivity
  have hr0 : (0 : ℝ) ≤ (packing_parameter_bound_1 n k : ℝ) * γ i := mul_nonneg hlo_118.le h_ne_zero_669
  have hD1 : (IsRelativeDerivation_1 n k γ i : ℝ) ≤ (packing_parameter_bound_1 n k : ℝ) * γ i + ((n : ℝ) + 1) * (k : ℝ) := by
    unfold IsRelativeDerivation_1
    push_cast
    have := Nat.ceil_lt_add_one hr0
    nlinarith
  have analytic_norm_bound_eq : (IsRelativeDerivation_1 n k γ i : ℝ) ≤ 3 * (k : ℝ) ^ 5 := by
    exact_mod_cast relative_derivation_le hk hn hγ
  have hA : 1 / (packing_parameter_bound_1 n k : ℝ) * (IsRelativeDerivation_1 n k γ i : ℝ) ≤ γ i + 1 / (4 * (k : ℝ)) := by
    calc 1 / (packing_parameter_bound_1 n k : ℝ) * (IsRelativeDerivation_1 n k γ i : ℝ)
        ≤ 1 / (packing_parameter_bound_1 n k : ℝ) * ((packing_parameter_bound_1 n k : ℝ) * γ i + ((n : ℝ) + 1) * (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hD1 (by positivity)
      _ = γ i + 1 / (4 * (k : ℝ)) := by
          rw [coe_packing_parameter_bound]
          field_simp
  have hB : inv_forty_mul_sixth_power k * (IsRelativeDerivation_1 n k γ i : ℝ) ≤ 1 / (4 * (k : ℝ)) := by
    have hη : (0 : ℝ) ≤ inv_forty_mul_sixth_power k := by unfold inv_forty_mul_sixth_power; positivity
    calc inv_forty_mul_sixth_power k * (IsRelativeDerivation_1 n k γ i : ℝ) ≤ inv_forty_mul_sixth_power k * (3 * (k : ℝ) ^ 5) := mul_le_mul_of_nonneg_left analytic_norm_bound_eq hη
      _ = 3 / 40 * (1 / (k : ℝ)) := by
          unfold inv_forty_mul_sixth_power
          field_simp
      _ ≤ 1 / 4 * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 1 / (4 * (k : ℝ)) := by ring
  have key : (1 / (packing_parameter_bound_1 n k : ℝ) + inv_forty_mul_sixth_power k) * (IsRelativeDerivation_1 n k γ i : ℝ) ≤ γ i + 1 / (2 * (k : ℝ)) := by
    have h2 : 1 / (2 * (k : ℝ)) = 1 / (4 * (k : ℝ)) + 1 / (4 * (k : ℝ)) := by ring
    rw [add_mul, h2]
    linarith
  have hS : (0 : ℝ) < (diagonal_homeomorph k : ℝ) := by unfold diagonal_homeomorph; push_cast; positivity
  unfold level_operator_weight transform_filtered_polynomial
  rw [← sub_nonneg]
  have e : (γ i + 1 / (2 * (k : ℝ))) / (diagonal_homeomorph k : ℝ) - (1 / (packing_parameter_bound_1 n k : ℝ) + inv_forty_mul_sixth_power k) / (diagonal_homeomorph k : ℝ) *
      (IsRelativeDerivation_1 n k γ i : ℝ) =
      (γ i + 1 / (2 * (k : ℝ)) - (1 / (packing_parameter_bound_1 n k : ℝ) + inv_forty_mul_sixth_power k) * (IsRelativeDerivation_1 n k γ i : ℝ)) /
          (diagonal_homeomorph k : ℝ) := by ring
  rw [e]
  exact div_nonneg (by linarith) hS.le

theorem polynomial_filtration_condition_holds_2 : packing_parameter_and_degree_bounds := by
  intro ι n s k τ γ g hn hnk hτ h_le_1456
  have hk : 1 ≤ k := by omega
  have matrix_comparison_of_local_data : 0 < k := by omega
  have e : triple_packing_mul_cube n k = 12 * ((n + 1) * k ^ 5) := by unfold triple_packing_mul_cube packing_parameter_bound_1; ring
  refine ⟨fun l => ?_, fun i hi => ?_, ?_⟩
  · obtain ⟨h0, h4⟩ := hτ l
    have hr0 : (0 : ℝ) ≤ (packing_parameter_bound_1 n k : ℝ) * τ l := mul_nonneg (Nat.cast_nonneg _) h0
    refine ⟨(Nat.ceil_lt_add_one hr0).le, ?_⟩
    unfold exists_integral_lift_of_integer
    apply Nat.ceil_le.2
    rw [coe_packing_parameter_bound]
    push_cast
    have hpos : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h4 hpos]
  · obtain ⟨-, h_ne_zero_669, hγ⟩ := h_le_1456 i hi
    refine ⟨?_, ?_, level_weight_mul_le hk hnk h_ne_zero_669 hγ⟩
    · unfold IsRelativeDerivation_1
      push_cast
      linarith [Nat.le_ceil ((packing_parameter_bound_1 n k : ℝ) * γ i)]
    · have hc := ceil_packing_parameter_mul_le (n := n) hγ
      have a1 : (n + 1) * k ^ 4 ≤ (n + 1) * k ^ 5 :=
        Nat.mul_le_mul le_rfl (Nat.pow_le_pow_right matrix_comparison_of_local_data (by norm_num))
      have a2 : n * k ≤ (n + 1) * k ^ 5 := by
        apply Nat.mul_le_mul (by omega)
        calc k = k ^ 1 := (pow_one k).symm
          _ ≤ k ^ 5 := Nat.pow_le_pow_right matrix_comparison_of_local_data (by norm_num)
      rw [e]
      unfold IsRelativeDerivation_1
      linarith
  · have evr_100 : (n + 1) * k ^ 5 ≤ 2 * k ^ 6 := by
      calc (n + 1) * k ^ 5 ≤ (2 * k) * k ^ 5 := Nat.mul_le_mul (by omega) le_rfl
        _ = 2 * k ^ 6 := by ring
    have blm_100 : k ^ 6 ≤ k ^ 8 := Nat.pow_le_pow_right matrix_comparison_of_local_data (by norm_num)
    have def_100 : k ≤ k ^ 8 := by
      calc k = k ^ 1 := (pow_one k).symm
        _ ≤ k ^ 8 := Nat.pow_le_pow_right matrix_comparison_of_local_data (by norm_num)
    rw [e]
    unfold trace_projected_ad_mul_ad
    linarith

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial ConstantTuple_1 ConstantTuple_1.submodule_growth_condition
open w_arith.E.finsupp_integer_weight_compatibility (augmented_variable_index aeval_sum_eq_zero_iff augmented_variable packing_parameter_bound_1 exists_integral_lift_of_integer trace_projected_ad_mul_ad augmented_variable_weight transform_filtered_polynomial augmented_weights weighted_polynomial_atlas_transform augmented_variable_hom polynomial_relation_existence_condition mv_polynomial_presentation_condition IsRelativeDerivation_1 triple_packing_mul_cube constant_atlas_hypotheses null_of_index_le)

section Degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ}

private theorem weight_filtration_linear_combination {ω ω₁ ω₂ : L → ℝ} {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ l, ω l ≤ x * ω₁ l + y * ω₂ l) {P : Pol_101 K dep} (h₁ : P ∈ weight_filtration_1 p dep K ω₁ a)
    (h₂ : P ∈ weight_filtration_1 p dep K ω₂ b) :
    P ∈ weight_filtration_1 p dep K ω (x * a + y * b) := mem_iff_support_weight_le.2 fun m hm => by
  have e : ∀ m : Mat_100 dep, finrank_adjoin_le_card_of_galois_labels p (fun l => x * ω₁ l + y * ω₂ l) m =
      x * finrank_adjoin_le_card_of_galois_labels p ω₁ m + y * finrank_adjoin_le_card_of_galois_labels p ω₂ m := fun m => by
    induction m using Finsupp.induction_linear with
    | zero => simp [finrank_adjoin_le_card_of_galois_labels]
    | add a b ha hb => rw [support_partial_degree_add, support_partial_degree_add, support_partial_degree_add, ha, hb]; ring
    | single v c => simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single, nsmul_eq_mul]; ring
  refine (adjoint_bound_mono h m).trans ((e m).le.trans (add_le_add ?_ ?_))
  · exact mul_le_mul_of_nonneg_left (mem_iff_support_weight_le.1 h₁ m hm) hx
  · exact mul_le_mul_of_nonneg_left (mem_iff_support_weight_le.1 h₂ m hm) hy

private theorem one_mem_weight_filtration_2 {ω : L → ℝ} {x : ℝ} (hx : 0 ≤ x) :
    (1 : Pol_101 K dep) ∈ weight_filtration_1 p dep K ω x := by
  refine wef_100 hx ?_
  simpa using pow_mem_weight_filtration_4 (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0
end Degrees

private theorem derivation_degree_le {n k : ℕ} (hk : 1 ≤ k) {γ : ℕ → ℝ} {j : ℕ} (h : γ j ≤ (k : ℝ) ^ 2 / 4) :
    IsRelativeDerivation_1 n k γ j + ((n + 1) * k ^ 2 * k + n * k) ≤ triple_packing_mul_cube n k := by
  have h1 : ⌈(packing_parameter_bound_1 n k : ℝ) * γ j⌉₊ ≤ (n + 1) * k ^ 4 := Nat.ceil_le.2 (by
    refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans (le_of_eq ?_)
    rw [packing_parameter_bound_1]
    push_cast
    ring)
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ a ≤ 5, (n + 1) * k ^ a ≤ (n + 1) * k ^ 5 := fun a ha =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk ha)
  have h2 := exists_uniform_valuation_bound_of_is_algebraic 4 (by norm_num)
  have h3 := exists_uniform_valuation_bound_of_is_algebraic 3 (by norm_num)
  have h4 := exists_uniform_valuation_bound_of_is_algebraic 1 (by norm_num)
  have e : triple_packing_mul_cube n k = 12 * ((n + 1) * k ^ 5) := by rw [triple_packing_mul_cube, packing_parameter_bound_1]; ring
  have spe_100 : (n + 1) * k ^ 2 * k = (n + 1) * k ^ 3 := by ring
  have e1 : (n + 1) * k ^ 1 = n * k + k := by ring
  rw [IsRelativeDerivation_1, e, spe_100]
  omega

theorem polynomial_evaluation_identity : weighted_polynomial_comparison := by
  intro hH hΦ hR hP hB hN ι κ _ _ n s k hn integer_ring_criterion_of_saturation _ τ γ u g p _ ρ E hτ hγ hρ
  have hk : 1 ≤ k := by omega
  have hp : ((p : ℝ) ^ (n - 1)) ≠ 0 := pow_ne_zero _
      (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  obtain ⟨h_loc_14747, h_loc_10932, prime_power_coordinate_2⟩ := hN ι n s k τ γ g hn integer_ring_criterion_of_saturation hτ hγ
  have law := hH ι Unit n s k hn τ p (PrimeLocalAnalysis.padic_matrix_set_transform p)
  have phi := hΦ ι Unit n s k hn τ p (PrimeLocalAnalysis.padic_matrix_set_transform p)
  have rel := hR ι κ n s k hn integer_ring_criterion_of_saturation τ u p ρ E hτ hρ
  have height_data_reindex := hP ι κ n s k hn integer_ring_criterion_of_saturation τ u g p ρ E hτ
  have finite_prime_weights := fun j : Fin s => hB ι κ n s k hn hk τ u p ρ E j
  have h_loc_16975 : 4 * (triple_packing_mul_cube n k : ℝ) + 2 * k ≤ trace_projected_ad_mul_ad k := by exact_mod_cast prime_power_coordinate_2
  have com_109 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have inverse_matrix_relations : (0 : ℝ) ≤ triple_packing_mul_cube n k := Nat.cast_nonneg _
  generalize augmented_variable_hom (s := s) (φ := Unit) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ = Φ at phi rel height_data_reindex ⊢
  have mul : ∀ {a b : ℕ} {F G : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : augmented_variable_index ι Unit s => n},
      F ∈ weight_filtration_1 p _ _ (augmented_weights n k τ) a →
      G ∈ weight_filtration_1 p _ _ (augmented_weights n k τ) b → weighted_polynomial_atlas_transform p _ n k hn τ (a + b) (F * G) =
          weighted_polynomial_atlas_transform p _ n k hn τ a F * weighted_polynomial_atlas_transform p _ n k hn τ b G := by
    intro a b F G hF hG
    rw [weighted_polynomial_atlas_transform, mul_add]
    exact (law _ _ F G).1 (((law 0 0 F F).2.2.2.2.2.2.2.1 a).1 hF)
        (((law 0 0 G G).2.2.2.2.2.2.2.1 b).1 hG)
  have dg : ∀ (a : ℕ) {d : ℝ} {F : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : augmented_variable_index ι Unit s => n},
      F ∈ weight_filtration_1 p _ _ 1 d →
      weighted_polynomial_atlas_transform p _ n k hn τ a F ∈ weight_filtration_1 p _ _ 1 (d + a) := by
    intro a d F hF
    have := (law (p ^ (n - 1) * a) 0 F F).2.2.2.2.2.1 d hF
    rwa [Nat.cast_mul, Nat.cast_pow, mul_div_cancel_left₀ _ hp] at this
  have cof : ∀ A ∈ weight_filtration_1 p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k,
      Φ A ∈ weight_filtration_1 p _ _ (augmented_weights n k τ) ((n + 1) * k ^ 2 * k + n * k : ℕ) ∧ Φ A ∈ weight_filtration_1 p _ _ 1 (n * k) :=
          fun A hA => by
    have h2 := (phi A).2.2.1 _ _ hA (weight_filtration_linear_combination (x := ((n + 1) * k ^ 2 : ℕ))
        (Nat.cast_nonneg _) le_rfl
      (fun l => by rw [Pi.one_apply, mul_one, zero_mul, add_zero]; exact Nat.cast_le.2
                     (h_loc_14747 l).2) hA hA)
    refine ⟨wef_100 ?_ h2.1, h2.2⟩
    push_cast
    linarith
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi P h_mem_1963
  obtain ⟨d1, d2, d3⟩ := h_loc_10932 i hi
  have h_loc_9581 : (n : ℝ) * k + IsRelativeDerivation_1 n k γ i ≤ triple_packing_mul_cube n k := by exact_mod_cast d2
  have wt : Φ P ∈ weight_filtration_1 p _ _ (augmented_weights n k τ) (IsRelativeDerivation_1 n k γ i) := by
    refine wef_100 ?_ ((phi P).2.2.1 _ _ h_mem_1963.1.1
        (weight_filtration_linear_combination (Nat.cast_nonneg (packing_parameter_bound_1 n k)) zero_le_one
      (fun l => by rw [Pi.one_apply, mul_one]; exact (h_loc_14747 l).1) h_mem_1963.1.2 h_mem_1963.1.1)).1
    linarith
  have bounded_bilinear_relation_complexity := wef_100 h_loc_9581 (dg (IsRelativeDerivation_1 n k γ i) (cof P h_mem_1963.1.1).2)
  refine ⟨wt, ?_⟩
  rw [null_succ_eq_sup]
  refine Submodule.mem_sup_right ⟨⟨wef_100 (by linarith) bounded_bilinear_relation_complexity, ?_⟩,
      (Submodule.mem_iInf _).2 fun f => ?_⟩
  · have h2 : weighted_polynomial_atlas_transform p _ n k hn τ (IsRelativeDerivation_1 n k γ i) (Φ P) ∈ weight_filtration_1 p _ _ (augmented_weights n k τ) (IsRelativeDerivation_1 n k γ i) :=
      ((law 0 0 _ 0).2.2.2.2.2.2.2.1 _).2 fun a ha => le_of_eq
        ((law _ 0 (Φ P) 0).2.2.2.2.1 (((law 0 0 _ 0).2.2.2.2.2.2.2.1 _).1 wt) ha)
    have h3 := (law (p ^ (n - 1) * IsRelativeDerivation_1 n k γ i) 0 (Φ P) 0).2.2.2.2.2.2.1 0 (phi P).2.1
    have t0 : 0 ≤ w_arith.E.finsupp_integer_weight_compatibility.level_operator_weight n k := by unfold w_arith.E.finsupp_integer_weight_compatibility.level_operator_weight w_arith.E.finsupp_integer_weight_compatibility.inv_forty_mul_sixth_power; positivity
    refine wef_100 (by linarith) (weight_filtration_linear_combination (y := ∑ l, |augmented_variable_weight_1 (s := s) n k τ u l|) t0
      (Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun l => ?_) h2 h3)
    have h4 := (le_abs_self _).trans (Finset.single_le_sum (f := fun l => |augmented_variable_weight_1 (s := s) n k τ u l|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ l))
    rcases l with l | l | l
    · exact le_of_eq (by simp only [augmented_variable_weight_1, augmented_variable_weight, augmented_weights, w_arith.E.finsupp_integer_weight_compatibility.algebraic_independent_rat]; ring)
    · exact le_of_eq (by simp only [augmented_variable_weight_1, augmented_variable_weight, augmented_weights, w_arith.E.finsupp_integer_weight_compatibility.algebraic_independent_rat]; ring)
    · simpa only [augmented_weights, w_arith.E.finsupp_integer_weight_compatibility.algebraic_independent_rat, mul_zero, mul_one, zero_add] using h4
  obtain ⟨S, hS⟩ : ∃ S, S = Submodule.span _ {indexed_padic_atlas p n (block_coordinate_index_1 (ι := ι) s) g i f} ⊔
    associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (trace_projected_ad_mul_ad k) (lift_witt_polynomials p n (relativeLogHeight_1 n k τ E ρ u)) ⊔ null p
        (PrimeLocalAnalysis.padic_matrix_set_transform p) n (trace_projected_ad_mul_ad k)
      (lift_witt_polynomials p n (relativeLogHeight_1 n k τ E ρ u)) (augmented_variable_weight_1 n k τ u) (transform_filtered_polynomial k γ) (indexed_padic_atlas p n (block_coordinate_index_1 s) g) i :=
          ⟨_, rfl⟩
  have s1 : Submodule.span _ {indexed_padic_atlas p n (block_coordinate_index_1 (ι := ι) s) g i f} ⊔
    associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (trace_projected_ad_mul_ad k) (lift_witt_polynomials p n (relativeLogHeight_1 n k τ E ρ u)) ≤ S := hS ▸ le_sup_left
  have s2 : null p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (trace_projected_ad_mul_ad k) (lift_witt_polynomials p n (relativeLogHeight_1 n k τ E ρ u)) (augmented_variable_weight_1 n k τ u)
      (transform_filtered_polynomial k γ)
    (indexed_padic_atlas p n (block_coordinate_index_1 s) g) i ≤ S := hS ▸ le_sup_right
  rw [← hS]
  obtain ⟨Z, int_109⟩ : ∃ Z : Submodule (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n),
      ∀ X, X ∈ Z ↔ weighted_polynomial_atlas_transform p _ n k hn τ (triple_packing_mul_cube n k) (Φ X) ∈ S * weight_filtration_1 p _ _ 1 (2 * (triple_packing_mul_cube n k : ℝ)) :=
    ⟨(S * weight_filtration_1 p _ _ 1 (2 * (triple_packing_mul_cube n k : ℝ))).comap (({
      toFun := weighted_polynomial_atlas_transform p _ n k hn τ (triple_packing_mul_cube n k)
      map_add' := fun F G => (law _ 0 F G).2.2.1
      map_smul' := fun c F => (law _ 0 F F).2.2.2.1 c } : _ →ₗ[PrimeLocalAnalysis.padic_matrix_set_transform p] _) ∘ₗ Φ.toLinearMap),
          fun _ => Iff.rfl⟩
  have bounded_analytic_chart_of_prime : g i ≤ k := (hγ i hi).1
  have padic_complex_valuation_partial_deriv : ∀ j ≤ i, null p _ n k (lift_witt_polynomials p n ρ) τ γ (indexed_padic_atlas p n u g) j * weight_filtration_1 p _ _ 1 k ≤ Z := by
    intro j hj
    induction j with
    | zero => exact (Submodule.bot_mul _).le.trans bot_le
    | succ j h_loc_16660 =>
      rw [null_succ_eq_sup, Submodule.sup_mul]
      refine sup_le (h_loc_16660 (by omega)) (Submodule.mul_le.2 fun Q hQ A hA => (int_109 _).2 ?_)
      obtain ⟨w, hw⟩ := ih j hj (by omega) Q hQ
      have log_terms_le_fractional_powers := derivation_degree_le (n := n) hk (hγ j (by omega)).2.2
      obtain ⟨b, hb⟩ : ∃ b, triple_packing_mul_cube n k = IsRelativeDerivation_1 n k γ j + b := Nat.exists_eq_add_of_le (by omega)
      have hb' : (n : ℝ) * k + b ≤ 2 * triple_packing_mul_cube n k := by
        exact_mod_cast (show n * k + b ≤ 2 * triple_packing_mul_cube n k by omega)
      have e := mul w (wef_100 (Nat.cast_le.2 (show _ ≤ b by omega)) (cof A hA).1)
      rw [← hb] at e
      rw [map_mul, e]
      exact Submodule.mul_mem_mul (s2 (null_of_index_le p _ n _ _ _ _ _ hj hw))
          (wef_100 hb' (dg b (cof A hA).2))
  have exi_138 : P ∈ Z := by
    refine (?_ : _ ≤ Z) ((Submodule.mem_iInf _).1 h_mem_1963.2 f)
    rw [Submodule.sup_mul, Submodule.sup_mul]
    refine sup_le (sup_le ?_ ?_) (padic_complex_valuation_partial_deriv i le_rfl) <;> refine Submodule.mul_le.2 fun c hc A hA => ?_
    · obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hc
      rw [smul_mul_assoc]
      exact Z.smul_mem t ((int_109 _).2 (mul_le_mul' s1 le_rfl (height_data_reindex i hi bounded_analytic_chart_of_prime A hA).2))
    · exact (int_109 _).2 (mul_le_mul' (le_sup_right.trans s1) le_rfl (rel c hc A hA).2)
  obtain ⟨a, ha⟩ : ∃ a, triple_packing_mul_cube n k = IsRelativeDerivation_1 n k γ i + a := Nat.exists_eq_add_of_le (by omega)
  have ha' : (a : ℝ) ≤ triple_packing_mul_cube n k := Nat.cast_le.2 (by omega)
  have h_loc_5355 : (g i : ℝ) ≤ k := Nat.cast_le.2 bounded_analytic_chart_of_prime
  have e := mul wt (one_mem_weight_filtration_2 (Nat.cast_nonneg a))
  have e1 : weighted_polynomial_atlas_transform (ι := ι) (φ := Unit) (s := s) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k hn τ a 1 =
      constant_atlas_hypotheses p _ n hn ^ a := by
    rw [constant_atlas_hypotheses, ← pow_mul]
    exact (law 0 _ 0 0).2.1
  rw [← ha, mul_one, e1] at e
  rw [int_109, e] at exi_138
  obtain ⟨α, β, γ', hα, hβ, hγ', bounded_field_representation_one⟩ := (finite_prime_weights ⟨i, hi⟩).2 a (g i)
  have log_104 : indexed_padic_atlas p n (block_coordinate_index_1 (ι := ι) s) g i f = disjoint_average_norm_dist_bounds p _ _ (X (augmented_variable ⟨i, hi⟩ () 0)) ^ g i := by
    simp only [indexed_padic_atlas, block_coordinate_index_1, w_arith.E.finsupp_integer_weight_compatibility.determinant_equations_of_special_linear, hi, dite_true]
  rw [← log_104] at bounded_field_representation_one
  have hb := (finite_prime_weights ⟨i, hi⟩).1
  generalize weighted_polynomial_atlas_transform p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k hn τ (IsRelativeDerivation_1 n k γ i) (Φ P) = T at exi_138 bounded_bilinear_relation_complexity ⊢
  rw [← mul_one T, bounded_field_representation_one, mul_add, mul_add, ← mul_assoc, mul_left_comm T, mul_left_comm T]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · have := Submodule.mul_mem_mul exi_138 hα
    rw [mul_assoc S] at this
    exact mul_le_mul' le_rfl (weight_filtration_mul_le.trans (wef_100 (by linarith))) this
  · exact Submodule.mul_mem_mul (s1 (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
      (wef_100 (by linarith) (mul_mem_weight_filtration_add_2 bounded_bilinear_relation_complexity hβ))
  · exact Submodule.mul_mem_mul (s1 (Submodule.mem_sup_right hb))
        (wef_100 (by linarith) (mul_mem_weight_filtration_add_2 bounded_bilinear_relation_complexity hγ'))

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility

end

end

noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open w_arith.E.finsupp_integer_weight_compatibility (augmented_variable_index base_or_paired_fiber_index augmented_variable aeval_sum_eq_zero_iff trace_projected_ad_mul_ad augmented_witt_lift augmented_polynomial_family constant_atlas_hypotheses polynomial_criterion_holds_2 single_prime_power_weight)

private theorem constant_power_mem_submodule {σ ι : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    (m k' : ℕ)
    (hk : 1 ≤ k') (r : WittCoordinateLift p σ (Pol_101 K fun _ : ι => m + 1)) (i : σ) :
    ((r i).coeff 0) ^ p ^ m ∈ associated_submodule_2 p K (m + 1) k' r := by
  let v : RelationTerm (fun _ : σ => m + 1) := ⟨(i, 0), Nat.succ_pos m⟩
  have hsupp : (X v ^ p ^ m : Pol_101 K (fun _ : σ => m + 1)).support = {Finsupp.single v (p ^ m)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have exists_weighted_homogeneous_monic_relation := single_prime_power_weight (σ := σ) p m v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ m, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (mem_filtration_iff_support (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact exists_weighted_homogeneous_monic_relation.ge
  · refine (mem_iff_support_weight_le (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [exists_weighted_homogeneous_monic_relation]
    exact_mod_cast hk
  · simp only [AlgHom.toLinearMap_apply, map_pow, ev_variable]
    rfl

private theorem lift_weighted_polynomial_apply {ι κ : Type} (n s k : ℕ) (τ : ι → ℝ) (u : ℕ → ι) (p : ℕ) [Fact p.Prime]
    (ρ : κ → MvPolynomial ι (witt_vector_ring p)) (E : κ → ℕ) (j : Fin s) :
    lift_witt_polynomials p n (relativeLogHeight_1 n k τ E ρ u) (Sum.inr ((j, ()), 1)) =
      augmented_witt_lift (κ := Empty) (φ := Unit) (s := s) p n k τ Empty.elim (indexed_variable_family u)
          (Sum.inr ((j, ()), 1)) := by
  simp [lift_witt_polynomials, relativeLogHeight_1, augmented_witt_lift, augmented_polynomial_family]

theorem polynomial_depth_condition_holds : polynomial_depth_condition := by
  intro ι κ _ _ n s k hn hk τ u p _ ρ E j
  refine ⟨?_, fun a G => ?_⟩
  · have h_loc_3057 : 1 ≤ trace_projected_ad_mul_ad k := by
      have h_loc_9582 := Nat.one_le_pow 8 k hk
      unfold trace_projected_ad_mul_ad
      omega
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simpa only [Nat.add_sub_cancel] using
      constant_power_mem_submodule p (PrimeLocalAnalysis.padic_matrix_set_transform p) m (trace_projected_ad_mul_ad k) h_loc_3057
          (lift_witt_polynomials p (m + 1) (relativeLogHeight_1 (m + 1) k τ E ρ u))
        (Sum.inr ((j, ()), 1))
  · rw [lift_weighted_polynomial_apply]
    exact polynomial_criterion_holds_2 ι Empty Unit n s k hn τ Empty.elim (indexed_variable_family u) p j () a G

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility

end
