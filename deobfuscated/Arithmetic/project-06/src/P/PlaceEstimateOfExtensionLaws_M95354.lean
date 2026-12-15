import P.ExistsLocalReconstruction_M75123
import P.BoundLeBoundProd_M77788
import P.FiniteSupportAndLogSumBound_M60101
import P.AbsoluteValueExtensionLaws_M08817
import P.PlaceCompatibilityHolds_M83589
import P.FormalRelationOfSectionGerm_M58586
import P.DerivationVanishesOfEmptySupport_M80057
import P.FieldErrorEstimate_M44786

noncomputable section
namespace w_arith.HeightOneArithmetic
open NumberField Module w_arith.V.EffectiveForm_1 w_arith.MonotoneChainCompleteness

def local_divisor_section_condition {k : Type} [Field k] [NumberField k] {V : ProperIntegralVariety k} {q s : ℕ} (𝒜 : V.PolynomialReconstructionConditions q s) (D : V.CartierDivisor)
    (f : Fin (q + 1) → V.K) (l : V.local_model) (M N : ℕ+) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.FieldValuedPoint F) (w : Place_1 F) (i : Fin (q + 1)),
    P.pt ∈ (𝒜.U i).1 → P.pt ∉ D.log_has_finite_support_of_finite_ne_one → (∀ j, w.norm (P.value_1 (𝒜.t i j)) ≤ w.bound M) →
      |l F P w + Real.log (w.norm (P.value_1 (f i)))| ≤ Real.log (w.bound N)

def weierstrass_reduction_hypothesis_3 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : ProperIntegralVariety k) (q s : ℕ) (𝒜 : V.PolynomialReconstructionConditions q s) (D : V.CartierDivisor)
    (f : Fin (q + 1) → V.K) (l : V.local_model) (M : ℕ+), D.divisor_place_condition l → (∀ i, D.regular_on_affine (𝒜.U i) (f i)) →
      ∃ N, ∀ N', local_divisor_section_condition 𝒜 D f l M (N * N')

def uniform_error_condition_for_place_estimates (G : ℕ → ℕ) (e : ℕ → ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g j : ℕ) (k : Type) [Field k] [NumberField k] (V : ProperIntegralVariety k) (q s : ℕ) (𝒜 : V.PolynomialReconstructionConditions q s) (K D A : V.CartierDivisor)
    (φ : V.K) (κ h a : Fin (q + 1) → V.K) (m : ℕ) (σ : Fin (V.dim + 1) → V.K), 𝒜.Pol_100 g →
    K.is_admissible_volume_form (φ • ProperIntegralVariety.plucker_coordinates 𝒜.τ) → Alg_102 g 𝒜.τ φ → (∀ i, 𝒜.IntegralMonicRelation g K i (κ i)) →
    D.vojta_conjecture_for_places → (∀ i, 𝒜.IntegralMonicRelation g D i (h i)) →
    A.divisor_coordinate_condition m σ → m ≤ g → (∀ l, Alg_102 g 𝒜.τ (σ l)) → (∀ i, 𝒜.IntegralMonicRelation g A i (a i)) →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.FieldValuedPoint F), (∀ i, P.pt ∈ (𝒜.U i).1) →
    P.pt ∉ K.log_has_finite_support_of_finite_ne_one → P.pt ∉ D.log_has_finite_support_of_finite_ne_one → P.pt ∉ A.log_has_finite_support_of_finite_ne_one →
    Exceptional_1 (G g) (P.value_1 ∘ 𝒜.τ) ∨ Exceptional_1 (e g j (finrank ℚ F)) (P.value_1 ∘ 𝒜.τ) ∨
    ∀ (h_loc_24946 number_field_log_bound legendre_parameter : V.local_model) (S : Finset (Place_1 k)) (N R : ℕ+), local_divisor_section_condition 𝒜 K κ h_loc_24946 (counting_profile_condition_factorial (G g)) N →
      local_divisor_section_condition 𝒜 D h number_field_log_bound (counting_profile_condition_factorial (G g)) N → local_divisor_section_condition 𝒜 A a legendre_parameter (counting_profile_condition_factorial (G g)) N →
      (∀ v ∈ S, v.norm ((R : ℕ) : k) ≠ 1) →
      h_loc_24946.height_1 P + number_field_log_bound.height_1 P ≤ number_field_log_bound.ideal_sheaf_height P S + 1 / (j + 1) * legendre_parameter.height_1 P +
        err g j (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank k F +
          finrank ℚ k * (8 * Real.log (N : ℕ) + 2 * Real.log (R : ℕ))

theorem weierstrass_reduction_hypothesis_holds : weierstrass_reduction_hypothesis_3 := fun k _ _ V q s 𝒜 D f l M hl hf => by
  obtain ⟨N, hN⟩ := number_field_valuation_product_condition.regular_family_divisor_bound absolute_value_extension_laws_1 (valuation_extension_condition_holds_5 absolute_value_extension_laws_1
    (place_compatibility_holds absolute_value_extension_laws_1) clear_local_denominators) 𝒜 D l f hl hf M
  refine ⟨N, fun N' F _ _ _ P w i hU hD hb => (hN F P w i hU hD hb).trans ?_⟩
  have B := (absolute_value_extension_laws_1 F).2.1 w
  have pos : 0 < w.bound N := one_pos.trans_le (B N N').1
  refine Real.log_le_log pos ?_
  rw [(B N N').2.1]
  exact le_mul_of_one_le_right pos.le (B N' N).1

theorem place_estimate_of_extension_laws {α : Type} {b n complex_function_space specialize_bivariate_coeffs_2 transformed_component h_loc_24946 number_field_log_bound legendre_parameter : α → ℝ} {B C E ε : ℝ} (q : α → Prop)
    (mab_100 : ∀ l f : α → ℝ, f.support.Finite → (∀ w, |l w - f w| ≤ b w) → |∑ᶠ w, l w - ∑ᶠ w, f w| ≤ B)
    (hn : ∀ w, 0 ≤ n w) (h₀ : 0 ≤ ε) (h₁ : ε ≤ 1) (weighted_product_le_of_bounds : ∀ T : Finset α, (∀ w ∈ T, ¬ q w) → ∑ w ∈ T, n w ≤ C)
    (hK : complex_function_space.support.Finite ∧ ∀ w, |h_loc_24946 w - complex_function_space w| ≤ b w) (hD : specialize_bivariate_coeffs_2.support.Finite ∧ ∀ w, |number_field_log_bound w - specialize_bivariate_coeffs_2 w| ≤ b w)
    (hA : transformed_component.support.Finite ∧ ∀ w, |legendre_parameter w - transformed_component w| ≤ b w)
    (H : ∀ T : Finset α, ∑ᶠ w, complex_function_space w + ∑ᶠ w, specialize_bivariate_coeffs_2 w ≤
      (∑ᶠ (w : α) (_ : w ∉ T), min (specialize_bivariate_coeffs_2 w) (n w)) + ∑ w ∈ T, n w + ε * ∑ᶠ w, transformed_component w + E) :
    ∑ᶠ w, h_loc_24946 w + ∑ᶠ w, number_field_log_bound w ≤ (∑ᶠ (w : α) (_ : q w), min (number_field_log_bound w) (n w)) + ε * ∑ᶠ w, legendre_parameter w + E + (4 * B + C) := by
  classical
  have main := H (hD.1.toFinset.filter fun w => ¬ q w)
  have sta_101 : (∑ᶠ (w : α) (_ : w ∉ hD.1.toFinset.filter fun w => ¬ q w), min (specialize_bivariate_coeffs_2 w) (n w)) =
      ∑ᶠ (w : α) (_ : q w), min (specialize_bivariate_coeffs_2 w) (n w) := finsum_congr fun w => by
    by_cases zero : specialize_bivariate_coeffs_2 w = 0
    · simp [zero, min_eq_left (hn w)]
    · simp [zero]
  have count := mab_100 (fun w => ∑ᶠ _ : q w, min (number_field_log_bound w) (n w)) (fun w => ∑ᶠ _ : q w, min (specialize_bivariate_coeffs_2 w) (n w))
    (hD.1.subset fun w hw zero => hw (by simp [zero, min_eq_left (hn w)])) fun w => by
      by_cases hq : q w
      · simp only [hq, finsum_true]
        exact (abs_min_sub_min_le_max _ _ _ _).trans (by simpa using hD.2 w)
      · simpa [hq] using (abs_nonneg _).trans (hD.2 w)
  have K := abs_le.1 (mab_100 _ _ hK.1 hK.2)
  have D := abs_le.1 (mab_100 _ _ hD.1 hD.2)
  have A := abs_le.1 (mab_100 _ _ hA.1 hA.2)
  have T := weighted_product_le_of_bounds (hD.1.toFinset.filter fun w => ¬ q w) fun w hw => (Finset.mem_filter.1 hw).2
  have A' : ε * (∑ᶠ w, transformed_component w - ∑ᶠ w, legendre_parameter w) ≤ B :=
    (mul_le_mul_of_nonneg_left (by linarith [A.1]) h₀).trans (mul_le_of_le_one_left (by linarith [A.1, A.2]) h₁)
  rw [sta_101] at main
  linarith [K.2, D.2, (abs_le.1 count).1]

theorem unit_family_place_bound {F ι : Type} [Field F] [NumberField F] [Finite ι] (x : ι → F) (c : Place_1 F → ι) :
    (fun w : Place_1 F => -Real.log (w.norm (x (c w)))).support.Finite := by
  have one (y : F) : {w : Place_1 F | Real.log (w.norm y) ≠ 0}.Finite := by
    by_cases zero : y = 0
    · refine Set.finite_empty.subset fun w hw => hw ?_
      rw [((absolute_value_extension_laws_1 F).1 w y y).2.2.2.1.2 zero, Real.log_zero]
    · exact ((absolute_value_extension_laws_1 F).2.2.1 y zero).1.subset fun w hw e => hw (by rw [e, Real.log_one])
  exact (Set.finite_iUnion fun i => one (x i)).subset fun w hw => Set.mem_iUnion.2 ⟨c w, neg_ne_zero.1 hw⟩

theorem max_inv_ne_one {x : ℝ} (pos : 0 < x) (h : x < 1 ∨ x⁻¹ < 1) : max x x⁻¹ ≠ 1 := by
  rcases h with h | h
  · exact (lt_max_of_lt_right ((one_lt_inv₀ pos).2 h)).ne'
  · exact (lt_max_of_lt_left ((inv_lt_one₀ pos).1 h)).ne'

theorem bound_ne_one_of_extension {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] {w : Place_1 F}
    {v : Place_1 k} (above : w.height_one_prime_extension_condition v) {R : ℕ+} (h : v.norm ((R : ℕ) : k) ≠ 1) : w.bound R ≠ 1 := by
  obtain ⟨-, inv, nonneg, zero, -⟩ := (absolute_value_extension_laws_1 F).1 w ((R : ℕ) : F) 0
  refine max_inv_ne_one (nonneg.lt_of_ne' fun e => Nat.cast_ne_zero.2 R.ne_zero (zero.1 e)) ?_
  refine (lt_or_gt_of_ne h).imp (fun lt => ?_) fun lt => ?_
  · simpa only [map_natCast] using (above _).2 lt
  · have small : v.norm ((R : ℕ) : k)⁻¹ < 1 := by
      rw [((absolute_value_extension_laws_1 k).1 v _ 0).2.1]
      exact inv_lt_one_of_one_lt₀ lt
    simpa only [map_inv₀, map_natCast, inv] using (above _).2 small

theorem field_bound_of_vojta {G : ℕ → ℕ} {e : ℕ → ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℕ → ℝ → ℝ} (exists_integral_tuple_of_valuation_bounds : vojta_conjecture G)
    (bound : field_approximation_error_bound e err) : uniform_error_condition_for_place_estimates G e err := by
  intro g j k _ _ V q s 𝒜 K D A φ κ h a m σ size h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ F _ _ _ P all h_loc_11699 h_loc_19214 h_loc_8220
  refine (exists_integral_tuple_of_valuation_bounds g k V q s 𝒜 size F P all).imp_right fun small => ?_
  refine (bound g j k V q s 𝒜 K D A φ κ h a m σ size h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ F P all).imp_right ?_
  intro H h_loc_24946 number_field_log_bound legendre_parameter S N R map_affine_points packing_count image_mem_of_dual_frames unit
  choose c hc using number_field_valuation_product_condition.exists_local_reconstruction 𝒜 P ⟨0, all 0⟩
  have close {E : V.CartierDivisor} {f : Fin (q + 1) → V.K} {l : V.local_model} (hl : local_divisor_section_condition 𝒜 E f l (counting_profile_condition_factorial (G g)) N)
      (off : P.pt ∉ E.log_has_finite_support_of_finite_ne_one) : (fun w : Place_1 F => -Real.log (w.norm (P.value_1 (f (c w))))).support.Finite ∧
        ∀ w, |l F P w - -Real.log (w.norm (P.value_1 (f (c w))))| ≤ Real.log (w.bound N) :=
    ⟨unit_family_place_bound (fun i => P.value_1 (f i)) c, fun w => by
      rw [sub_neg_eq_add]
      exact hl F P w (c w) (all _) off (small w _ (hc w))⟩
  have main := place_estimate_of_extension_laws (b := fun w : Place_1 F => Real.log (w.bound N)) (n := fun w => w.log_residue_norm)
    (C := 2 * finrank ℚ F * Real.log (R : ℕ)) (ε := 1 / (j + 1)) (fun w => ∀ v ∈ S, ¬ w.height_one_prime_extension_condition v)
    (fun l f hf hl => (number_field_valuation_product_condition.finite_support_and_log_sum_bound absolute_value_extension_laws_1 N l f hf hl).2)
    (fun w => ((absolute_value_extension_laws_1 F).2.1 w N N).2.2.1) (by positivity)
    (div_le_one_of_le₀ (by simp) (by positivity))
    (fun T hT => (Finset.sum_le_sum fun w hw => by
      obtain ⟨v, wed_100, above⟩ : ∃ v ∈ S, w.height_one_prime_extension_condition v :=
        by_contra fun no => hT w hw fun v wed_100 above => no ⟨v, wed_100, above⟩
      exact ((absolute_value_extension_laws_1 F).2.1 w R R).2.2.2 (bound_ne_one_of_extension above (unit v wed_100))).trans
        (number_field_valuation_product_condition.sum_log_place_bounds_le absolute_value_extension_laws_1 R T))
    (close map_affine_points h_loc_11699) (close packing_count h_loc_19214) (close image_mem_of_dual_frames h_loc_8220) fun T => H c T hc
  have pos : (0 : ℝ) < finrank k F := Nat.cast_pos.2 finrank_pos
  have tower_1 : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by
    rw [← Nat.cast_mul, finrank_mul_finrank]
  unfold ProperIntegralVariety.local_model.height_1 ProperIntegralVariety.local_model.ideal_sheaf_height
  rw [← add_div, div_le_iff₀ pos]
  refine main.trans_eq ?_
  generalize err g j (finrank ℚ F) _ = E
  rw [tower_1]
  field_simp
  ring

end w_arith.HeightOneArithmetic
