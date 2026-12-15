module
public import P.ExistsGaloisExponent_M77931
public import P.UltrafilterScaleOfBounds_M44372
public import P.InvariantPairApproximation_M30483
public import P.GaloisProfileBaseChangeBound_M70160
public import P.PolynomialScaleComparison_M76776
public import P.WittFiltrationFinsetProd_M08306
public import P.DividedDifferenceScaleBounds_M88444
public import P.BaseChangeWeightBound_M96030
public import P.WeightedFiberComparison_M05796
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.MeasurableIndexedTransform_M94669
public import P.PolynomialScaleBoundMono_M66613

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field
open com_125.LogarithmicBallEstimates

theorem exists_galois_exponent (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hP : galois_profile_base_change_bound L) :
    ∃ κ : ℕ, 10 ≤ κ ∧
    ∀ (w : FlatUltrafilterModel L) (ω : indexed_polynomial_family_parameter_condition) (β : L ≃ₐ[ℚ] L) (g : FiniteSetWithZeroAndFinset) (Lp m h k Y : ℕ) (ℓ S G wd : ℝ) (sc : RationalUltrascale)
      (iA is_term_binary_apply : ℕ → ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (h_loc_2624 : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) (q : σ → ℕ)
      [∀ x, NeZero (q x)],
      w.local_ball_estimate κ ω g Lp m h k Y ℓ S G wd → com_125.finite_ball_bound_condition g Lp m h ℓ wd iA is_term_binary_apply →
      sc.ω = ω → sc.n = 1 → sc.lo = Y → sc.Y ≤ 4 * Y → S ^ 3 ≤ sc.T → sc.τ ≤ local_component_lifting S → sc.e ≤ ((m : ℝ) ^ 30)⁻¹ →
      (∀ x, polynomial_scale_bound κ ω m ℓ S wd 1 (q x)) → (∀ x, Real.exp ((200 * ℓ) ^ (κ + 3)) ≤ q x) →
      (∀ x x', (h_loc_2624 x).2 = (h_loc_2624 x').2 → q x = q x') →
      ∀ J : ∀ x, w.InvariantPairApproximation sc β (q x) (g.ball_pair_weight (iA (h_loc_2624 x).1) (is_term_binary_apply (h_loc_2624 x).1)),
        w.uniform_pair_approximation J (S ^ 3)
          (∑ x, g.β * Real.exp (is_term_binary_apply (h_loc_2624 x).1 * g.η) * Real.log (q x) +
            Fintype.card σ * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ (κ + 3))
          ((m : ℝ) ^ 2)⁻¹ := by
  obtain ⟨infinite_place_bounds_1, h_ne_zero_697, h_loc_9239⟩ := polynomial_scale_comparison_1 L hP
  refine ⟨max infinite_place_bounds_1 31, le_max_of_le_right (by norm_num), ?_⟩
  intro w ω β g Lp m h k Y ℓ S G wd sc iA is_term_binary_apply σ _ _ h_loc_2624 q _ hR hE hω hn hlo hY hT hτ he contains_special_linear_2 hq h_loc_3709 J
  subst hω
  have hκ : 31 ≤ max infinite_place_bounds_1 31 := le_max_right _ _
  have h_le_6026 : infinite_place_bounds_1 ≤ max infinite_place_bounds_1 31 := le_max_left _ _
  have hR₀ := hR.mono h_ne_zero_697 h_le_6026
  obtain ⟨hS1, hw1, hm1, h_le_7570, h_le_13, h_le_734, h_le_4211, hN, submodule_independence, h_loc_15676⟩ := scale_parameter_lower_bounds hR.1 hκ
  obtain ⟨hj₁, hj₁₂, htop⟩ := divided_difference_scale_bounds hR.1
  have h_ne_zero_861 : 0 < 2 ^ h := by positivity
  have h_loc_13737 : ((2 ^ h : ℕ) : ℝ) = (2 : ℝ) ^ h := by push_cast; ring
  let a₀ : Fin (2 ^ h) := ⟨0, h_ne_zero_861⟩
  have hqa : ∀ (a α : Fin (2 ^ h)), q (h_loc_2624.symm (α, a)) = q (h_loc_2624.symm (a₀, a)) := fun a α =>
    h_loc_3709 _ _ (by simp)
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ∫ μ, ball_test_function g Lp m ℓ wd μ := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = g.ball_scale_bound Lp / 2 * Real.exp (((ball_index g Lp m ((m : ℝ) ^ 2 * wd) : ℝ) +
      log_scale_index (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) := ⟨_, rfl⟩
  have h_loc_9611 : ∀ a : Fin (2 ^ h), w.BaseChangeCompatibility sc.ω S 1
      (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) =>
        profile_sequence fun μ => (conjugate_projector_intertwining (2 ^ h) α (ball_test_function g Lp m ℓ wd μ)).toNNReal)
      β (fun α => q (h_loc_2624.symm (α, a)))
      ((2 : ℝ) ^ h * (Real.log (q (h_loc_2624.symm (a₀, a))) * I + t * (200 * ℓ) ^ infinite_place_bounds_1))
      ((m : ℝ) ^ 30)⁻¹ := by
    intro a
    have hb : polynomial_scale_bound infinite_place_bounds_1 sc.ω m ℓ S wd 1 (q (h_loc_2624.symm (a₀, a))) :=
      polynomial_scale_bound_mono hS1 hw1 hm1 h_le_6026 (contains_special_linear_2 _)
    have := h_loc_9239 w sc.ω β g Lp m h k Y (q (h_loc_2624.symm (a₀, a))) ℓ S G wd _ _ hR₀ hb hj₁ hj₁₂ htop
    rw [hI, ht]
    exact com_125.Field.Quantitative_1.LogarithmicBallEstimates.base_change_congr_modulus (funext fun α => (hqa a α).symm) this
  have h_le_170 : ∀ μ, 0 ≤ ball_test_function g Lp m ℓ wd μ := ball_scale_profile_nonneg g Lp m h_le_7570 wd
  have hI0 : 0 ≤ I := by rw [hI]; exact integral_nonneg h_le_170
  have hAI : ((2 ^ h : ℕ) : ℝ) * I ≤
      ∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (is_term_binary_apply α * g.η) + 2 * ((m : ℝ) ^ 2 * wd) := by
    rw [hI, ← setIntegral_eq_integral_of_forall_compl_eq_zero (f := ball_test_function g Lp m ℓ wd) (s := Set.Ioi (0 : ℝ))
      (fun μ hμ => ball_scale_profile_eq_zero_of_nonpos g Lp m ℓ wd (not_lt.mp hμ))]
    exact hE.2.2.1
  have h_loc_10578 : 0 ≤ ∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (is_term_binary_apply α * g.η) :=
    Finset.sum_nonneg fun α _ => mul_nonneg g.beta_condition.le (Real.exp_pos _).le
  have hU : ∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (is_term_binary_apply α * g.η) ≤
      ((2 ^ h : ℕ) : ℝ) * (1.3 * ((m : ℝ) ^ 2 * wd) * Real.exp g.η) := by
    calc ∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (is_term_binary_apply α * g.η)
        ≤ ∑ _α ∈ Finset.range (2 ^ h), 1.3 * ((m : ℝ) ^ 2 * wd) * Real.exp g.η :=
          Finset.sum_le_sum fun α hα => ((hE.1 α (Finset.mem_range.mp hα)).2.2.2.2.2)
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  obtain ⟨h_le_3142, h_arg_7921⟩ := dyadic_upper_scale_bound hR.1 hκ h_le_6026 h_loc_10578 hU
  have analytic_geometry : 0 ≤ (200 * ℓ) ^ infinite_place_bounds_1 := by positivity
  have h_loc_12953 : ∀ a : Fin (2 ^ h), (2 : ℝ) ^ h * (Real.log (q (h_loc_2624.symm (a₀, a))) * I + t * (200 * ℓ) ^ infinite_place_bounds_1) ≤
      (m : ℝ) * ℓ ^ 2 * (∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (is_term_binary_apply α * g.η) + 2 * ((m : ℝ) ^ 2 * wd)) +
        ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ infinite_place_bounds_1 := by
    intro a
    obtain ⟨hl, hlo_200, -, -⟩ := h_loc_15676 _ (contains_special_linear_2 (h_loc_2624.symm (a₀, a)))
    have h1 : Real.log (q (h_loc_2624.symm (a₀, a))) * (((2 ^ h : ℕ) : ℝ) * I) ≤
        (m : ℝ) * ℓ ^ 2 * (∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (is_term_binary_apply α * g.η) + 2 * ((m : ℝ) ^ 2 * wd)) :=
      mul_le_mul hl hAI (by positivity) (hlo_200.trans hl)
    have h2 : ((2 ^ h : ℕ) : ℝ) * (t * (200 * ℓ) ^ infinite_place_bounds_1) ≤
        ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ infinite_place_bounds_1 := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (ht ▸ htop) analytic_geometry) (by positivity)
    rw [← h_loc_13737]
    nlinarith [h1, h2]
  have h_loc_4139 : ∀ (α : ℕ), nonnegative_function_family_bound 1 (profile_sequence fun μ => (conjugate_projector_intertwining (2 ^ h) α (ball_test_function g Lp m ℓ wd μ)).toNNReal) :=
    fun α => ball_scale_profile_transform g Lp m h ℓ wd α
  have h_loc_22459 : ∀ (α i : ℕ) (μ : ℝ),
      ((profile_sequence (fun μ => (conjugate_projector_intertwining (2 ^ h) α (ball_test_function g Lp m ℓ wd μ)).toNNReal) i μ : ℝ≥0) : ℝ) ≤ 1 :=
    fun α i μ => ball_scale_weight_le_one g Lp m h ℓ wd α i μ
  have h_loc_15316 : w.EncodingSizeBounds sc.ω S 1 fun x : Fin (2 ^ h) × Fin (2 ^ h) => q (h_loc_2624.symm (x.1, x.2)) := fun x =>
    ⟨(mul_le_mul_of_nonneg_left (h_loc_15676 _ (contains_special_linear_2 _)).1 (Nat.cast_nonneg _)).trans hR.ultrascale_bounds,
      (h_loc_15676 _ (contains_special_linear_2 _)).2.2.2⟩
  have h_le_6021 : ∀ a : Fin (2 ^ h), (2 : ℝ) ^ h * (Real.log (q (h_loc_2624.symm (a₀, a))) * I + t * (200 * ℓ) ^ infinite_place_bounds_1) ≤ G :=
    fun a => (h_loc_12953 a).trans (le_trans (le_mul_of_one_le_left h_le_3142 (by exact_mod_cast Nat.one_le_two_pow)) h_arg_7921)
  have hBs : ∑ a : Fin (2 ^ h), (2 : ℝ) ^ h * (Real.log (q (h_loc_2624.symm (a₀, a))) * I + t * (200 * ℓ) ^ infinite_place_bounds_1) ≤ G := by
    refine le_trans ?_ h_arg_7921
    calc _ ≤ ∑ _a : Fin (2 ^ h), ((m : ℝ) * ℓ ^ 2 *
            (∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (is_term_binary_apply α * g.η) + 2 * ((m : ℝ) ^ 2 * wd)) +
          ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ infinite_place_bounds_1) := Finset.sum_le_sum fun a _ => h_loc_12953 a
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have height_bound_prod := FlatUltrafilterModel.BaseChangeCompatibility.witt_filtration_finset_prod (w := w) hR.ultrafilter_scale_of_bounds (n := 1) (A := 2 ^ h) h_le_13
    (s := fun _ _ α => profile_sequence fun μ => (conjugate_projector_intertwining (2 ^ h) α (ball_test_function g Lp m ℓ wd μ)).toNNReal)
    (q := fun a α => q (h_loc_2624.symm (α, a)))
    (B := fun a => (2 : ℝ) ^ h * (Real.log (q (h_loc_2624.symm (a₀, a))) * I + t * (200 * ℓ) ^ infinite_place_bounds_1))
    (e := fun _ => ((m : ℝ) ^ 30)⁻¹) h_le_6021 hBs (fun _ => h_le_4211) (fun _ _ _ α => h_loc_4139 α)
    (fun _ _ α i μ => h_loc_22459 α i μ) h_loc_15316 h_loc_9611
  have h_loc_24369 : prime_family_estimate sc.ω S 1 fun (_ : Nat.Primes) (p : Fin (2 ^ h) × Fin (2 ^ h)) =>
      profile_sequence fun μ => (conjugate_projector_intertwining (2 ^ h) p.1 (ball_test_function g Lp m ℓ wd μ)).toNNReal := by
    refine ⟨fun P _ => ⟨fun p => h_loc_4139 _, fun p i μ => (h_loc_22459 _ i μ).trans hS1⟩, ?_, fun P hP => ?_⟩
    · rw [Fintype.card_prod, Fintype.card_fin]
      have : ((2 ^ h * 2 ^ h : ℕ) : ℝ) = ((2 ^ h : ℕ) : ℝ) ^ 2 := by push_cast; ring
      rw [this]; exact h_le_13
    · have h1 : 200 * ℓ ≤ (200 * ℓ) ^ (max infinite_place_bounds_1 31) := le_self_pow₀ h_le_7570 (by omega)
      have h2 : (m : ℝ) ≤ (m : ℝ) ^ (40 * max infinite_place_bounds_1 31) := le_self_pow₀ hm1 (by omega)
      have h_mem_1121 : ℓ ≤ S := by linarith [hR.1.log_sum_identity, hR.1.bound_refl, hR.1.log_bound_3]
      simp only [Nat.cast_one, one_mul]
      exact (hR.1.log_prime_pow_le_sq P hP).trans h_mem_1121
  have hσ := com_125.Field.Quantitative_1.LogarithmicBallEstimates.base_change_of_prime_family h_loc_2624 h_loc_24369 (q := q) height_bound_prod
  intro X hX
  have : Nonempty σ := ⟨h_loc_2624.symm (a₀, a₀)⟩
  have hcard : (Fintype.card σ : ℝ) = ((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ) := by
    rw [Fintype.card_congr h_loc_2624, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hlt_103 := g.inv_sq_pos
  have hd : ∀ P ∈ sc.ω.S, ∑ x, Cone.subspace_comparison (P : ℕ) sc.n
      (profile_sequence fun μ => (conjugate_projector_intertwining (2 ^ h) (h_loc_2624 x).1 (ball_test_function g Lp m ℓ wd μ)).toNNReal)
      (g.ball_pair_weight (iA (h_loc_2624 x).1) (is_term_binary_apply (h_loc_2624 x).1)) ≤
      Real.sqrt (((2 ^ h : ℕ) : ℝ) * (2 + 4 * ((2 ^ h : ℕ) : ℝ) * g.η)) ^ 2 := by
    intro P _
    rw [hn, Real.sq_sqrt (by positivity)]
    calc _ = ∑ p : Fin (2 ^ h) × Fin (2 ^ h), Cone.subspace_comparison (P : ℕ) 1
          (profile_sequence fun μ => (conjugate_projector_intertwining (2 ^ h) p.1 (ball_test_function g Lp m ℓ wd μ)).toNNReal)
          (g.ball_pair_weight (iA p.1) (is_term_binary_apply p.1)) := Fintype.sum_equiv h_loc_2624 _ _ (fun x => rfl)
      _ = ∑ α : Fin (2 ^ h), ((2 ^ h : ℕ) : ℝ) * Cone.subspace_comparison (P : ℕ) 1
          (profile_sequence fun μ => (conjugate_projector_intertwining (2 ^ h) α (ball_test_function g Lp m ℓ wd μ)).toNNReal)
          (g.ball_pair_weight (iA α) (is_term_binary_apply α)) := by
        rw [Fintype.sum_prod_type]
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ α : Fin (2 ^ h), ((2 ^ h : ℕ) : ℝ) * ∫ μ in Set.Ioi (0 : ℝ),
          (conjugate_projector_intertwining (2 ^ h) α (ball_test_function g Lp m ℓ wd μ) - g.ball_pair_weight (iA α) (is_term_binary_apply α) 0 μ) ^ 2 / μ := by
        gcongr with α
        exact ball_pair_weight_profile_bound (P : ℕ) g Lp m h wd (by exact_mod_cast hm1) h_le_7570 α _ _
      _ = ((2 ^ h : ℕ) : ℝ) * ∑ α ∈ Finset.range (2 ^ h), ∫ μ in Set.Ioi (0 : ℝ),
          (conjugate_projector_intertwining (2 ^ h) α (ball_test_function g Lp m ℓ wd μ) - g.ball_pair_weight (iA α) (is_term_binary_apply α) 0 μ) ^ 2 / μ := by
        rw [← Finset.mul_sum]
        congr 1
        exact Fin.sum_univ_eq_sum_range (fun α => ∫ μ in Set.Ioi (0 : ℝ),
          (conjugate_projector_intertwining (2 ^ h) α (ball_test_function g Lp m ℓ wd μ) - g.ball_pair_weight (iA α) (is_term_binary_apply α) 0 μ) ^ 2 / μ) (2 ^ h)
      _ ≤ _ := mul_le_mul_of_nonneg_left hE.2.1 (by positivity)
  have hz : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ ℓ := by
    intro P hP
    rw [hn]; simp only [Nat.cast_one, one_mul]
    exact hR.1.log_prime_pow_le_sq P hP
  have h_le_7309 : S ^ 3 ≤ sc.G := hT.trans sc.cubic_splitting_bound
  have h_loc_6340 : w.extension_set_of_finset ≤ sc.T :=
    (FlatUltrafilterModel.UltrafilterScale.extension_set_le (w := w) (h := hR.ultrafilter_scale_of_bounds)).trans ((le_self_pow₀ hS1 (by norm_num)).trans hT)
  have key := w.base_change_weight_bound (sc := sc) (S := S)
    (s := fun _ x => profile_sequence fun μ => (conjugate_projector_intertwining (2 ^ h) (h_loc_2624 x).1 (ball_test_function g Lp m ℓ wd μ)).toNNReal)
    (r := Real.sqrt (((2 ^ h : ℕ) : ℝ) * (2 + 4 * ((2 ^ h : ℕ) : ℝ) * g.η))) (z := ℓ)
    (by rw [hn]; exact hσ) J (fun P _ x => by rw [hn]; exact h_loc_4139 _) (fun P x i μ => h_loc_22459 _ i μ)
    (Real.sqrt_nonneg _) hd hz hτ hS1 h_le_7309 ?_ ?_ ?_ h_loc_6340 X hX
  rotate_left
  · have hj0 : 0 < g.ball_scale_bound Lp := mul_pos g.beta_condition (Real.exp_pos _)
    have exc_101 : 0 ≤ t := by rw [ht]; positivity
    refine submodule_independence _ (Finset.sum_nonneg fun a _ => ?_) hBs
    have hlo_200 := (h_loc_15676 _ (contains_special_linear_2 (h_loc_2624.symm (a₀, a)))).2.1
    positivity
  · simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h_le_734
  · rw [hcard]; exact hN.trans hT
  have h_lt_325 : ∀ a : Fin (2 ^ h), 0 ≤ Real.log (q (h_loc_2624.symm (a₀, a))) := fun a =>
    (h_loc_15676 _ (contains_special_linear_2 (h_loc_2624.symm (a₀, a)))).2.1
  have twisted_real_part_cosine_bound : ∑ x, g.β * Real.exp (is_term_binary_apply (h_loc_2624 x).1 * g.η) * Real.log (q x) =
      ∑ a : Fin (2 ^ h), Real.log (q (h_loc_2624.symm (a₀, a))) *
        ∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (is_term_binary_apply α * g.η) := by
    rw [← Equiv.sum_comp h_loc_2624.symm, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun α => g.β * Real.exp (is_term_binary_apply α * g.η)) (2 ^ h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Equiv.apply_symm_apply, hqa a α]
    ring
  have hD : ∑ a : Fin (2 ^ h), (2 : ℝ) ^ h * (Real.log (q (h_loc_2624.symm (a₀, a))) * I + t * (200 * ℓ) ^ infinite_place_bounds_1) +
      S ^ 31 ≤ ∑ x, g.β * Real.exp (is_term_binary_apply (h_loc_2624 x).1 * g.η) * Real.log (q x) +
        Fintype.card σ * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ (max infinite_place_bounds_1 31 + 3) := by
    have e1 : ∀ a : Fin (2 ^ h), (2 : ℝ) ^ h * (Real.log (q (h_loc_2624.symm (a₀, a))) * I + t * (200 * ℓ) ^ infinite_place_bounds_1) =
        Real.log (q (h_loc_2624.symm (a₀, a))) * (((2 ^ h : ℕ) : ℝ) * I) + ((2 ^ h : ℕ) : ℝ) * (t * (200 * ℓ) ^ infinite_place_bounds_1) :=
      fun a => by rw [h_loc_13737]; ring
    have h2 : ∑ a : Fin (2 ^ h), Real.log (q (h_loc_2624.symm (a₀, a))) * (((2 ^ h : ℕ) : ℝ) * I) ≤
        ∑ a : Fin (2 ^ h), Real.log (q (h_loc_2624.symm (a₀, a))) *
          ∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (is_term_binary_apply α * g.η) +
        ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) * ℓ ^ 2 * (2 * ((m : ℝ) ^ 2 * wd))) := by
      calc _ ≤ ∑ a : Fin (2 ^ h), (Real.log (q (h_loc_2624.symm (a₀, a))) *
            ∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (is_term_binary_apply α * g.η) +
              (m : ℝ) * ℓ ^ 2 * (2 * ((m : ℝ) ^ 2 * wd))) := Finset.sum_le_sum fun a _ => by
            have hl := (h_loc_15676 _ (contains_special_linear_2 (h_loc_2624.symm (a₀, a)))).1
            have h_loc_13632 : 0 ≤ 2 * ((m : ℝ) ^ 2 * wd) := by positivity
            have hx := mul_le_mul_of_nonneg_left hAI (h_lt_325 a)
            rw [mul_add] at hx
            nlinarith [mul_le_mul_of_nonneg_right hl h_loc_13632]
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h3 := dyadic_scale_product_bound hR.1 hκ h_le_6026 (ht ▸ htop)
    rw [twisted_real_part_cosine_bound, hcard, Finset.sum_congr rfl (fun a _ => e1 a), Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith [h2, h3]
  refine FlatUltrafilterModel.WeightedFiberEstimate.mono w key le_rfl hD ?_
  rw [hcard, Real.sq_sqrt (by positivity), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact sqrt_dyadic_error_bound hR.1 hκ he

end com_125.Field.Quantitative_1
