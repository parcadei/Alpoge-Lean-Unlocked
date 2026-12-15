module
public import P.ExistsJointModularModel_M48907

@[expose] public section

noncomputable section
namespace w_arith.V.weighted_order_bound.MatrixImplicationChain.derivation_coordinate_condition_1
open Filter Matrix w_arith.V.weighted_order_bound w_arith.V.weighted_order_bound.directional_derivative_nonneg_criterion w_arith.V.weighted_order_bound.is_surjective_mod_prime

theorem absolute_value_det_le_factorial_mul {r : ℕ} (w : AbsoluteValue ℚ ℝ) (N : Matrix (Fin r) (Fin r) ℚ) {B : ℝ}
    (hB : ∀ b c, w (N b c) ≤ B) : w N.det ≤ etale_solution_of_coarsening w (r.factorial : ℝ) * B ^ r := by
  have h_loc_5629 : ∀ σ : Equiv.Perm (Fin r), w (Equiv.Perm.sign σ • ∏ i, N (σ i) i) ≤ B ^ r := by
    intro σ
    have h1 : w (Equiv.Perm.sign σ • ∏ i, N (σ i) i) = w (∏ i, N (σ i) i) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [h1, map_prod]
    calc ∏ i, w (N (σ i) i) ≤ ∏ _i : Fin r, B :=
          Finset.prod_le_prod₀ (fun i _ => w.nonneg _) (fun i _ => hB _ _)
      _ = B ^ r := by simp
  rw [Matrix.det_apply]
  unfold etale_solution_of_coarsening
  split_ifs with hna
  · have eva_108 : (Finset.univ : Finset (Equiv.Perm (Fin r))).Nonempty := Finset.univ_nonempty
    rw [one_mul]
    exact (hna.apply_sum_le_sup eva_108).trans (Finset.sup'_le eva_108 _ fun σ _ => h_loc_5629 σ)
  · calc w (∑ σ : Equiv.Perm (Fin r), Equiv.Perm.sign σ • ∏ i, N (σ i) i)
        ≤ ∑ σ : Equiv.Perm (Fin r), w (Equiv.Perm.sign σ • ∏ i, N (σ i) i) := w.sum_le _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin r), B ^ r := Finset.sum_le_sum fun σ _ => h_loc_5629 σ
      _ = (r.factorial : ℝ) * B ^ r := by simp [Fintype.card_perm]

theorem absolute_value_bound_nonneg (w : AbsoluteValue ℚ ℝ) (r : ℕ) : 0 ≤ etale_solution_of_coarsening w (r.factorial : ℝ) := by
  unfold etale_solution_of_coarsening
  split_ifs <;> positivity

theorem height_bound_nonneg (𝒮 : SmoothHomogeneousPresentation) (μ : ℝ) (i : ℕ) (w : Option Nat.Primes) : 0 ≤ bound 𝒮 μ i w := by
  cases w <;> simp [bound, Real.exp_nonneg]

theorem galois_embedding_estimate (exists_finsupp_finite_place_exponents : AbsoluteValueExtensionLaws) {𝒮 : SmoothHomogeneousPresentation} (X : MonicPolynomialSystem 𝒮) (Φ : Finset X.K) {r : ℕ}
    (v : Fin r → Derivation ℚ X.K X.K) (e : Matrix (Fin r) (Fin r) 𝒮.𝔸.L) (μ : ℝ) (i : ℕ) (w : Option Nat.Primes)
    (dif_105 : 𝒮.𝔸.val i e.det = (e.map (𝒮.𝔸.val i)).det)
    (hmul : ∀ f ∈ Φ, ∀ c, 𝒮.𝔸.val i ((e *ᵥ X.derivation_eval_quotient v f) c) =
      ∑ a, 𝒮.𝔸.val i (e c a) * 𝒮.𝔸.val i (X.derivation_eval_quotient v f a))
    (h_loc_24452 : ∀ f ∈ Φ, X.parametrization_support_condition i w f → ∀ c, rational_place_norm w (𝒮.𝔸.val i ((e *ᵥ X.derivation_eval_quotient v f) c)) ≤ bound 𝒮 (-μ) i w) :
    rational_place_norm w (𝒮.𝔸.val i e.det) * hilbert_growth_and_card_bound (exists_alg_closed_valuation_extension w) (exists_complementary_rank_minor X Φ (derivation_coordinates X v) i w) ≤
      etale_solution_of_coarsening (exists_alg_closed_valuation_extension w) (r.factorial : ℝ) * bound 𝒮 (-μ) i w ^ r * 1 := by
  have hw : ∀ x, rational_place_norm w x = exists_alg_closed_valuation_extension w x := fun x => (exists_finsupp_finite_place_exponents.1 w x).symm
  have hB0 := height_bound_nonneg 𝒮 (-μ) i w
  have hR : 0 ≤ etale_solution_of_coarsening (exists_alg_closed_valuation_extension w) (r.factorial : ℝ) * bound 𝒮 (-μ) i w ^ r :=
    mul_nonneg (absolute_value_bound_nonneg _ r) (pow_nonneg hB0 r)
  rw [mul_one, dif_105, hw, hilbert_growth_and_card_bound, Real.mul_iSup_of_nonneg ((exists_alg_closed_valuation_extension w).nonneg _)]
  refine Real.iSup_le (fun f => ?_) hR
  by_cases szp_100 : ∀ b, X.parametrization_support_condition i w (f b).1
  · have hM : (Matrix.of fun b a => exists_complementary_rank_minor X Φ (derivation_coordinates X v) i w (f b) a) * (e.map (𝒮.𝔸.val i)).transpose =
        Matrix.of fun b c => 𝒮.𝔸.val i ((e *ᵥ X.derivation_eval_quotient v (f b).1) c) := by
      ext b c
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.map_apply, exists_complementary_rank_minor,
        szp_100 b, ↓reduceIte]
      rw [hmul _ (f b).2 c]
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    rw [← map_mul, show (e.map (𝒮.𝔸.val i)).det * (Matrix.of fun b a => exists_complementary_rank_minor X Φ (derivation_coordinates X v) i w (f b) a).det =
        ((Matrix.of fun b a => exists_complementary_rank_minor X Φ (derivation_coordinates X v) i w (f b) a) * (e.map (𝒮.𝔸.val i)).transpose).det by
      rw [Matrix.det_mul, Matrix.det_transpose, mul_comm], hM]
    refine absolute_value_det_le_factorial_mul (exists_alg_closed_valuation_extension w) _ fun b c => ?_
    rw [Matrix.of_apply, ← hw]
    exact h_loc_24452 _ (f b).2 (szp_100 b) c
  · obtain ⟨b, hb⟩ := not_forall.1 szp_100
    have hz : (Matrix.of fun b a => exists_complementary_rank_minor X Φ (derivation_coordinates X v) i w (f b) a).det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero b fun a => by simp [exists_complementary_rank_minor, hb]
    rw [hz, map_zero, mul_zero]
    exact hR

theorem valuation_bound_linear_combination (values : ded_100) (exists_finsupp_finite_place_exponents : AbsoluteValueExtensionLaws) (prime_absolute_value_condition_5 : normalized_derivation_height_limit) (sum : prime_abs_condition) {𝒮 : SmoothHomogeneousPresentation}
    (X : MonicPolynomialSystem 𝒮) (Φ : Finset X.K) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) (μ : ℝ) (hΦ : X.PrimePowerFiberScaling Φ)
    (wed_100 : X.SeparatedBasisData v) (hs : X.derivation_bound_condition Φ v μ) : X.compact_chart_density_gluing Φ (X.derivation_eval_quotient v) ≤ r * μ := by
  obtain ⟨e, he, h_loc_24452⟩ := hs
  obtain ⟨-, -, -, -, -, hsum, -, dif_105⟩ := values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸
  obtain ⟨hlo_168, hlim⟩ := prime_absolute_value_condition_5 𝒮 X Φ (Fin r) v r v hΦ wed_100 wed_100 rfl
  have hmul : ∀ᶠ i in 𝒮.U, ∀ f ∈ Φ, ∀ c, 𝒮.𝔸.val i ((e *ᵥ X.derivation_eval_quotient v f) c) =
      ∑ a, 𝒮.𝔸.val i (e c a) * 𝒮.𝔸.val i (X.derivation_eval_quotient v f a) := by
    refine (Filter.eventually_all_finset Φ).2 fun f _ => Filter.eventually_all.2 fun c => ?_
    filter_upwards [hsum (Fin r) Finset.univ (fun a => e c a * X.derivation_eval_quotient v f a),
      Filter.eventually_all.2 fun a => 𝒮.𝔸.val_mul (e c a) (X.derivation_eval_quotient v f a)] with i h1 h2
    rw [show (e *ᵥ X.derivation_eval_quotient v f) c = ∑ a ∈ Finset.univ, e c a * X.derivation_eval_quotient v f a from rfl, h1.1]
    exact Finset.sum_congr rfl fun a _ => h2 a
  have h_loc_20222 := Filter.eventually_all.2 h_loc_24452
  have key : X.compact_chart_density_gluing Φ (X.derivation_eval_quotient v) + (r : ℝ) * (-μ) ≤ 0 := by
    refine sum 𝒮 (fun i w => hilbert_growth_and_card_bound (exists_alg_closed_valuation_extension w) (exists_complementary_rank_minor X Φ (derivation_coordinates X v) i w)) (fun _ _ => 1)
      (X.compact_chart_density_gluing Φ (X.derivation_eval_quotient v)) 0 (-μ) (r.factorial : ℝ) r e.det he ?_ hlim ?_
    · filter_upwards [hlo_168, hmul, h_loc_20222, dif_105 (Fin r) e] with i hg hm hs hd
      refine ⟨hg.2, by simp, fun w => ⟨hg.1 w, one_pos, ?_⟩⟩
      refine galois_embedding_estimate exists_finsupp_finite_place_exponents X Φ v e μ i w hd hm fun f hf ha c => ?_
      have hb : bound 𝒮 (-μ) i w = w.elim (Real.exp (μ * 𝒮.J i)) fun _ => 1 := by
        cases w <;> simp [bound]
      rw [hb]
      exact hs c w f hf ha
    · simp
  linarith

end w_arith.V.weighted_order_bound.MatrixImplicationChain.derivation_coordinate_condition_1

namespace w_arith.V.weighted_order_bound.MatrixImplicationChain

theorem prime_absolute_value_polynomial_criterion : polynomial_relation_criterion_7 := by
  intro values exists_finsupp_finite_place_exponents prime_absolute_value_condition_5 sum 𝒮 X Φ r v μ hΦ wed_100 h_loc_24452 η hη
  let V : Set ℝ := {x | ∃ Φ', X.PrimePowerFiberScaling Φ' ∧ Φ ⊆ Φ' ∧ X.compact_chart_density_gluing Φ' (X.derivation_eval_quotient v) = x}
  have eva_108 : V.Nonempty := ⟨_, Φ, hΦ, subset_rfl, rfl⟩
  have hbdd : BddAbove V := ⟨r * μ, by
    rintro _ ⟨Φ', h1, h2, rfl⟩
    exact derivation_coordinate_condition_1.valuation_bound_linear_combination values exists_finsupp_finite_place_exponents prime_absolute_value_condition_5 sum X Φ' v μ h1 wed_100 (h_loc_24452 Φ' h1 h2)⟩
  obtain ⟨_, ⟨Φ₁, h1, h2, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup eva_108 (sub_lt_self (sSup V) hη)
  refine ⟨Φ₁, h1, h2, fun Φ' h_loc_21736 h2' => ?_⟩
  have : X.compact_chart_density_gluing Φ' (X.derivation_eval_quotient v) ≤ sSup V := le_csSup hbdd ⟨Φ', h_loc_21736, h2.trans h2', rfl⟩
  linarith

end w_arith.V.weighted_order_bound.MatrixImplicationChain
