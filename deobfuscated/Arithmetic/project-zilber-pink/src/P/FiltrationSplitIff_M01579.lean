import P.HomogeneousEliminationData_M64548
import P.NumberFieldCoordinateConditions_M98241
import P.PowDvdOfMemSupSpan_M16305

set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.Count_1
open Matrix Complex is_dependent_over_set

variable {g : ℕ}

theorem derivation_mul_zero_iff_projection {n : Type} (τ : WittCoordinateLift g) (Z : Matrix (power_series_order_ideal g) n ℂ) : derivation_to_triples τ * Z = 0 ↔ period_block_projection τ * Z = 0 := by
  have e1 : period_block_projection τ = fromRows (1 : WittCoordinateLift g) (0 : WittCoordinateLift g) * derivation_to_triples τ := by
    simp [period_block_projection, derivation_to_triples, fromRows_mul_fromCols]
  have e2 : derivation_to_triples τ = fromCols (1 : WittCoordinateLift g) (0 : WittCoordinateLift g) * period_block_projection τ := by
    simp [period_block_projection, derivation_to_triples, fromCols_mul_fromBlocks]
  exact ⟨fun h => by rw [e1, Matrix.mul_assoc, h, Matrix.mul_zero],
    fun h => by rw [e2, Matrix.mul_assoc, h, Matrix.mul_zero]⟩

theorem mul_period_zero_iff_complement {n : Type} (τ : WittCoordinateLift g) (Z : Matrix n (power_series_order_ideal g) ℂ) :
    Z * stacked_period_matrix τ = 0 ↔ Z * (1 - period_block_projection τ) = 0 := by
  have e0 : 1 - period_block_projection τ = fromBlocks 0 τ 0 1 := by
    rw [sub_eq_iff_eq_add, ← fromBlocks_one, period_block_projection, fromBlocks_add]
    simp
  have e1 : 1 - period_block_projection τ = stacked_period_matrix τ * fromCols (0 : WittCoordinateLift g) (1 : WittCoordinateLift g) := by
    rw [e0, stacked_period_matrix, fromRows_mul_fromCols]
    simp
  have e2 : stacked_period_matrix τ = (1 - period_block_projection τ) * fromRows (0 : WittCoordinateLift g) (1 : WittCoordinateLift g) := by
    rw [e0, stacked_period_matrix, fromBlocks_mul_fromRows]
    simp
  exact ⟨fun h => by rw [e1, ← Matrix.mul_assoc, h, Matrix.zero_mul],
    fun h => by rw [e2, ← Matrix.mul_assoc, h, Matrix.zero_mul]⟩

theorem filtration_split_iff (v : HomogeneousDerivationPolynomial g ℂ) (τ : WittCoordinateLift g) : weighted_witt_matrix_condition v τ ↔ preserves_product_and_polynomial (congruent_twisted_action_condition fun e => v e.1 e.2) (period_block_projection τ) := by
  have h : ∀ Y : upper_half_plane_relation g ℂ, derivation_to_triples τ * Y * stacked_period_matrix τ = 0 ↔ period_block_projection τ * Y * (1 - period_block_projection τ) = 0 := fun Y => by
    rw [mul_period_zero_iff_complement, Matrix.mul_assoc, derivation_mul_zero_iff_projection, Matrix.mul_assoc]
  refine forall_congr' fun Y => ?_
  rw [h, h, derivation_mul_zero_iff_projection, derivation_mul_zero_iff_projection, mul_period_zero_iff_complement, mul_period_zero_iff_complement]
  rfl

theorem exists_theta_coordinate_factorization (ha : analytic_at_of_summable_monomial_majorant) (M : ℕ) (hM : 0 < M) {K : ℕ} (w : Fin K → Fin g → ℤ)
    (hw : ∀ j a, ((2 * M : ℕ) : ℤ) ∣ w j a) {c : ℝ} (hc : 0 < c) (i : FiniteRelationWitnesses g M) :
    ∃ F : (Fin K → ℂ) → ℂ, (∀ ζ, F (matrix_intertwines_complexification ζ) = number_field_evaluation_estimate M (local_component_lifting w ζ) i) ∧
      ∀ q ∈ closure (matrix_intertwines_complexification '' {ζ | wit_100 c (local_component_lifting w ζ)}), AnalyticAt ℂ F q := by
  let a : Fin g → ℚ := fun j => -(((i (.inr j) : ℕ) : ℚ) / M)
  let b : Fin g → ℚ := fun j => ((i (.inl j) : ℕ) : ℚ) / M
  obtain ⟨F, h1, h2⟩ := IndependentResidueFamily.pow_dvd_of_mem_sup_span ha M hM w hw (fun j => ((i (.inr j) : ℕ) : ℤ))
    (fun n => ex ((∑ j, (n j + a j) * b j - (∑ j, a j * b j) / 2 : ℚ) : ℂ)) (fun n => by
      generalize (∑ j, (n j + a j) * b j - (∑ j, a j * b j) / 2 : ℚ) = x
      rw [ex, Complex.norm_exp]
      simp) c hc
  refine ⟨F, fun ζ => (h1 ζ).trans (tsum_congr fun n => ?_), h2⟩
  simp only [ex, ← Complex.exp_add]
  congr 1
  simp only [a, b, dotProduct, sub_eq_add_neg]
  push_cast
  ring

theorem prime_power_window_of_reduced_period_matrix {c : ℝ} (hc : 0 < c) {τ : WittCoordinateLift g} (h : Med_100 c τ) : Num_100 c c⁻¹ (c * c) τ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1.1, fun a b => (h5 a b).trans (by norm_num), fun m => le_trans ?_ (h4 m),
    fun a => (τ a a).im, fun a => hc.trans_le (h2 a), fun a b => ?_, fun m => (h4 m).trans_eq ?_⟩
  · rw [mul_assoc, Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_right (h2 a) (sq_nonneg _)) hc.le
  · rw [le_inv_mul_iff₀ hc]
    exact h3 a b
  · simp only [dotProduct, mulVec, Matrix.map_apply, Finset.mul_sum, mul_assoc]

theorem weighted_matrix_top (d : genus_index g → ℂ) (τ : WittCoordinateLift g) :
    weighted_witt_matrix_condition (Matrix.of fun x y => d (x, y)) τ ↔ preserves_product_and_polynomial (congruent_twisted_action_condition d) (period_block_projection τ) := filtration_split_iff _ _

theorem twisted_action_period_identity (v : HomogeneousDerivationPolynomial g ℤ) (τ : WittCoordinateLift g) :
    weighted_witt_matrix_condition (v.map (Int.cast : ℤ → ℂ)) τ ↔ preserves_product_and_polynomial (congruent_twisted_action_condition fun e => ((v e.1 e.2 : ℤ) : ℂ)) (period_block_projection τ) :=
  filtration_split_iff _ _

theorem exists_integral_power_series_model (Q : WittCoordinateLift g → Prop) (v : HomogeneousDerivationPolynomial g ℤ) (p : WittCoordinateLift g)
    (h : PowerSeriesFrobeniusLift (fun d τ => Q τ ∧ preserves_product_and_polynomial (congruent_twisted_action_condition d) (period_block_projection τ)) (fun e => v e.1 e.2) p) :
    ∃ (τ : ℂ → WittCoordinateLift g) (w : ℂ → HomogeneousDerivationPolynomial g ℂ),
      PowerSeriesIntegralModel τ ∧ DifferentiablePointGerm (exists_uniform_residue_bound w) ∧ τ 0 = p ∧ w 0 = v.map (Int.cast : ℤ → ℂ) ∧ complex_family_growth 1 (exists_uniform_residue_bound w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, (τ t ∈ exi_130 g ∧ Q (τ t)) ∧ weighted_witt_matrix_condition (w t) (τ t) := by
  obtain ⟨τ, d, h1, h2, h3, h4, h5, abv_100, h7⟩ := h
  have he : exists_uniform_residue_bound (fun t => Matrix.of fun x y => d t (x, y)) = d := rfl
  refine ⟨τ, fun t => Matrix.of fun x y => d t (x, y),
    ⟨fun q => h1 q.1 q.2, fun t ht => ⟨(h7 t ht).1, (h7 t ht).2.1⟩, h5⟩, ?_, h3, ?_, ?_,
    fun t ht => ⟨⟨⟨(h7 t ht).1, (h7 t ht).2.1⟩, (h7 t ht).2.2.1⟩,
      (weighted_matrix_top (d t) (τ t)).2 (h7 t ht).2.2.2⟩⟩
  · rw [he]
    exact h2
  · ext x y
    exact congrFun h4 (x, y)
  · rw [he]
    intro j
    obtain ⟨H, hH, hz⟩ := abv_100 (j 0) (j 1)
    refine ⟨H, hH, fun t ht => ?_⟩
    have : (fun i => d t (j i)) = ![d t (j 0), d t (j 1)] := by
      funext i
      fin_cases i <;> rfl
    rw [this]
    exact hz t ht

theorem exists_theta_polynomial_factorization (ha : analytic_at_of_summable_monomial_majorant) (M : ℕ) (hM : 0 < M) {K : ℕ} (w : Fin K → Fin g → ℤ)
    (hw : ∀ j a, ((2 * M : ℕ) : ℤ) ∣ w j a) {c : ℝ} (hc : 0 < c) (P : MvPolynomial (FiniteRelationWitnesses g M) ℂ) :
    ∃ F : (Fin K → ℂ) → ℂ, (∀ ζ, F (matrix_intertwines_complexification ζ) = MvPolynomial.eval (number_field_evaluation_estimate M (local_component_lifting w ζ)) P) ∧
      ∀ q ∈ closure (matrix_intertwines_complexification '' {ζ | wit_100 c (local_component_lifting w ζ)}), AnalyticAt ℂ F q := by
  choose F h1 h2 using exists_theta_coordinate_factorization ha M hM w hw hc
  refine ⟨fun x => MvPolynomial.eval (fun j => F j x) P, fun ζ => ?_,
    fun q hq => analytic_at_mv_polynomial_eval_1 F q (fun j => h2 j q hq) _⟩
  exact congrArg (fun x => MvPolynomial.eval x P) (funext fun j => h1 j ζ)

theorem exists_uniform_relation_bound (h0 : analytic_polynomial_comparison_1) (hch : valuation_subring_cover_condition) (ha : analytic_at_of_summable_monomial_majorant) (M : ℕ) (hM : 0 < M) {α : Type} [Fintype α]
    (β : Type) [Fintype β] (P : α → MvPolynomial (FiniteRelationWitnesses g M) ℂ) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (a : β → α → ℂ) (V : Set (WittCoordinateLift g)),
      V = {τ ∈ exi_130 g | ∀ k, ∑ i, a k i * MvPolynomial.eval (number_field_evaluation_estimate M τ) (P i) = 0} →
      ∀ (T : ℝ) (S : Finset (WittCoordinateLift g)) (v : WittCoordinateLift g → HomogeneousDerivationPolynomial g ℤ), 1 ≤ T →
      (∀ p ∈ S, p ∈ V ∧ Med_100 c p ∧ weighted_witt_matrix_condition ((v p).map (Int.cast : ℤ → ℂ)) p ∧
        ∀ a b, |(v p a b : ℝ)| ≤ T) →
      C * T ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (τ : ℂ → WittCoordinateLift g) (w : ℂ → HomogeneousDerivationPolynomial g ℂ),
        PowerSeriesIntegralModel τ ∧ DifferentiablePointGerm (exists_uniform_residue_bound w) ∧ τ 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ complex_family_growth 1 (exists_uniform_residue_bound w) ∧
          ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ V ∧ weighted_witt_matrix_condition (w t) (τ t) := by
  obtain ⟨C, hC⟩ := analytic_theta_comparison_estimate h0 hch β (fun i τ => MvPolynomial.eval (number_field_evaluation_estimate M τ) (P i)) hε (2 * M)
    (by omega) c⁻¹ hc (mul_pos hc hc)
    (fun K w hw i => exists_theta_polynomial_factorization ha M hM w hw (mul_pos hc hc) (P i))
  refine ⟨C, fun a V hV T S v hT hS hcard => ?_⟩
  have hV' : ∀ τ, τ ∈ V ↔ τ ∈ exi_130 g ∧ ∀ k, ∑ i, a k i * MvPolynomial.eval (number_field_evaluation_estimate M τ) (P i) = 0 :=
    fun τ => by rw [hV]; rfl
  obtain ⟨p, hp, p', hp', hD⟩ := hC a T S (fun p e => v p e.1 e.2) hT
    (fun p hp => ⟨prime_power_window_of_reduced_period_matrix hc (hS p hp).2.1, ((hV' p).1 (hS p hp).1).2,
      (twisted_action_period_identity (v p) p).1 (hS p hp).2.2.1, fun e => (hS p hp).2.2.2 e.1 e.2⟩) hcard
  obtain ⟨τ, w, h1, h2, h3, h4, h5, abv_100⟩ := exists_integral_power_series_model
    (fun τ => ∀ k, ∑ i, a k i * MvPolynomial.eval (number_field_evaluation_estimate M τ) (P i) = 0) (v p') p hD
  exact ⟨p, hp, p', hp', τ, w, h1, h2, h3, h4, h5, fun t ht => ⟨(hV' _).2 (abv_100 t ht).1, (abv_100 t ht).2⟩⟩

theorem siegel_polynomial_comparison (h0 : analytic_polynomial_comparison_1) (hch : valuation_subring_cover_condition) (ha : analytic_at_of_summable_monomial_majorant) : SiegelGeometry.differential_field_condition_15 := by
  intro g
  refine ⟨1, one_pos, fun M hM _ V c ε ⟨𝒯, h_arg_3353, hV⟩ hc hε => ?_⟩
  obtain ⟨n, P, hP⟩ := exists_finite_equivalent_equations {Q : MvPolynomial (FiniteRelationWitnesses g M) ℂ |
    (fun τ => MvPolynomial.eval (number_field_evaluation_estimate M τ) Q) ∈ 𝒯}
  obtain ⟨C, hC⟩ := exists_uniform_relation_bound h0 hch ha M hM (Fin n) P hc hε
  refine ⟨C, hC (fun k i => if k = i then 1 else 0) V ?_⟩
  rw [hV]
  ext τ
  refine and_congr_right fun _ => ?_
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, hP]
  refine ⟨fun h Q hQ => h _ hQ, fun h f hf => ?_⟩
  obtain ⟨k, Q, -, -, rfl⟩ := h_arg_3353 hf
  exact h Q hf

end SiegelGeometry.Count_1
