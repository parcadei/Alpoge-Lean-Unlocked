import P.EncodingSizeBounds_M89925
import P.MemIffSupportWeightLe_M28137
import P.ExistsUniformTraceBound_M44118
import P.AevalMapSubring_M19582
import P.TruncateEqIffCoeffEq_M14500

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.ConstantTuple_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)

section chain
variable {ι κ φ : Type} {n s k : ℕ}

theorem witt_lift_step (p : ℕ) [Fact p.Prime] (r : WittCoordinateLift p κ (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n))
    (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n) (j : ℕ) :
    null p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k r τ γ U (j + 1) =
        null p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k r τ γ U j ⊔ witt_coordinate_submodule_1 p n k r τ γ U j :=
  rfl

theorem witt_coordinate_evaluation (p : ℕ) [Fact p.Prime] (r : WittCoordinateLift p κ (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n))
    (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n) (w : WittCoordinateLift p ι (PrimeLocalAnalysis.padic_matrix_set_transform p)) :
    ∀ (j : ℕ) (F : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n), F ∈ null p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k r τ γ U j →
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) w F ≠ 0 →
      ∃ i < j, ∃ G ∈ witt_coordinate_submodule_1 p n k r τ γ U i, ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) w G ≠ 0
  | 0, F, hF, eva_108 => by
    have h0 : F = 0 := (Submodule.mem_bot _).1 hF
    exact (eva_108 (by rw [h0, map_zero])).elim
  | j + 1, F, hF, eva_108 => by
    rw [witt_lift_step] at hF
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hF
    by_cases analytic_polynomial_condition_of_special_linear : ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) w b = 0
    · have ha0 : ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) w a ≠ 0 := by
        intro h; exact eva_108 (by rw [map_add, h, analytic_polynomial_condition_of_special_linear, add_zero])
      obtain ⟨i, hi, G, hG, hne_106⟩ := witt_coordinate_evaluation p r τ γ U w j a ha ha0
      exact ⟨i, Nat.lt_succ_of_lt hi, G, hG, hne_106⟩
    · exact ⟨j, Nat.lt_succ_self j, b, hb, analytic_polynomial_condition_of_special_linear⟩

end chain

section constants
private theorem growth_term_nonneg (k s j : ℕ) : 0 ≤ tot_100 k s j := by
  unfold tot_100 centralizer_commute_image assemble_modular_levels
  split_ifs
  · exact le_rfl
  · positivity

theorem assemble_modular_levels_nonneg (k : ℕ) : 0 ≤ assemble_modular_levels k := by
  unfold assemble_modular_levels; positivity

theorem place_factor_le {k s : ℕ} (hθ : 0 < period_point_functional k s) (j : ℕ) : period_point_functional k s ≤ degree_weight_2 k s j := by
  unfold degree_weight_2
  have : (0 : ℝ) ≤ ((s - j : ℕ) : ℝ) := Nat.cast_nonneg _
  exact le_mul_of_one_le_left hθ.le (by linarith)

theorem real_place_factor_le (k s j : ℕ) : period_point_functional k s ≤ polynomial_weight k s j := by
  unfold polynomial_weight
  refine le_add_of_nonneg_right (mul_nonneg ?_ (Finset.sum_nonneg fun i _ => growth_term_nonneg k s i))
  unfold centralizer_commute_image; positivity

theorem degree_weight_mono {k s i j : ℕ} (hij : i ≤ j) : degree_weight_3 k s i ≤ degree_weight_3 k s j := by
  unfold degree_weight_3
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg (growth_term_nonneg k s 1) (assemble_modular_levels_nonneg k))
  refine pow_le_pow_right₀ ?_ (by omega)
  have : 0 ≤ (k : ℝ) ^ 2 / (3 * assemble_modular_levels k) :=
      div_nonneg (sq_nonneg _) (by have := assemble_modular_levels_nonneg k; positivity)
  linarith

end constants

section count
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

theorem valuation_test_family_of_pos (hs : 0 < s) : valuation_test_family (ι := ι) (φ := φ) κ (⟨s - 1, by omega⟩ : Fin s) =
    Finset.univ := by
  ext l
  simp only [valuation_test_family, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  rcases l with m | c | automorphy_factor_pow_ne_zero_and_continuous | wei_130 | u
  · trivial
  · trivial
  · trivial
  · exact Fin.le_iff_val_le_val.2 (by have := wei_130.1.isLt; simp only; omega)
  · trivial

theorem card_relation_term_le_2 (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k) (hφ : Fintype.card φ ≤ k)
    (hn : n ≤ k) (hs : s ≤ k) : Fintype.card (RelationTerm (summand_degree ι κ φ n s)) ≤
        (4 * k ^ 2 + 2 * k + 1) * k := by
  have e : RelationTerm (summand_degree ι κ φ n s) ≃ Σ l, Fin (summand_degree ι κ φ n s l) :=
    { toFun := fun v => ⟨v.1.1, ⟨v.1.2, v.2⟩⟩
      invFun := fun x => ⟨(x.1, x.2.1), x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun l _ => Fintype.card_fin _)) ?_
  simp only [Fintype.sum_sum_type, summand_degree, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, smul_eq_mul, Fintype.card_unit, mul_one, Fintype.card_sum]
  have h1 := Nat.mul_le_mul hι hn
  have h2 := Nat.mul_le_mul hκ hn
  have h3 := Nat.mul_le_mul hs hφ
  have h4 := Nat.mul_le_mul (Nat.mul_le_mul hs hι) hn
  have h5 : k * k ≤ k * k * k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · simp [h]
    · exact Nat.le_mul_of_pos_right _ h
  nlinarith

theorem padic_height_parameter_bound {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (dep : ι → ℕ) {N : ℝ}
    (hN : 0 < N) : 0 < Module.finrank (PrimeLocalAnalysis.padic_matrix_set_transform p) (height_parameter_space p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N) := by
  rw [Subspace.dual_finrank_eq]
  have h1 : (1 : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) dep) ∈ uniform_projective_property p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N := by
    rw [mem_weighted_submodule_iff_support]
    intro a ha
    rw [support_one, Finset.mem_singleton] at ha
    subst ha
    simpa [finrank_adjoin_le_card_of_galois_labels] using hN
  exact Module.finrank_pos_iff_exists_ne_zero.2
      ⟨⟨1, h1⟩, fun h => one_ne_zero (congrArg Subtype.val h)⟩

theorem mem_weight_filtration_of_mem {ι : Type} [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) {K : Type}
    [CommRing K]
    {θ N μ : ℝ} (T : Finset ι) (hN : 0 ≤ N) (hμ : θ ≤ μ) {R : Pol_101 K dep}
    (hR : R ∈ weight_filtration p dep K 1 (θ * N)) :
    R ∈ weight_filtration_1 p dep K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) (μ * N) ∧ R ∈ weight_filtration_1 p dep K 1 (μ * N) := by
  have h_le_8814 : θ * N ≤ μ * N := mul_le_mul_of_nonneg_right hμ hN
  constructor
  · rw [mem_iff_support_weight_le]
    intro a ha
    have h1 : finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) a ≤ finrank_adjoin_le_card_of_galois_labels p 1 a :=
      adjoint_bound_mono (fun l => by unfold coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero; split_ifs <;> simp) a
    linarith [(mem_weighted_submodule_iff_support.1 hR) a ha]
  · rw [mem_iff_support_weight_le]
    intro a ha
    linarith [(mem_weighted_submodule_iff_support.1 hR) a ha]
end count

end w_arith.ConstantTuple_1
