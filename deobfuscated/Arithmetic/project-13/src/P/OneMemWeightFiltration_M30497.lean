import P.ExistsAlgClosedValuationExtension_M93706
import P.WittInverseCoeffClearingCondition_M62833

noncomputable section
namespace w_arith.FixedDegree_1.arithmetic_polynomial_system
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.cartier_image_condition w_arith.AllDegreesForm_1
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule)
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

namespace polynomial_interpolation_condition
open w_arith.V.is_adapted_family.WittBaseChange w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound

variable {p : ℕ} [Fact p.Prime]

theorem eval_mem_witt_filtration {ι : Type} {n : ℕ} (hn : 0 < n) (F : MvPolynomial ι (padic_matrix_set_transform p)) :
    disjoint_average_norm_dist_bounds p (fun _ : ι => n) (padic_matrix_set_transform p) F ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 F.totalDegree := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simpa using mem_weight_filtration_of_total_degree (p := p) (K := padic_matrix_set_transform p) m F 1 1 zero_le_one
      (fun _ _ => le_rfl)

theorem padic_ghost_map_relation {α : Type} {n : ℕ} (hn : 0 < n) (P : MvPolynomial α (witt_vector_ring p)) :
    (witt_vector_mv_polynomial_eval p (padic_matrix_set_transform p) (exists_universal_support_polynomial p (fun _ : α => n) (padic_matrix_set_transform p)) P).coeff 0 ^ p ^ (n - 1) =
      disjoint_average_norm_dist_bounds p (fun _ : α => n) (padic_matrix_set_transform p) (map (witt_ghost_component_1 (padic_matrix_set_transform p) (n - 1)) P) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := witt_eval_rename (p := p) (K := padic_matrix_set_transform p) m (id : α → α) P
  rw [rename_id, ghost_component_eq_coeff_zero_pow] at h
  rw [Nat.add_sub_cancel]
  exact h

theorem padic_transform_bounds {α β κ : Type} {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k)
    (den : MvPolynomial α (witt_vector_ring p))
    (num : β → MvPolynomial α (witt_vector_ring p)) (ρ : κ → MvPolynomial α (witt_vector_ring p)) :
    disjoint_average_norm_dist_bounds p (fun _ : (α ⊕ β) ⊕ Bool => n) (padic_matrix_set_transform p) (X (.inr true)) -
            (1 + disjoint_average_norm_dist_bounds p (fun _ : (α ⊕ β) ⊕ Bool => n) (padic_matrix_set_transform p) (X (.inr false)) *
              disjoint_average_norm_dist_bounds p (fun _ : (α ⊕ β) ⊕ Bool => n) (padic_matrix_set_transform p)
                (rename (Sum.inl ∘ Sum.inl) (map (witt_ghost_component_1 (padic_matrix_set_transform p) (n - 1)) den))) ∈
      associated_submodule_2 p (padic_matrix_set_transform p) n k (fun i => eval₂ (WittVector.map C)
          (exists_universal_support_polynomial p (fun _ : (α ⊕ β) ⊕ Bool => n) (padic_matrix_set_transform p))
        (graph_equations den num ρ i)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := witt_relation_mem_submodule (p := p) (K := padic_matrix_set_transform p) m k hk (graph_equations den num ρ) (fun _ => id) none
  simp only [graph_equations, rename_id, map_sub, map_add, map_one, map_mul, map_X, map_rename] at h
  rw [Nat.add_sub_cancel]
  exact h

theorem split {R : Type} [CommRing R] (B S C U w D : R) (E g : ℕ) (h1 : (1 - U) * S = 1 - U ^ g)
    (h2 : 1 - (1 - U ^ g) ^ E = U ^ g * C) :
    B = D ^ E * B * (S ^ E * w ^ E) + ((1 - U) ^ E - (w * D) ^ E) * (S ^ E * B) + U ^ g *
        (C * B) := by
  have h_loc_1896 : (1 - U) ^ E * S ^ E = (1 - U ^ g) ^ E := by rw [← mul_pow, h1]
  linear_combination (-B) * h_loc_1896 + B * h2

end polynomial_interpolation_condition

namespace Data_1
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : Data_1 p α β κ)

open w_arith.V.is_adapted_family.WittBaseChange w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound polynomial_interpolation_condition in
theorem weight_filtration_substitution_1 {j E K : ℕ} (hj : j % 3 ≠ 1) (hE : E ≤ D.c) (hK : K ≤ 2 * D.c ^ 2)
    {B : AnalyticCoordinateData (padic_matrix_set_transform p) D.n ((α ⊕ β) ⊕ Bool)} (hB : B ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 D.c)
    (h_mem_510 : B ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) D.τ D.c)
    (h : D.relation_term_substitution D.padic_coordinate_data ^ E * B ∈ (D.exp_bound_of_based_comparison j ⊔ D.analytic_coordinate_submodule) * weight_filtration_1 p _ (padic_matrix_set_transform p) 1 K) :
    B ∈ D.exp_bound_of_based_comparison (j + 1) := by
  classical
  have hlo_110 := D.four_le_weight_parameter
  have h_loc_24255 := D.four_mul_square_le
  have h_le_2560 : D.N + 1 ≤ D.c := by
    have h0 := D.degree_expression_le_cutoff
    have h1 : D.N + 1 ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.length_height_power_bound + D.n * D.N + D.N +
        1 := by omega
    exact h1.trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos D.t)).trans h0)
  have hn := D.cast_index_pos
  have val_151 : 1 ≤ D.k' := by nlinarith
  have h_loc_15479 : (4 : ℝ) ≤ D.c := by exact_mod_cast hlo_110
  have h_loc_15818 : 4 * (D.c : ℝ) ^ 2 ≤ D.k' := by exact_mod_cast h_loc_24255
  have h_loc_3017 : (E : ℝ) ≤ D.c := by exact_mod_cast hE
  have h_loc_5254 : (K : ℝ) ≤ 2 * (D.c : ℝ) ^ 2 := by exact_mod_cast hK
  have h_loc_19003 : (D.N : ℝ) + 1 ≤ D.c := by exact_mod_cast h_le_2560
  have h_loc_1940 : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have lie_103 : (0 : ℝ) ≤ D.N := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  set general_linear_norm_condition := disjoint_average_norm_dist_bounds p (fun _ : (α ⊕ β) ⊕ Bool => D.n) (padic_matrix_set_transform p) (X (.inr true)) with h_mem_1589
  set norm_bound_operator_action := disjoint_average_norm_dist_bounds p (fun _ : (α ⊕ β) ⊕ Bool => D.n) (padic_matrix_set_transform p) (X (.inr false)) with hab
  set g := D.c + 1 with hg
  set S := ∑ i ∈ Finset.range g, general_linear_norm_condition ^ i with hS
  set C := ∑ i ∈ Finset.range E, (1 - general_linear_norm_condition ^ g) ^ i with hC
  have h_loc_20842 : D.relation_term_substitution D.padic_coordinate_data = disjoint_average_norm_dist_bounds p (fun _ : (α ⊕ β) ⊕ Bool => D.n) (padic_matrix_set_transform p)
      (rename (Sum.inl ∘ Sum.inl) (map (witt_ghost_component_1 (padic_matrix_set_transform p) (D.n - 1)) D.den)) := by
    rw [relation_term_substitution, padic_coordinate_data, padic_ghost_map_relation hn]
    exact (D.cartier_image_condition_1 _ (Sum.inl_injective.comp Sum.inl_injective)).2.2.2.1 _
  have hrel : general_linear_norm_condition - (1 + norm_bound_operator_action * D.relation_term_substitution D.padic_coordinate_data) ∈ D.analytic_coordinate_submodule := by
    rw [h_loc_20842]
    exact padic_transform_bounds hn val_151 D.den D.num D.ρ
  have hX1 : ∀ l, disjoint_average_norm_dist_bounds p (fun _ : (α ⊕ β) ⊕ Bool => D.n) (padic_matrix_set_transform p) (X l) ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 1 :=
      fun l => by
    simpa using eval_mem_witt_filtration (p := p) hn (X l : MvPolynomial ((α ⊕ β) ⊕ Bool) (padic_matrix_set_transform p))
  have hDN : D.relation_term_substitution D.padic_coordinate_data ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 D.N := by
    rw [h_loc_20842]
    refine constant_depth_weight_filtration_mono_1 ?_ (eval_mem_witt_filtration hn _)
    exact_mod_cast (totalDegree_rename_le _ _).trans ((bivariate_total_degree_map_le _ D.den).trans D.denominator_bound_1)
  have hUg : general_linear_norm_condition ^ g ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 g := by
    simpa using pow_mem_weight_filtration_4 (hX1 (.inr true)) g
  have h_mem_2392 : S ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 g := by
    refine Submodule.sum_mem _ fun i hi => constant_depth_weight_filtration_mono_1 ?_ (pow_mem_weight_filtration_4 (hX1 (.inr true)) i)
    have : (i : ℝ) ≤ g := by exact_mod_cast (Finset.mem_range.1 hi).le
    linarith
  have h_mem_990 : C ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 (E * g) := by
    have hY : 1 - general_linear_norm_condition ^ g ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 g := sub_mem (one_mem_weight_filtration_zero_1 (by positivity)) hUg
    refine Submodule.sum_mem _ fun i hi => constant_depth_weight_filtration_mono_1 ?_ (pow_mem_weight_filtration_4 hY i)
    have : (i : ℝ) ≤ E := by exact_mod_cast (Finset.mem_range.1 hi).le
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have h1U : 1 - general_linear_norm_condition ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 D.c :=
    sub_mem (one_mem_weight_filtration_zero_1 (by positivity)) (constant_depth_weight_filtration_mono_1 (by linarith) (hX1 _))
  have h_mem_1693 : -norm_bound_operator_action * D.relation_term_substitution D.padic_coordinate_data ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 D.c :=
    constant_depth_weight_filtration_mono_1 (by linarith) (mul_mem_weight_filtration_add_2 (neg_mem (hX1 (.inr false))) hDN)
  have h_loc_23712 : ((g : ℕ) : ℝ) = D.c + 1 := by rw [hg]; push_cast; ring
  have e1 : (1 - general_linear_norm_condition) * S = 1 - general_linear_norm_condition ^ g := by
    have := geom_sum_mul general_linear_norm_condition g
    linear_combination (-1 : AnalyticCoordinateData (padic_matrix_set_transform p) D.n ((α ⊕ β) ⊕ Bool)) * this
  have e2 : 1 - (1 - general_linear_norm_condition ^ g) ^ E = general_linear_norm_condition ^ g * C := by
    have := geom_sum_mul (1 - general_linear_norm_condition ^ g) E
    rw [← hC] at this
    linear_combination this
  have mat_106 : D.exists_alg_closed_valuation_extension j = .inr true := by simp [exists_alg_closed_valuation_extension, hj]
  have hex : D.exists_polynomial_gl_curve_of_nilpotent j = D.c + 1 := by simp [exists_polynomial_gl_curve_of_nilpotent, hj]
  have noe_100 : D.bound j = D.c := by simp [bound, hj]
  unfold exp_bound_of_based_comparison weighted_poly_filtration
  refine w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound.weight_filtration_estimate_1 (constant_depth_weight_filtration_mono_1 ?_ hB) (by rw [noe_100]; exact h_mem_510) fun _ => ?_
  · have : (D.c : ℝ) ≤ 4 * (D.c : ℝ) ^ 2 := by nlinarith
    linarith
  show B ∈ (Submodule.span (padic_matrix_set_transform p) {disjoint_average_norm_dist_bounds p _ (padic_matrix_set_transform p) (X (D.exists_alg_closed_valuation_extension j)) ^ D.exists_polynomial_gl_curve_of_nilpotent j} ⊔ D.analytic_coordinate_submodule ⊔
      D.exp_bound_of_based_comparison j) *
    weight_filtration_1 p _ (padic_matrix_set_transform p) 1 D.k'
  rw [mat_106, hex, split B S C general_linear_norm_condition (-norm_bound_operator_action) (D.relation_term_substitution D.padic_coordinate_data) E g e1 e2]
  refine add_mem (add_mem ?_ ?_) ?_
  ·
    have h3 := mul_mem_mul_weight_filtration h (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 h_mem_2392 E) (pow_mem_weight_filtration_4 (neg_mem (hX1 (.inr false))) E))
    refine mem_mul_weight_filtration_mono_1 (sup_le le_sup_right (le_sup_right.trans le_sup_left)) ?_ h3
    rw [h_loc_23712]
    nlinarith
  ·
    have hxy : (1 - general_linear_norm_condition) - -norm_bound_operator_action * D.relation_term_substitution D.padic_coordinate_data ∈ D.analytic_coordinate_submodule := by
      have := neg_mem hrel
      convert this using 1
      ring
    have h3 := mul_mem_mul_weight_filtration (pow_sub_pow_mem_weight_filtration (by positivity) h1U h_mem_1693 hxy E)
        (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 h_mem_2392 E) hB)
    refine mem_mul_weight_filtration_mono_1 (le_sup_right.trans le_sup_left) ?_ h3
    rw [h_loc_23712]
    nlinarith
  ·
    have hCB := mul_mem_weight_filtration_add_2 h_mem_990 hB
    refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.mem_span_singleton_self _))) (constant_depth_weight_filtration_mono_1 ?_ hCB)
    rw [h_loc_23712]
    nlinarith

end Data_1
end w_arith.FixedDegree_1.arithmetic_polynomial_system

end

noncomputable section
namespace w_arith.FixedDegree_1.arithmetic_polynomial_system
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 w_arith.exists_symplectic_action_with_shift.cartier_image_condition

section Helpers

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι : Type}

theorem one_mem_weight_filtration : (1 : AnalyticCoordinateData K n ι) ∈ weight_filtration_1 p (fun _ : ι => n) K 1 0 := by
  simpa using pow_mem_weight_filtration_4 (p := p) (zero_mem (weight_filtration_1 p (fun _ : ι => n) K 1 0)) 0

def coordinate_fraction_filtration (d : AnalyticCoordinateData K n ι) (hd : d ≠ 0) (lam : ℝ) : MultivariatePolynomial_2.Mri_100 (FractionRing (AnalyticCoordinateData K n ι)) where
  F x :=
    { carrier := {y | ∃ B ∈ weight_filtration_1 p (fun _ : ι => n) K 1 (lam * x),
        algebraMap _ (FractionRing (AnalyticCoordinateData K n ι)) d ^ x * y = algebraMap _ _ B}
      zero_mem' := ⟨0, zero_mem _, by simp⟩
      add_mem' := by
        rintro a b ⟨B, hB, h⟩ ⟨B', hB', h'⟩
        exact ⟨B + B', add_mem hB hB', by rw [mul_add, h, h', map_add]⟩
      neg_mem' := by
        rintro a ⟨B, hB, h⟩
        exact ⟨-B, neg_mem hB, by rw [mul_neg, h, map_neg]⟩ }
  one := ⟨1, by simpa using one_mem_weight_filtration (p := p) (K := K) (n := n) (ι := ι), by simp⟩
  mul := by
    rintro x x' a b ⟨B, hB, h⟩ ⟨B', hB', h'⟩
    have hd' : algebraMap _ (FractionRing (AnalyticCoordinateData K n ι)) d ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hd
    refine ⟨B * B', ?_, ?_⟩
    · have := mul_mem_weight_filtration_add_2 hB hB'
      rw [show lam * ((x + x' : ℤ) : ℝ) = lam * x + lam * x' by push_cast; ring]
      exact this
    · rw [zpow_add₀ hd', map_mul, ← h, ← h']
      ring

theorem monotone_prime_filtration (d : AnalyticCoordinateData K n ι) (hd : d ≠ 0) {lam : ℝ}
    (hdl : d ∈ weight_filtration_1 p (fun _ : ι => n) K 1 lam) : Monotone (coordinate_fraction_filtration (p := p) d hd lam).F := by
  intro x x' hxx' y ⟨B, hB, h⟩
  have hd' : algebraMap _ (FractionRing (AnalyticCoordinateData K n ι)) d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hd
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, x' = x + k := ⟨(x' - x).toNat, by omega⟩
  refine ⟨d ^ k * B, ?_, ?_⟩
  · have := mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 hdl k) hB
    rw [show lam * ((x + k : ℤ) : ℝ) = k * lam + lam * x by push_cast; ring]
    exact this
  · rw [zpow_add₀ hd', zpow_natCast, map_mul, map_pow, ← h]
    ring

end Helpers

theorem prime_polynomial_condition_of_char_p (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) :
    witt_inverse_coeff_clearing_condition p K n := by
  intro ι c Isr_100 hn hD0 h_loc_17076 E hE j hj
  have : CharP (FractionRing (AnalyticCoordinateData K n ι)) p :=
    charP_of_injective_algebraMap (algebraMap K (FractionRing (AnalyticCoordinateData K n ι))).injective p
  set d : FractionRing (AnalyticCoordinateData K n ι) := algebraMap _ _ (Isr_100.coeff 0) with h_arg_11332
  have hd : d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hD0
  set lam : ℝ := c * p / p ^ n with h_arg_14554
  have h_loc_16179 : ∀ i < n, Isr_100.coeff i ∈ weight_filtration_1 p (fun _ : ι => n) K 1 (lam * p ^ i) := fun i hi => by
    have := h_loc_17076 i hi
    rw [show c * (p : ℝ) ^ (i + 1) / p ^ n = lam * p ^ i by rw [h_arg_14554, pow_succ]; ring] at this
    exact this
  have hc0 : Isr_100.coeff 0 ∈ weight_filtration_1 p (fun _ : ι => n) K 1 lam := by simpa using h_loc_16179 0 hn
  have hm := monotone_prime_filtration (p := p) (Isr_100.coeff 0) hD0 hc0
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set X : WittVector p (FractionRing (AnalyticCoordinateData K (m + 1) ι)) :=
    WittVector.teichmuller p d⁻¹ * WittVector.map (algebraMap _ _) Isr_100 with h_arg_8804
  have h_loc_8274 : ∀ i, X.coeff i = d⁻¹ ^ p ^ i * algebraMap _ _ (Isr_100.coeff i) := fun i => by
    rw [h_arg_8804, MultivariatePolynomial_2.teichmuller_mul_coeff_2, WittVector.map_coeff]
  have h_loc_24386 : X.coeff 0 = 1 := by rw [h_loc_8274, pow_zero, pow_one, ← h_arg_11332, inv_mul_cancel₀ hd]
  have hXR : MultivariatePolynomial_2.wit_102 (coordinate_fraction_filtration (p := p) (Isr_100.coeff 0) hD0 lam) 0 m X := by
    intro i hi
    rcases i with _ | k
    · refine ⟨1, by simpa using one_mem_weight_filtration (p := p) (K := K) (n := m + 1) (ι := ι), ?_⟩
      rw [h_loc_24386]; simp
    · refine ⟨Isr_100.coeff 0 ^ (k * p ^ (k + 1)) * Isr_100.coeff (k + 1), ?_, ?_⟩
      · have := mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 hc0 (k * p ^ (k + 1))) (h_loc_16179 (k + 1) (by omega))
        rw [show lam * (((0 : ℤ) + ((k + 1 : ℕ) : ℤ)) * (p : ℤ) ^ (k + 1) : ℤ) =
          ((k * p ^ (k + 1) : ℕ) : ℝ) * lam + lam * (p : ℝ) ^ (k + 1) by push_cast; ring]
        exact this
      · rw [show ((0 : ℤ) + ((k + 1 : ℕ) : ℤ)) * (p : ℤ) ^ (k + 1) =
          ((k * p ^ (k + 1) + p ^ (k + 1) : ℕ) : ℤ) by push_cast; ring, zpow_natCast, h_loc_8274,
          ← h_arg_11332, map_mul, map_pow, ← h_arg_11332, pow_add]
        rw [show d ^ (k * p ^ (k + 1)) * d ^ p ^ (k + 1) * (d⁻¹ ^ p ^ (k + 1) *
            algebraMap _ _ (Isr_100.coeff (k + 1))) = d ^ (k * p ^ (k + 1)) * (d * d⁻¹) ^ p ^ (k + 1) *
            algebraMap _ _ (Isr_100.coeff (k + 1)) by ring, mul_inv_cancel₀ hd, one_pow, mul_one]
  have hY := (MultivariatePolynomial_2.wit_102.pow hm hXR (p ^ m - 1)).toI hm
  have h_loc_16937 : E * X = WittVector.teichmuller p d⁻¹ := by
    rw [h_arg_8804, mul_comm E, mul_assoc, hE, mul_one]
  have trace_bound_of_entry_bounds : WittVector.truncate (m + 1) E =
      WittVector.truncate (m + 1) (WittVector.teichmuller p d⁻¹ * X ^ (p ^ m - 1)) := by
    have h1 := MultivariatePolynomial_2.truncate_prime_power_eq_one (m := m) h_loc_24386
    have hp : p ^ m - 1 + 1 = p ^ m :=
      Nat.sub_add_cancel (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)
    calc WittVector.truncate (m + 1) E
        = WittVector.truncate (m + 1) E * WittVector.truncate (m + 1) (X ^ p ^ m) := by
          rw [h1, mul_one]
      _ = WittVector.truncate (m + 1) (E * X ^ p ^ m) := by rw [map_mul]
      _ = _ := by
        have h_le_8709 : X ^ p ^ m = X * X ^ (p ^ m - 1) := by rw [← pow_succ', hp]
        rw [h_le_8709, ← mul_assoc, h_loc_16937]
  have h_loc_1884 : E.coeff j = d⁻¹ ^ p ^ j * (X ^ (p ^ m - 1)).coeff j := by
    have := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) trace_bound_of_entry_bounds
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, MultivariatePolynomial_2.teichmuller_mul_coeff_2] at this
    exact this
  obtain ⟨B, hB, h_loc_24475⟩ := hY j (by omega)
  refine ⟨B, ?_, ?_⟩
  · refine mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hB a ha).trans ?_
    rw [h_arg_14554]
    push_cast
    have hpj : (0 : ℝ) ≤ c * (p : ℝ) ^ (j + 1) / p ^ (m + 1) := by positivity
    have : c * (p : ℝ) / p ^ (m + 1) * (((0 : ℝ) + m) * (p : ℝ) ^ j) =
        m * (c * (p : ℝ) ^ (j + 1) / p ^ (m + 1)) := by rw [pow_succ (p : ℝ) j]; ring
    rw [this, show ((m : ℝ) + 1) * c * (p : ℝ) ^ (j + 1) / p ^ (m + 1) =
      ((m : ℝ) + 1) * (c * (p : ℝ) ^ (j + 1) / p ^ (m + 1)) by ring]
    nlinarith
  · rw [h_loc_1884, ← h_loc_24475, map_pow, ← h_arg_11332,
      show ((0 : ℤ) + (m : ℤ)) * (p : ℤ) ^ j = ((m * p ^ j : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast,
      show (m + 1) * p ^ j = m * p ^ j + p ^ j by ring, pow_add]
    rw [show d ^ (m * p ^ j) * d ^ p ^ j * (d⁻¹ ^ p ^ j * (X ^ (p ^ m - 1)).coeff j) =
      d ^ (m * p ^ j) * (d * d⁻¹) ^ p ^ j * (X ^ (p ^ m - 1)).coeff j by ring, mul_inv_cancel₀ hd,
      one_pow, mul_one]

end w_arith.FixedDegree_1.arithmetic_polynomial_system

end
