import P.DotProductSingletonWords_M27608
import P.CommutingSpanInvolutionBound_M22096
import P.ScaledRatioMemValuationSubring_M82607
import P.ExistsRescaledParameterBounds_M99712

set_option autoImplicit false
noncomputable section
namespace differentiable_function_integral_estimate.C.polynomial_coefficient_condition_5
open SiegelGeometry Matrix Complex SiegelGeometry.number_field_prime_condition_16 PolynomialMatrix_4.P
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule sym weight_submonoid)
open PolynomialMatrix_4.P.M (commuting_span_involution_bound eva_110 complex_linear_map_of_rational rational_linear_map_apply rational_linear_map_bound exists_exponential_summability)
open Fin (last)
variable {g : ℕ}

def exists_unit_intertwiner_2 {α : Type} (n : Fin g → α) (k : α) : Fin (g + 1) → α := Fin.snoc (α := fun _ => α) n k
theorem append_last_1 {α : Type} (n : Fin g → α) (k : α) : exists_unit_intertwiner_2 n k (last g) = k := Fin.snoc_last ..
theorem append_cast_succ {α : Type} (n : Fin g → α) (k : α) (i : Fin g) : exists_unit_intertwiner_2 n k i.castSucc = n i := Fin.snoc_castSucc ..

theorem quadratic_form_split_last (uniform_points_of_dehomogenization_2 : algebraic_dependence_condition_2) (τ : invariant_forms_submodule g) (z : ConjugatePeriodLattice g) (w : ℂ) (u : ConjugatePeriodLattice (g + 1)) : u ⬝ᵥ sym (affine_lie_morphism_of_torsion_fixed τ z w) *ᵥ u =
    (fun i => u i.castSucc) ⬝ᵥ sym τ *ᵥ (fun i => u i.castSucc) + 2 * u (last g) * ((fun i => u i.castSucc) ⬝ᵥ z) +
      u (last g) ^ 2 * w := by
  obtain ⟨e1, e2⟩ := (uniform_points_of_dehomogenization_2 g τ z w 0).1
  have shifted_commutator_sandwich_eq_zero : ∑ i, u i.castSucc * (z i * u (last g)) = u (last g) * ∑ i, u i.castSucc * z i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have mul_106 : ∑ i, z i * u i.castSucc = ∑ i, u i.castSucc * z i := Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp only [dotProduct, mulVec, Fin.sum_univ_castSucc, e1, e2, mul_add, Finset.sum_add_distrib]
  rw [shifted_commutator_sandwich_eq_zero, mul_106]; ring

theorem jacobian_mul_specialization (Λ : ℕ) (a : Fin g → ℝ) {b b' : Fin g → ℝ} {w : ConjugatePeriodLattice g}
    (h : ∀ j, 2 * Real.pi * I * b' j = 2 * Real.pi * I * b j + w j) (F : ConjugatePeriodLattice g → ℂ) (v : invariant_forms_submodule g) :
    cont_diff_at_smul_fderiv_apply Λ a b' F v = cont_diff_at_smul_fderiv_apply Λ a b (fun u => F u * specialize_integer_variables w u) v := by
  rw [rational_linear_map_bound, rational_linear_map_bound]
  refine tsum_congr fun n => ?_
  generalize commuting_span_involution_bound (eva_110 Λ a n) = u
  rw [mul_assoc (F u) (specialize_integer_variables w u), specialize_integer_variables, ex, ex, ← exp_add]
  congr 3
  simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by linear_combination u j * h j

def sec_103 (Λ : ℕ) (k : ℤ) (n : Fin (g + 1) → ℤ) : ℕ := ((Λ : ℤ) ^ 2 * (n (last g) ^ 2 - k ^ 2)).toNat
def ZeroFreePolydisc (Λ : ℕ) (A B : Fin (g + 1) → ℝ) (G : ConjugatePeriodLattice (g + 1) → ℂ) (k : ℤ) (p : invariant_forms_submodule (g + 1) × ℂ) : ℂ :=
  ∑' n, G (commuting_span_involution_bound (eva_110 Λ A n)) * ex (commuting_span_involution_bound (eva_110 Λ A n) ⬝ᵥ commuting_span_involution_bound B) * exp (complex_linear_map_of_rational (commuting_span_involution_bound (eva_110 Λ A n)) p.1) * p.2 ^ sec_103 Λ k n

section
variable (uniform_points_of_dehomogenization_2 : algebraic_dependence_condition_2) {Λ : ℕ} {A : Fin (g + 1) → ℝ} (hA : A (last g) = 0)
include hA
theorem last_coordinate_eq_mul (n : Fin (g + 1) → ℤ) : commuting_span_involution_bound (eva_110 Λ A n) (last g) = Λ * n (last g) := by simp [commuting_span_involution_bound, eva_110, hA]
include uniform_points_of_dehomogenization_2
theorem term {k : ℤ} {n : Fin (g + 1) → ℤ} (h : n (last g) = k ∨ k ^ 2 < n (last g) ^ 2) (τ : invariant_forms_submodule g) (z : ConjugatePeriodLattice g) (w : ℂ) (l : ℝ) :
    exp (complex_linear_map_of_rational (commuting_span_involution_bound (eva_110 Λ A n)) (affine_lie_morphism_of_torsion_fixed τ z w)) * (Real.exp (-(Real.pi * l)) : ℂ) ^ sec_103 Λ k n =
      Real.exp (Real.pi * l * (Λ * k) ^ 2) * exp (complex_linear_map_of_rational (commuting_span_involution_bound (eva_110 Λ A n)) (affine_lie_morphism_of_torsion_fixed τ z (w + l * I))) := by
  have e : ((sec_103 Λ k n : ℕ) : ℤ) = (Λ : ℤ) ^ 2 * (n (last g) ^ 2 - k ^ 2) :=
    Int.toNat_of_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.2 (h.elim (fun e => by rw [e]) le_of_lt)))
  have e' : ((sec_103 Λ k n : ℕ) : ℂ) = (Λ : ℂ) ^ 2 * (n (last g) ^ 2 - k ^ 2) := by exact_mod_cast e
  rw [ofReal_exp, ofReal_exp, ← exp_nat_mul, ← exp_add, ← exp_add, rational_linear_map_apply, rational_linear_map_apply, quadratic_form_split_last uniform_points_of_dehomogenization_2, quadratic_form_split_last uniform_points_of_dehomogenization_2, last_coordinate_eq_mul hA, e']
  congr 1
  generalize (fun i : Fin g => commuting_span_involution_bound (eva_110 Λ A n) i.castSucc) = u
  push_cast
  linear_combination (-(Real.pi * l * Λ ^ 2 * n (last g) ^ 2) : ℂ) * I_sq
variable (B : Fin (g + 1) → ℝ) {G : ConjugatePeriodLattice (g + 1) → ℂ} {k : ℤ}
  (hG : ∀ n, G (commuting_span_involution_bound (eva_110 Λ A n)) ≠ 0 → n (last g) = k ∨ k ^ 2 < n (last g) ^ 2) (τ : invariant_forms_submodule g) (z : ConjugatePeriodLattice g) (w : ℂ)
include hG
theorem zero_free_polydisc_translation (l : ℝ) : ZeroFreePolydisc Λ A B G k (affine_lie_morphism_of_torsion_fixed τ z w, Real.exp (-(Real.pi * l))) =
    Real.exp (Real.pi * l * (Λ * k) ^ 2) * cont_diff_at_smul_fderiv_apply Λ A B G (affine_lie_morphism_of_torsion_fixed τ z (w + l * I)) := by
  rw [ZeroFreePolydisc, rational_linear_map_bound, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  by_cases h : G (commuting_span_involution_bound (eva_110 Λ A n)) = 0
  · simp only [h, zero_mul, mul_zero]
  · rw [mul_assoc, term uniform_points_of_dehomogenization_2 hA (hG n h), mul_left_comm]
theorem cont_diff_at_polydisc (qs : uniform_recursive_witness_bound) (hΛ : 0 < Λ) (t : bounded_correction_condition G) {l : ℝ} (wed_100 : affine_lie_morphism_of_torsion_fixed τ z (w + l * I) ∈ weight_submonoid (g + 1)) :
    ContDiffAt ℂ 1 (ZeroFreePolydisc Λ A B G k) (affine_lie_morphism_of_torsion_fixed τ z w, 0) := by
  obtain ⟨r, hr, s⟩ := exists_exponential_summability A B hΛ t wed_100
  refine qs _ _ _ _ _ _ r _ hr (Real.exp_pos (-(Real.pi * l)))
    ((s.mul_left (Real.exp (Real.pi * l * (Λ * k) ^ 2))).congr fun n => ?_)
  by_cases h : G (commuting_span_involution_bound (eva_110 Λ A n)) = 0
  · simp only [h, zero_mul, mul_zero, norm_zero]
  · have e := congrArg norm (term uniform_points_of_dehomogenization_2 (Λ := Λ) hA (hG n h) τ z w l)
    rw [norm_mul, norm_mul, norm_pow, norm_exp, norm_exp, norm_real, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.exp_pos _).le] at e
    rw [Real.exp_add, Real.exp_add]
    linear_combination (-(‖G (commuting_span_involution_bound (eva_110 Λ A n)) * ex (commuting_span_involution_bound (eva_110 Λ A n) ⬝ᵥ commuting_span_involution_bound B)‖ * Real.exp (r * ‖complex_linear_map_of_rational (commuting_span_involution_bound (eva_110 Λ A n))‖))) * e
theorem lattice_sum_last_coordinate (hΛ : 0 < Λ) (hB : B (last g) = 0) {a b : Fin g → ℝ} (ha : ∀ i, A i.castSucc = a i)
    (hb : ∀ i, B i.castSucc = b i) {F : ConjugatePeriodLattice g → ℂ} (hF : ∀ u : ConjugatePeriodLattice (g + 1), u (last g) = Λ * k → G u = F fun i => u i.castSucc) :
    ZeroFreePolydisc Λ A B G k (affine_lie_morphism_of_torsion_fixed τ z w, 0) =
      ex ((Λ * k) ^ 2 * w / 2) * cont_diff_at_smul_fderiv_apply Λ a b (fun u => F u * specialize_integer_variables ((2 * Real.pi * I * (Λ * k)) • z) u) τ := by
  have inj : Function.Injective fun n : Fin g → ℤ => exists_unit_intertwiner_2 n k := fun n n' h => funext fun i => by
    simpa only [append_cast_succ] using congrFun h i.castSucc
  rw [ZeroFreePolydisc, rational_linear_map_bound, ← tsum_mul_left]
  refine (inj.tsum_eq fun n hn => ?_).symm.trans (tsum_congr fun n => ?_)
  · have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hn))
    have h2 := right_ne_zero_of_mul hn
    refine (hG n h1).elim (fun e => ⟨fun i => n i.castSucc, funext fun i => ?_⟩) fun e => (h2 (zero_pow ?_)).elim
    · induction i using Fin.lastCases <;> simp only [append_last_1, append_cast_succ, e]
    · exact fun e' => (mul_pos (by positivity) (sub_pos.2 e)).not_ge (Int.toNat_eq_zero.1 e')
  · have e1 : commuting_span_involution_bound (eva_110 Λ A (exists_unit_intertwiner_2 n k)) (last g) = Λ * k := by rw [last_coordinate_eq_mul hA, append_last_1]
    have e2 : (fun i : Fin g => commuting_span_involution_bound (eva_110 Λ A (exists_unit_intertwiner_2 n k)) i.castSucc) = commuting_span_involution_bound (eva_110 Λ a n) := funext fun i => by
      simp only [commuting_span_involution_bound, eva_110, ha, append_cast_succ]
    have spe_100 : commuting_span_involution_bound (eva_110 Λ A (exists_unit_intertwiner_2 n k)) ⬝ᵥ commuting_span_involution_bound B = commuting_span_involution_bound (eva_110 Λ a n) ⬝ᵥ commuting_span_involution_bound b := by
      rw [← e2]
      simp only [dotProduct, Fin.sum_univ_castSucc, commuting_span_involution_bound, hB,          hb, ofReal_zero, mul_zero, add_zero]
    have finite_prime_condition_of_max_valuation_diff : sec_103 Λ k (exists_unit_intertwiner_2 n k) = 0 := by rw [sec_103, append_last_1, sub_self, mul_zero, Int.toNat_zero]
    beta_reduce
    rw [finite_prime_condition_of_max_valuation_diff, pow_zero, mul_one, hF _ e1, spe_100, rational_linear_map_apply, quadratic_form_split_last    uniform_points_of_dehomogenization_2, e1, e2, rational_linear_map_apply, specialize_integer_variables, dotProduct_smul, smul_eq_mul]
    generalize commuting_span_involution_bound (eva_110 Λ a n) = u
    have integral_polynomial_hypothesis_of_aux_conditions : exp (Real.pi * I * (u ⬝ᵥ sym τ *ᵥ u + 2 * (Λ           * k) * (u ⬝ᵥ z) + (Λ * k) ^ 2 * w)) = ex ((Λ * k) ^ 2 * w / 2) *
        exp (2 * Real.pi * I * (Λ * k) * (u ⬝ᵥ z)) * exp (Real.pi         * I * (u ⬝ᵥ sym τ *ᵥ u)) := by
      rw [ex, ← exp_add, ← exp_add]; congr 1; ring
    rw [integral_polynomial_hypothesis_of_aux_conditions]; ring
end

theorem balancing_correction_bounded (exists_eq_of_mixed_moments : analytic_polynomial_data_condition) (i : Option (Fin g)) : bounded_correction_condition (exi_136 i) := by
  cases i
  exacts [exp_condition_const exists_eq_of_mixed_moments 1, bounded_correction_coordinate exists_eq_of_mixed_moments _]
theorem map_matrix_coefficient (i : Option (Fin g)) (u : ConjugatePeriodLattice (g + 1)) : exi_136 (i.map Fin.castSucc) u = exi_136 i fun i => u i.castSucc := by
  cases i <;> rfl
theorem field_tower_derivation_property_of_uniformity {M K : ℕ} (h : 2 * K < M) {m : ℤ} (d : (M : ℤ) ∣ m - K) : m = K ∨ (K : ℤ) ^ 2 < m ^ 2 := by
  refine (eq_or_ne (m - K) 0).imp sub_eq_zero.1 fun e => sq_lt_sq.2 ?_
  have := Int.le_of_dvd (abs_pos.2 e) ((dvd_abs _ _).2 d)
  have := abs_sub m K
  rw [Nat.abs_cast] at *
  omega

theorem coefficient_condition_of_analytic_polynomial (qs : uniform_recursive_witness_bound) (uniform_points_of_dehomogenization_2 : algebraic_dependence_condition_2) (exists_eq_of_mixed_moments : analytic_polynomial_data_condition) (eval_sum_smul_basis : ratio_multiplier_analytic_polynomial_condition) : polynomial_coefficient_condition_5 := by
  intro g M K hM hK a
  have M0 : 0 < M := by omega
  have FreeGradedGenerators : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  have M2 : 0 < M / 2 := by have := Nat.le_of_dvd M0 hM.2; omega
  have hg : RationalMatrixFamilyBounds g M := ⟨(PolynomialMatrix_4.matrix_diff_mono 3 (by omega)).trans hM.1, hM.2⟩
  let D : Fin M → FiniteRelationWitnesses (g + 1) M := fun β => Sum.elim (exists_unit_intertwiner_2 (fun j => a.1 (.inl j)) β) (exists_unit_intertwiner_2 (fun j => a.1 (.inr j)) ⟨0, M0⟩)
  let A : Fin (g + 1) → ℝ := fun j => -(((exists_unit_intertwiner_2 (fun j => a.1 (.inr j)) ⟨0, M0⟩ j : Fin M) : ℕ) : ℝ) / M
  let B : Fin (g + 1) → ℝ := fun j => (((exists_unit_intertwiner_2 (fun j => a.1 (.inl j)) ⟨0, M0⟩ j : Fin M) : ℕ) : ℝ) / M
  let W : Fin M → ConjugatePeriodLattice (g + 1) := fun β => Pi.single (last g) (2 * Real.pi * I * ((β : ℕ) / M))
  let y : Fin M → ℂ := fun β => ex (-(K * ((β : ℕ) / M))) / M
  let F : ConjugatePeriodLattice (g + 1) → ℂ := fun u => exi_136 (a.2.1.map Fin.castSucc) u * exi_136 (a.2.2.map Fin.castSucc) u * specialize_integer_variables 0 u
  let G : ConjugatePeriodLattice (g + 1) → ℂ := fun u => ∑ β, y β * (F u * specialize_integer_variables (W β) u)
  have transform_complex_function : ∀ β, bounded_correction_condition fun u => F u * specialize_integer_variables (W β) u := fun β =>
    hasse_deriv_mul exists_eq_of_mixed_moments (hasse_deriv_mul exists_eq_of_mixed_moments (hasse_deriv_mul exists_eq_of_mixed_moments (balancing_correction_bounded exists_eq_of_mixed_moments _) (balancing_correction_bounded exists_eq_of_mixed_moments _)) (bounded_correction_specialize exists_eq_of_mixed_moments _)) (bounded_correction_specialize exists_eq_of_mixed_moments _)
  have polynomial_atlas_data : bounded_correction_condition G := bounded_correction_sum exists_eq_of_mixed_moments _ fun β => hasse_deriv_mul exists_eq_of_mixed_moments (exp_condition_const exists_eq_of_mixed_moments _) (transform_complex_function β)
  have hA : A (last g) = 0 := by simp only [A, append_last_1, Nat.cast_zero, neg_zero, zero_div]
  have hB : B (last g) = 0 := by simp only [B, append_last_1, Nat.cast_zero, zero_div]
  have hT : ∀ β, ∃ p, ∀ v, relation_witness_compatible M (D β) F v = ex p * cont_diff_at_smul_fderiv_apply 1 A B (fun u => F u * specialize_integer_variables (W β) u) v := fun β =>
    ⟨_, fun v => congrArg _ (jacobian_mul_specialization 1 A (fun j => by
      induction j using Fin.lastCases
      · simp [D, B, W, append_last_1]
      · simp [D, B, W, append_cast_succ]) F v)⟩
  choose p hp using hT
  let a₀ : Fin g → ℝ := fun j => -((a.1 (.inr j) : ℕ) : ℝ) / M
  let b₀ : Fin g → ℝ := fun j => ((a.1 (.inl j) : ℕ) : ℝ) / M
  have ha : ∀ i, A i.castSucc = a₀ i := fun i => by simp only [A, a₀, append_cast_succ]
  have hb : ∀ i, B i.castSucc = b₀ i := fun i => by simp only [B, b₀, append_cast_succ]
  obtain ⟨κ, hκ⟩ : ∃ κ, ∀ F v, relation_witness_compatible M a.1 F v = κ * cont_diff_at_smul_fderiv_apply 1 a₀ b₀ F v := ⟨_, fun _ _ => rfl⟩
  obtain ⟨c, -, hc⟩ := bounded_integral_data_estimate (κ := MonomialPhaseOperator (g + 1) M) (fun β => (D β, a.2.1.map Fin.castSucc, a.2.2.map Fin.castSucc))
    fun β => κ * y β * ex (-p β)
  have ch : ∀ (u : ConjugatePeriodLattice (g + 1)) (m : ℤ), u (last g) = (1 : ℕ) * m →
      G u = F u * ((∑ β : Fin M, ex ((m - K : ℤ) * ((β : ℕ) / M))) / M) := fun u m h => by
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [y, W, specialize_integer_variables, ex, dotProduct_single, h]
    rw [mul_left_comm, div_mul_eq_mul_div, ← exp_add]
    congr 3
    push_cast; ring
  have hG : ∀ n, G (commuting_span_involution_bound (eva_110 1 A n)) ≠ 0 → n (last g) = K ∨ (K : ℤ) ^ 2 < n (last g) ^ 2 := fun n h =>
    field_tower_derivation_property_of_uniformity hK (by_contra fun d => h (by rw [ch _ _ (last_coordinate_eq_mul hA n), sum_lattice_phase M0 d, zero_div, mul_zero]))
  have hF : ∀ u : ConjugatePeriodLattice (g + 1), u (last g) = (1 : ℕ) * (K : ℤ) →
      G u = (fun u => exi_136 a.2.1 u * exi_136 a.2.2 u) fun i => u i.castSucc := fun u h => by
    rw [ch u K h]
    simp [F, map_matrix_coefficient, specialize_integer_variables, ex_zero_2, M0.ne']
  have h0 : ∀ {g} (v : invariant_forms_submodule g), adjoint_relation_of_local_coordinates M v = cont_diff_at_smul_fderiv_apply (M / 2) 0 0 1 v := fun v => by
    rw [PolynomialMatrix_4.P.adjoint_relation_of_local_coordinates, EvenAutomorphicFunctionConditions]; congr 1 <;> funext j <;> simp
  have hne_106 : ∀ n, (1 : ConjugatePeriodLattice (g + 1) → ℂ) (commuting_span_involution_bound (eva_110 (M / 2) 0 n)) ≠ 0 → n (last g) = 0 ∨ (0 : ℤ) ^ 2 < n (last g) ^ 2 :=
    fun n _ => (eq_or_ne _ 0).imp_right fun e => by rw [zero_pow two_ne_zero]; positivity
  refine ⟨fun q => κ * ZeroFreePolydisc 1 A B G K (q.1, q.2) / ZeroFreePolydisc (M / 2) 0 0 1 0 (q.1, q.2), c, fun τ z w => ⟨?_, fun l hl => ?_⟩⟩
  · rintro hτ ⟨l, hl⟩
    have d0 : ZeroFreePolydisc (M / 2) 0 0 1 0 (affine_lie_morphism_of_torsion_fixed τ z w, 0) = adjoint_relation_of_local_coordinates M τ := by
      rw [lattice_sum_last_coordinate uniform_points_of_dehomogenization_2 rfl 0 hne_106 τ z w M2 rfl (a := 0) (b := 0) (fun _ => rfl) (fun _ => rfl) (F := 1) fun _ _ => rfl, h0]
      simp only [Int.cast_zero, mul_zero, zero_smul, zero_pow two_ne_zero, zero_mul, zero_div, ex_zero_2, one_mul, specialize_integer_variables,
        dotProduct_zero, exp_zero, mul_one]
    have cd : ContDiffAt ℂ 1 (fun q => κ * ZeroFreePolydisc 1 A B G K q / ZeroFreePolydisc (M / 2) 0 0 1 0 q) (affine_lie_morphism_of_torsion_fixed τ z w, 0) :=
      (contDiffAt_const.mul (cont_diff_at_polydisc uniform_points_of_dehomogenization_2 hA B hG τ z w qs one_pos polynomial_atlas_data hl)).div
        (cont_diff_at_polydisc uniform_points_of_dehomogenization_2 rfl 0 hne_106 τ z w qs M2 (one_satisfies_period_condition exists_eq_of_mixed_moments) hl) (d0 ▸ automorphic_norm_ne_zero_1 eval_sum_smul_basis hg hτ 0)
    refine ⟨ContDiffAt.comp (f := fun q : invariant_forms_submodule (g + 1) × ℝ => (q.1, (q.2 : ℂ))) (affine_lie_morphism_of_torsion_fixed τ z w, 0) (cd.restrict_scalars ℝ)
      (contDiff_fst.prodMk (ofRealCLM.contDiff.comp contDiff_snd)).contDiffAt, ?_⟩
    simp only [ofReal_zero]
    rw [d0, lattice_sum_last_coordinate uniform_points_of_dehomogenization_2 hA B hG τ z w one_pos hB ha hb (F := fun u => exi_136 a.2.1 u * exi_136 a.2.2 u) hF, local_congruence_of_intertwining, hκ]
    simp only [Nat.cast_one, one_mul, Int.cast_natCast]
    ring
  · beta_reduce
    rw [zero_free_polydisc_translation uniform_points_of_dehomogenization_2 hA B hG, zero_free_polydisc_translation uniform_points_of_dehomogenization_2 rfl 0 hne_106, ← h0, hc,
      AnalyticLinearTransform.pol_100 exists_eq_of_mixed_moments ((exists_eq_of_mixed_moments (g + 1)).2.2.2.2.2.2.1 1 A B one_pos) hl Finset.univ y transform_complex_function]
    simp only [Int.cast_zero, mul_zero, zero_pow two_ne_zero, Real.exp_zero, ofReal_one, Nat.cast_one, one_mul,
      Int.cast_natCast, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun β _ => ?_
    have e : ex (-p β) * ex (p β) = 1 := by rw [← determinant_product_equations_add, neg_add_cancel, ex_zero_2]
    rw [local_congruence_of_intertwining, show relation_witness_compatible M _ _ _ = _ from hp β _]
    linear_combination (-(Real.exp (Real.pi * l * K ^ 2) * κ * y β *
      cont_diff_at_smul_fderiv_apply 1 A B (fun u => F u * specialize_integer_variables (W β) u) (affine_lie_morphism_of_torsion_fixed τ z (w + l * I)) / adjoint_relation_of_local_coordinates M (affine_lie_morphism_of_torsion_fixed τ z (w + l * I))) : ℂ) * e

end differentiable_function_integral_estimate.C.polynomial_coefficient_condition_5
