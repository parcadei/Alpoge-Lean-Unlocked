import P.PeriodGrowthBounds_M06183
import P.AevalPreservesCongruence_M79556
import P.DifferentialHeightData_M03544

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.weight_submonoid.PeriodLatticeBounds
open NumberFieldPolynomials_5
def period_lattice (c : ℕ) (f : ℕ → ℕ) : Prop := ∀ X : ℕ, 2 ≤ X → f X ≤ X ^ c
variable {c c' : ℕ} {f g : ℕ → ℕ}
theorem period_lattice.const (n : ℕ) : period_lattice n fun _ => n := fun _ h => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h n)
theorem period_lattice.analytic_at_matrix_of : period_lattice 1 fun X => X := fun _ _ => (pow_one _).ge
theorem period_lattice.mul (h : period_lattice c f) (h' : period_lattice c' g) : period_lattice (c + c') fun X => f X * g X := fun X l =>
  (Nat.mul_le_mul (h X l) (h' X l)).trans_eq (pow_add ..).symm
theorem period_lattice.add (h : period_lattice c f) (h' : period_lattice c' g) : period_lattice (c + c' + 1) fun X => f X + g X := fun X l => by
  have u := (h X l).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right c c'))
  have v := (h' X l).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left c' c))
  rw [pow_succ]; nlinarith
theorem period_lattice.pow (h : period_lattice c f) (n : ℕ) : period_lattice (c * n) fun X => f X ^ n := fun X l => pow_mul X c n ▸ Nat.pow_le_pow_left (h X l) n
variable {R a n r N e : ℕ} (definable_vector_combination : ContainsSpecialLinear_1 R)
include definable_vector_combination
theorem exists_exponential_counting_parameters (ha : a ≤ A 9 R) (hn : n ≤ R) (hr : r ≤ R) (hN : N ≤ R) (he : e ≤ A 9 R) : ∃ c ≤ A 40 R, period_lattice c fun M =>
    (a * (n + 2).factorial + M) * (((M + 2 + 1) * n + 1) * (4 * r + 1) * (M + 1) ^ N + 1) * (((M + 2 + 1) * n + e + 9) * (2 * M) + 1) := by
  constructor; constructor; swap
  · repeat' with_reducible first | exact period_lattice.const _ | exact period_lattice.analytic_at_matrix_of | apply period_lattice.add | apply period_lattice.mul | apply period_lattice.pow
  repeat' first | exact polynomial_sum_range_bound ‹_› | exact up ‹_› | exact algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply ad definable_vector_combination | apply exists_bounded_conjugate_cocharacter definable_vector_combination | apply exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply trace_mul_nilpotent_eq_zero definable_vector_combination
theorem power_and_exponent_le (ha : a ≤ R) (hn : n ≤ R) : (a * (R + 1) ^ n) ^ (1 + (2 * R + 1) * n + 1 + 1) ≤ A 9 R ∧ 1 + (2 * R + 1) * n + 1 + 1 + 1 ≤ A 9 R := by
  have : R ≤ R := le_rfl
  constructor <;> repeat' first | exact polynomial_sum_range_bound ‹_› | exact up ‹_› | exact algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply ad definable_vector_combination | apply exists_bounded_conjugate_cocharacter definable_vector_combination | apply exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply trace_mul_nilpotent_eq_zero definable_vector_combination
end PolynomialMethods.weight_submonoid.PeriodLatticeBounds

namespace finite_scale_index.weight_submonoid.PolynomialDescent
open Matrix finite_scale_index.N finite_scale_index.N.IntermediateFieldIntegrality_2 SiegelGeometry.scalar_extension_condition_1
open Finsupp (degree single)
section
variable {k : IntermediateField ℚ ℂ} {D d e m r δ : ℕ} {A ι : Type} [CommRing A] [Algebra ℂ A] {N : ℕ} {R : PointedDifferentialAlgebra A N} {G : ι → A}
theorem differential_height_finset_prod (h : ∀ i, DifferentialHeightData k R δ m (D ^ e) (G i)) (h0 : 0 < D) (h1 : 0 < δ) (h2 : 2 ^ m ∣ D) (s : Finset ι) :
    DifferentialHeightData k R δ m (D ^ ((e + 1) * s.card)) (∏ i ∈ s, G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact differential_height_of_entry_bound
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, mul_comm (G _)]; exact ih.mul (h i) h0 h1 h2
theorem differential_height_aeval [Fintype ι] {P : MvPolynomial ι ℂ} (p : P.totalDegree ≤ r) (q : ∀ ν, HeightGrowthBounds k d (P.coeff ν))
    (a : d * (r + 1) ^ Fintype.card ι ∣ D) (h0 : 0 < D) (h1 : 0 < δ) (h2 : 2 ^ m ∣ D) (h : ∀ i, DifferentialHeightData k R δ m D (G i)) :
    DifferentialHeightData k R δ m (D ^ (1 + (2 * r + 1) * Fintype.card ι + 1 + 1)) (MvPolynomial.aeval G P) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', pow_succ]
  refine differential_height_block_diagonal (fun ν hν => DifferentialHeightData.mul (differential_height_constant ((q ν).up ((dvd_of_mul_right_dvd a).trans (by simp)) (by positivity)))
    (differential_height_finset_prod (fun i => ?_) h0 h1 h2 _) h0 h1 h2) ((PolynomialMethods.estimate_le_of_index_le.support_card_le_degree_pow p).trans (Nat.le_of_dvd h0 (dvd_of_mul_left_dvd a)))
  exact (DifferentialHeightData.pow (e := 1) ((pow_one D).symm ▸ h i) h0 h1 h2 _).le h0 h1 (Nat.mul_le_mul_left 2 (PolynomialMethods.estimate_le_of_index_le.generated_sup_and_bound p hν i))
end

theorem weight_submonoid_polynomial_condition : PolynomialMethods.weight_submonoid.polynomial_valuation_condition_23 := by
  intro A _ _ N R ι _ n G b b' P Q l Λ k valuation_filtration_piece d definable_vector_combination exists_unimodular_congr_lower_bound_of_diag cd d0 hypersurface_presentation_inr dg h1 h2 h3 h4 h5 abv_100 h7 h_loc_9582
  haveI := exists_unimodular_congr_lower_bound_of_diag.1
  obtain ⟨J, blo_104⟩ : ∃ J : ι → Fin n → ℂ, ∀ t r, R.ev (MvPolynomial.aeval G (Q t r)) = J t r := ⟨_, fun _ _ => rfl⟩
  obtain ⟨D₀, e, s0, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ : ∃ D₀ e, 0 < D₀ ∧ D₀ ≤ PolynomialMethods.A 9 valuation_filtration_piece ∧ e + 1 ≤ PolynomialMethods.A 9 valuation_filtration_piece ∧ d ∣ D₀ ∧ (∀ t r, HeightGrowthBounds k D₀ (J t r)) ∧
      ∀ D δ m, D₀ ∣ D → 2 ^ m ∣ D → 0 < D → 0 < δ → (∀ t, DifferentialHeightData k R δ m D (G t)) → 0 < e ∧
        DifferentialHeightData k R δ m (D ^ e) (MvPolynomial.aeval G P) ∧ ∀ t r, DifferentialHeightData k R δ m (D ^ e) (MvPolynomial.aeval G (Q t r)) := by
    have u := PolynomialMethods.weight_submonoid.PeriodLatticeBounds.power_and_exponent_le definable_vector_combination hypersurface_presentation_inr (show Fintype.card ι ≤ valuation_filtration_piece by omega)
    have v := dvd_pow_self (d * (valuation_filtration_piece + 1) ^ Fintype.card ι) (Nat.succ_ne_zero (1 + (2 * valuation_filtration_piece + 1) * Fintype.card ι + 1))
    refine ⟨_, _, by positivity, u.1, u.2, dvd_of_mul_right_dvd v, fun t r => ?_, fun D δ m a1 a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack => ⟨Nat.succ_pos _,
      differential_height_aeval dg.1 (fun ν => (h1 ν).1) (v.trans a1) a3 le_one_sub_inv_mul a2 iterate_two_pow_le_ack, fun t r =>
        differential_height_aeval (dg.2 t r) (fun ν => (h1 ν).2 t r) (v.trans a1) a3 le_one_sub_inv_mul a2 iterate_two_pow_le_ack⟩⟩
    rw [← blo_104]
    exact fixed_or_fixed_iff_ad_eigenvalue.1 (differential_height_aeval (m := 0) (dg.2 t r) (fun ν => (h1 ν).2 t r) dvd_rfl (by positivity) one_pos (one_dvd _) fun i =>
      fixed_or_fixed_iff_ad_eigenvalue.2 fun w hw => List.length_eq_zero_iff.1 (Nat.le_zero.1 hw) ▸ HeightGrowthBounds.up (h4 i) (dvd_mul_right _ _) (by positivity)) [] le_rfl
  have determinant_product_equations_of_pos : HeightGrowthBounds k D₀ l := HeightGrowthBounds.up h2 s1 s0
  have det_102 : ∀ a, HeightGrowthBounds k D₀ (Λ a) := fun a => HeightGrowthBounds.up (h3 a).1 s1 s0
  have dominates_ackermann_of_graded_generators : ∀ a r, HeightGrowthBounds k D₀ (R.exists_glued_residue_data [a] (G (b r))) := fun a r => HeightGrowthBounds.up ((h3 a).2 r) s1 s0
  have inv_seven_mem_valuation_subring : ∀ t, HeightGrowthBounds k D₀ (R.ev (G t)) := fun t => HeightGrowthBounds.up (h4 t) s1 s0
  obtain ⟨F, f1, f2⟩ : ∃ F : Option (ι × Fin n) → A, (∀ o, R.ev (F o) = 0 ∧ ∀ D δ m, D₀ ∣ D → 2 ^ m ∣ D → 2 ≤ D → 0 < δ →
      (∀ t, DifferentialHeightData k R δ m D (G t)) → DifferentialHeightData k R δ m (D ^ (e + 1)) (F o)) ∧ ∀ a t, R.d a (G t) = ∑ r, J t r • R.d a (G (b r)) +
        ∑ o : Option (Fin n), F (o.map (t, ·)) * R.d a (G (o.elim t b)) := by
    refine ⟨fun o => o.elim (1 - MvPolynomial.aeval G P) fun p => MvPolynomial.aeval G (Q p.1 p.2) - algebraMap ℂ A (J p.1 p.2),
      Option.rec ⟨by simp only [Option.elim, map_sub, map_one, h5, sub_self], fun D δ m a1 a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack => ?x⟩
        fun p => ⟨(map_sub _ _ _).trans (sub_eq_zero.2 ((blo_104 _ _).trans (R.ev.commutes _).symm)), fun D δ m a1 a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack => ?y⟩, fun a t => ?_⟩
    case x =>
      simp only [Option.elim, sub_eq_add_neg]
      exact (differential_height_of_entry_bound.le (by omega) le_one_sub_inv_mul e.zero_le).add (mul_vec_eq_zero_of_det_ne_zero D δ m a1 a2 (by omega) le_one_sub_inv_mul iterate_two_pow_le_ack).2.1.exi_106 a3
    case y =>
      have u := mul_vec_eq_zero_of_det_ne_zero D δ m a1 a2 (by omega) le_one_sub_inv_mul iterate_two_pow_le_ack
      simp only [Option.elim, sub_eq_add_neg]
      exact (u.2.2 _ _).add (differential_height_constant ((s2 _ _).up (a1.trans (dvd_pow_self D u.1.ne')) (by positivity))).exi_106 a3
    simp only [Fintype.sum_option, Option.map, Option.elim, sub_mul, Finset.sum_sub_distrib, ← abv_100, Algebra.smul_def]
    ring
  generalize e + 1 = e' at determinant_product_equations_of_fintype f1
  obtain ⟨c, c1, hc⟩ := PolynomialMethods.weight_submonoid.PeriodLatticeBounds.exists_exponential_counting_parameters definable_vector_combination map_zeta_ratio_inv_action (show n ≤ valuation_filtration_piece by omega) exists_unimodular_congr_lower_bound_of_diag.2.1 (show N ≤ valuation_filtration_piece by omega) determinant_product_equations_of_fintype
  refine ⟨c, c1, fun M₀ => ?_⟩
  have m1 : M₀ ≤ M₀ + 2 ∧ 2 ≤ M₀ + 2 := by omega
  generalize M₀ + 2 = M at m1
  have n1 : ∀ D, D₀ ∣ D → 2 ≤ D → ∀ ν ∈ uniform_arithmetic_bounds N M, ∀ r s, HeightGrowthBounds k (D ^ (M + 2))
      (((l * compare_compatible_matrix_images Λ ν) • (1 : transform_compatible n ℂ) - of fun r s => J (b' r) s) r s) := fun D a1 a2 ν hν r s => by
    rw [Matrix.sub_apply, sub_eq_add_neg, Matrix.smul_apply, Matrix.one_apply]
    refine HeightGrowthBounds.add (D := D ^ (M + 1)) ?_ ((s2 _ _).exi_106.up (a1.trans (dvd_pow_self D M.succ_ne_zero)) (by positivity)) a2
    split_ifs
    · rw [smul_eq_mul, mul_one, mul_comm]
      exact ((monomial_height_bound (fun a => (det_102 a).up a1 (by omega)) ν).le (by omega) (transfer_mem_product_iff.1 hν)).mul (determinant_product_equations_of_pos.up a1 (by omega))
    · rw [smul_zero]
      exact height_growth_zero
  have power_growth_estimate_of_le_pow : ∀ D, D₀ * (n + 2).factorial * 2 ^ M ∣ D → 0 < D →
      D₀ ∣ D ∧ 2 ^ M ∣ D ∧ n + 2 ≤ D ∧ n.factorial ≤ D := fun D a1 a2 =>
    have a3 := dvd_of_mul_right_dvd a1
    have le_one_sub_inv_mul := Nat.le_of_dvd a2 (dvd_of_mul_left_dvd a3)
    ⟨dvd_of_mul_right_dvd a3, dvd_of_mul_left_dvd a1,
      (Nat.self_le_factorial _).trans le_one_sub_inv_mul, (Nat.factorial_le le_self_add).trans le_one_sub_inv_mul⟩
  have polynomial_bound_by_sixth_power := power_growth_estimate_of_le_pow _ dvd_rfl (by positivity)
  obtain ⟨D, e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff⟩ := exists_uniform_inverse_height_bound (uniform_arithmetic_bounds N M) (by positivity) (fun ν hν => det_height_growth_bound polynomial_bound_by_sixth_power.2.2.2
    (n1 _ polynomial_bound_by_sixth_power.1 (le_add_self.trans polynomial_bound_by_sixth_power.2.2.1) ν hν)) card_le_valuation_sublevel_card
  obtain ⟨g1, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, polynomial_bound_of_joint_filtration⟩ := power_growth_estimate_of_le_pow D e1 e2
  have eight_mul_sq_le_add_three_cube : ∀ ν ∈ uniform_arithmetic_bounds N M, ∀ r s, HeightGrowthBounds k (D ^ ((M + 2 + 1) * n + 1 + 1))
      (((l * compare_compatible_matrix_images Λ ν) • (1 : transform_compatible n ℂ) - of fun r s => J (b' r) s)⁻¹ r s) := fun ν hν r s => by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, mul_comm (_⁻¹ : ℂ), adjugate_apply]
    refine (det_height_growth_bound polynomial_bound_of_joint_filtration fun i j => ?_).mul (finite_prime_condition_of_max_valuation_diff ν hν)
    rw [updateRow_apply, Pi.single_apply]
    split_ifs
    exacts [height_growth_one (by positivity), height_growth_zero, n1 D g1 (by omega) ν hν i j]
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = D ^ ((M + 2 + 1) * n + e' + 9) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; positivity
  have main : ∀ m ≤ M, ∀ t, DifferentialHeightData k R δ m D (G t) := fun m => by
    induction m with
    | zero => exact fun _ t w hw => List.length_eq_zero_iff.1 (Nat.le_zero.1 hw) ▸ (inv_seven_mem_valuation_subring t).up (g1.mul_right _) (by positivity)
    | succ m ih =>
    intro hm t w hw
    replace ih := ih (by omega)
    obtain hw | hw := (Nat.le_succ_iff.1 hw)
    · exact ih t w hw
    obtain ⟨a, w, rfl⟩ := List.exists_cons_of_length_eq_add_one hw
    obtain rfl : w.length = m := Nat.succ_injective hw
    have determinant_bounds_of_local_subgroups := (pow_dvd_pow 2 (Nat.le_of_succ_le hm)).trans lift_compatibility_of_intertwining
    have mixed_anticommutator_eq_scaled_delta : ∀ t, HeightGrowthBounds k (δ ^ (2 * w.length) * D ^ (e' + 3)) (R.exists_glued_residue_data (a :: w) (G t) - ∑ r, J t r * R.exists_glued_residue_data (a :: w) (G (b r))) := fun t => by
      rw [PointedDifferentialAlgebra.exists_glued_residue_data, f2, (transform_linear_form_eq R w).map_add, glued_residue_data_sum, glued_residue_data_sum]
      simp only [(transform_linear_form_eq R w).map_smul, smul_eq_mul, PointedDifferentialAlgebra.exists_glued_residue_data]
      rw [add_sub_cancel_left, pow_succ, ← mul_assoc]
      refine height_growth_bounds_sum (fun o _ => (coeff_product_leibniz (E := δ ^ (2 * w.length) * D ^ (e' + 1)) w fun u v c => ?_).up
        (by rw [pow_succ D (e' + 1), ← mul_assoc]; exact mul_dvd_mul_left _ determinant_bounds_of_local_subgroups) (by positivity)) (by simp; omega)
      cases u with
      | nil => rw [PointedDifferentialAlgebra.exists_glued_residue_data, (f1 _).1, zero_mul]; exact height_growth_zero
      | cons a' u =>
        rw [List.length_cons] at c
        refine (((f1 _).2 D δ _ g1 determinant_bounds_of_local_subgroups (by omega) δ0 ih (a' :: u) (by simp; omega)).mul
          (ih _ (a :: v) (by simp; omega))).up (dvd_of_eq ?_) (by positivity)
        rw [mul_mul_mul_comm, ← pow_add δ, mul_comm, List.length_cons, List.length_cons]
        exact congrArg (δ ^ · * _) (by omega)
    have y2 : ∀ r, HeightGrowthBounds k (δ ^ (2 * w.length) * D ^ ((M + 2 + 1) * n + 1 + 1 + (e' + 3) + 1)) (R.exists_glued_residue_data (a :: w) (G (b r))) := fun r => by
      cases w with
      | nil => exact (dominates_ackermann_of_graded_generators a r).up ((g1.trans (dvd_pow_self D (Nat.succ_ne_zero _))).mul_left _) (by positivity)
      | cons a' w =>
        obtain ⟨ν, v1, v2⟩ := exists_eventual_affine_exponent Λ (a :: a' :: w)
        have v3 := h_loc_9582 (a :: a' :: w) (by simp)
        simp only [blo_104, v2] at v3
        refine (congrArg _ (inv_row_sum_eq_of_mul_vec v3 (x := fun r => R.exists_glued_residue_data (a :: a' :: w) (G (b r))) ?_ r)).mp
          (height_growth_sum_mul (eight_mul_sq_le_add_three_cube ν (transfer_mem_product_iff.2 (v1.trans_le hm)) r) (fun s => mixed_anticommutator_eq_scaled_delta (b' s)) (by simp; omega))
        rw [sub_mulVec, smul_mulVec, one_mulVec]
        funext s
        rw [h7, v2]
        rfl
    rw [← sub_add_cancel (R.exists_glued_residue_data (a :: w) (G t)) (∑ r, J t r * R.exists_glued_residue_data (a :: w) (G (b r)))]
    refine (((mixed_anticommutator_eq_scaled_delta t).up (mul_dvd_mul_left _ (pow_dvd_pow D (by omega))) (by positivity)).add (height_growth_sum_mul (e := 1) (fun r =>
      (s2 t r).up (g1.trans (by simp)) (by positivity)) y2 (by simp; omega)) (le_add_self.trans level_subgroup_of_matrix_and_polynomial)).up ⟨D, ?_⟩ (by positivity)
    rw [show 2 * (a :: w).length - 1 = 2 * w.length + 1 from rfl, pow_succ δ]
    generalize δ ^ (2 * w.length) = z
    rw [hδ]
    ring
  refine expression_bound_of_height (D := δ ^ (2 * M) * D) (by positivity) ?_ fun z ⟨t, w, hw, e⟩ => e ▸ (main M le_rfl t w (hw.trans m1.1)).up
    (mul_comm D _ ▸ mul_dvd_mul_left D (pow_dvd_pow δ (by omega))) (by positivity)
  refine le_trans ?_ (Nat.pow_le_pow_right two_pos (hc M m1.2))
  rw [hδ, ← pow_mul, ← pow_succ, pow_mul 2, pow_mul 2, pow_add 2]
  exact Nat.pow_le_pow_left (spe_100.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le) _)) _
end finite_scale_index.weight_submonoid.PolynomialDescent
