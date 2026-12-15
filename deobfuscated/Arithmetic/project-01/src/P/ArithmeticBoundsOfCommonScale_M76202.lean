import P.DistLeOfRareResidueError_M96084
import P.ThetaCoefficientReindex_M93997

set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.N
open SiegelGeometry.SchemeSetting_1 w_arith.AbelianHeights_1 Matrix Complex

section
open NumberFieldEmbeddings_1 NumberField Module

def matrix_dimension_bound (G : ℕ → ℕ) (g : ℕ) : ℕ :=
  matrix_dimension_bound_1 g * (residue_degree_eq_finrank_of_surjective G (genus_level_degree_bound g (matrix_dimension_bound_1 g)) g (matrix_dimension_bound_1 g)).factorial
def arithmetic_bounds_of_common_scale (G : ℕ → ℕ) (g : ℕ) : ℕ := NumberFieldPolynomials_6.bound G (size (genus_level_degree_bound g (matrix_dimension_bound_1 g)) g (matrix_dimension_bound_1 g))
def matrix_rank_bound (G : ℕ → ℕ) (g : ℕ) : ℕ := ∑ n ∈ Finset.range (arithmetic_bounds_of_common_scale G g), G n + 1
def matrix_parameter_bound (G : ℕ → ℕ) (g M : ℕ) : ℕ :=
  arithmetic_bounds_of_common_scale G g * (ArithmeticAnalysis.cone_polynomial_complexity_bound (three_parameter_matrix_size_bound g M (4 * (g + 1).factorial)) + 1) +
    ∑ n ∈ Finset.range (arithmetic_bounds_of_common_scale G g), G n

theorem matrix_bound_pos (G : ℕ → ℕ) (g : ℕ) : 0 < matrix_dimension_bound G g := by unfold matrix_dimension_bound matrix_dimension_bound_1; positivity

theorem uniform_degree_of_level_dvd {G : ℕ → ℕ} (h : NumberFieldPolynomials_2.degree_coefficient_bounds G fun n d => G n * d ^ (G n + 1)) (g M : ℕ) (M0 : M ≠ 0)
    (hM : matrix_dimension_bound G g ∣ M) : period_log_height_discriminant_bound g M fun d => matrix_parameter_bound G g M * d ^ matrix_rank_bound G g := by
  have is_compatible_lie_extension : matrix_dimension_bound_1 g ≠ 0 := by unfold matrix_dimension_bound_1; positivity
  have dedekind_model_condition_3 : 4 ∣ matrix_dimension_bound_1 g := Dvd.dvd.mul_right (pow_dvd_pow 2 (show 2 ≤ g + 4 by omega)) _
  have k := field_bound_of_factorial_dvd h mv_polynomial_property_holds polynomial_specialization_condition_holds_9 arithmetic_height_condition_holds
    (arithmetic_system_of_density mv_polynomial_property_holds polynomial_specialization_condition_holds_9 arithmetic_height_condition_holds) (even_iff_two_dvd.2 (dvd_trans (by norm_num) dedekind_model_condition_3))
    ((reduced_period_matrix_domain g).matrix_condition_of_reduction_domain finite_matrix_principle_2 finite_matrix_principle_1 is_compatible_lie_extension) M0 hM
    ((reduced_period_matrix_domain g).field_polynomial_complexity_bound finite_matrix_principle_2 finite_matrix_principle_1 exists_congruent_automorphic_nonzero derivation_tuple_condition_holds finite_matrix_estimate_holds (by positivity) M0 dedekind_model_condition_3
      ((dvd_mul_right _ _).trans hM))
  refine fun L _ _ z => (k L z).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (add_nonneg zero_le_one
    (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero L)))))
  beta_reduce
  rw [matrix_parameter_bound, matrix_rank_bound, ← arithmetic_bounds_of_common_scale, add_mul, Finset.sum_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_self_pow (Nat.succ_ne_zero _) _))
    (Finset.sum_le_sum fun n hn => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right finrank_pos
      (Nat.succ_le_succ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hn))))

end

theorem log_bound_of_uniform_degree {norm_kronecker_eq_mul B' : ℕ → ℕ} {A' : ℕ → ℕ → ℕ} (h0 : ∀ g, 0 < norm_kronecker_eq_mul g)
    (h : ∀ g M, M ≠ 0 → norm_kronecker_eq_mul g ∣ M → NumberFieldEmbeddings_1.period_log_height_discriminant_bound g M fun d => A' g M * d ^ B' g) : growth_comparison_condition norm_kronecker_eq_mul A' B' := by
  refine fun g => ⟨h0 g, fun M hM hd τ k _ c₀ y ⟨hτ, _, hζ, _⟩ hc₀ hy => ?_⟩
  haveI : NeZero M := ⟨hM.ne'⟩
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hA := h g M hM.ne' hd
  choose n hn using fun i => theta_coefficient_reindex (M := M) hτ.1 i
  let ζ : k := ⟨_, hζ⟩
  have hζ1 : ζ ^ (8 * M ^ 2) = 1 := by
    refine Subtype.ext ?_
    show ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1
    rw [← zpow_natCast, ← ex_zpow]
    refine Eq.trans ?_ (quadratic_exp_invariant_int_shift 1)
    congr 1
    push_cast; field_simp
  have hb := hA k ⟨τ, algebraMap k ℂ, fun c => y (exi_103.symm c) / ζ ^ n (exi_103.symm c), hτ, ⟨ζ ^ 4, by
      show ex (1 / (8 * M ^ 2)) ^ 4 = _
      rw [ex, ComplexArithmetic.K.ex, ← exp_nat_mul]
      congr 1
      push_cast; field_simp; ring⟩, number_field_evaluation_estimate M τ c₀, hc₀, funext fun c => by
      obtain ⟨i, rfl⟩ := exi_103.surjective c
      have h1 : algebraMap k ℂ (y i) = number_field_evaluation_estimate M τ i / number_field_evaluation_estimate M τ c₀ := hy i
      have h2 : algebraMap k ℂ ζ = ex (1 / (8 * M ^ 2)) := rfl
      have h3 := ex_pow_succ_ne_zero (1 / (8 * M ^ 2))
      simp only [Pi.smul_apply, Function.comp_apply, Equiv.symm_apply_apply, map_div₀, map_pow, h1, h2,
        smul_eq_mul]
      rw [hn i]
      generalize ex (1 / (8 * M ^ 2)) = w at h3 ⊢
      field_simp⟩
  have he : Height.logHeight (fun c : Der_100 g M => y (exi_103.symm c) / ζ ^ n (exi_103.symm c)) =
      Height.logHeight y := by
    rw [← Height.logHeight_comp_equiv (exi_103 (g := g) (M := M)).symm y]
    refine NumberFieldEmbeddings_1.log_height_congr_abs fun v c => ?_
    have wed_100 : v ζ = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg ζ) (by positivity : 8 * M ^ 2 ≠ 0)).1
      (by rw [← map_pow, hζ1, map_one])
    rw [map_div₀, map_pow, wed_100, one_pow, div_one]
    rfl
  rw [← he]
  exact_mod_cast hb

theorem matrix_operator_log_bound : growth_comparison_condition (matrix_dimension_bound FiniteMatrixOperators.size) (matrix_parameter_bound FiniteMatrixOperators.size) (matrix_rank_bound FiniteMatrixOperators.size) :=
  log_bound_of_uniform_degree (matrix_bound_pos _) (uniform_degree_of_level_dvd FiniteMatrixOperators.polynomial_bound_of_size)

end SiegelGeometry.N
