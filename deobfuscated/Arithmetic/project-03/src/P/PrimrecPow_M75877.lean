module
public import P.LocalizedIndicatorWeightSubEq_M51492
public import P.ComplexMatrixBound_M13320
public import P.ExistsCyclotomicCone_M33936
public import P.AevalThetaConstantHomogeneous_M08224
public import P.IntermediatePolynomialOfFiniteSize_M27648
public import P.AbelianHeightBoundOfPolynomialBound_M55241
public import Mathlib.Computability.Partrec

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

private theorem primrec_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem primrec_factorial_1 : Primrec Nat.factorial := by
  have hf : Primrec₂ fun n a : ℕ => (n + 1) * a :=
    Primrec.nat_mul.comp (Primrec.nat_add.comp .fst (.const 1)) .snd
  refine (Primrec.nat_rec₁ 1 hf).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ← ih]

private theorem primrec_matrix_finset : Primrec frame_dimension_bound :=
  Primrec.nat_div.comp (Primrec.nat_mul.comp .id (Primrec.nat_add.comp .id (.const 1))) (.const 2)

private theorem primrec_genus_matrix_size : Primrec genus_matrix_size := by
  have h1 : Primrec fun g : ℕ => 2 * (g + 1) ^ 2 * 4 ^ g :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 2)
      (primrec_pow.comp (Primrec.nat_add.comp .id (.const 1)) (.const 2))) (primrec_pow.comp (.const 4) .id)
  have h2 : Primrec fun g : ℕ => 2 + 2 * g ^ 2 * 2 ^ g :=
    Primrec.nat_add.comp (.const 2) (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (.const 2) (primrec_pow.comp .id (.const 2))) (primrec_pow.comp (.const 2) .id))
  exact Primrec.nat_mul.comp h1 (Primrec.nat_add.comp (primrec_pow.comp h2 .id) (.const 1))

private theorem primrec_matrix_size_bound : Primrec matrix_size_bound_5 := by
  have hs : Primrec fun g : ℕ => frame_dimension_bound g + 1 := Primrec.nat_add.comp primrec_matrix_finset (.const 1)
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 2)
    (primrec_factorial_1.comp hs)) hs) (primrec_pow.comp (.const 2) hs)

private theorem primrec_binary_matrix_finset : Primrec₂ matrix_degree_bound := by
  have analytic_norm_bound_eq : Primrec fun p : ℕ × ℕ => p.2 ^ 2 := primrec_pow.comp .snd (.const 2)
  have h1 : Primrec fun p : ℕ × ℕ => 1 + 4 * p.1 * p.2 ^ 2 :=
    Primrec.nat_add.comp (.const 1) (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 4) .fst) analytic_norm_bound_eq)
  have h2 : Primrec fun p : ℕ × ℕ => 3 ^ (p.1 + 16 * p.1 * p.2 ^ 2) :=
    primrec_pow.comp (.const 3)
      (Primrec.nat_add.comp .fst (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 16) .fst) analytic_norm_bound_eq))
  have h3 : Primrec fun p : ℕ × ℕ => 48 * 3 ^ (p.1 + 16 * p.1 * p.2 ^ 2) * p.2 ^ 6 * matrix_size_bound_5 p.1 :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 48) h2)
      (primrec_pow.comp .snd (.const 6))) (primrec_matrix_size_bound.comp .fst)
  exact Primrec.nat_add.comp h1 h3

theorem computable_dual_polynomial_differentiation : Computable dual_ideal_norm_bound :=
  (Primrec.nat_mul.comp (.const 2) (primrec_binary_matrix_finset.comp .id primrec_genus_matrix_size)).to_comp.of_eq fun g =>
    (dual_ideal_norm_bound.eq_1 g).symm

theorem finite_size_condition_of_four_dvd {g M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) (hle : dual_ideal_norm_bound g ≤ M) :
    finite_size_condition g (1 / genus_matrix_size g) M := by
  have hD : (0 : ℝ) < genus_matrix_size g := by exact_mod_cast genus_matrix_size_pos g
  have hL : 2 * matrix_degree_bound g (genus_matrix_size g) ≤ M := (dual_ideal_norm_bound.eq_1 g).symm.trans_le hle
  refine ⟨one_div_pos.mpr hD, hM, h4, fun g' hg' => ?_, matrix_bound_of_threshold_le (genus_matrix_size_pos g) (by omega),
    matrix_bound_of_threshold_le (genus_matrix_size_pos g) (by omega)⟩
  refine (matrix_bound_of_four_dvd g' hM h4).dist_le_of_approximates_linear (one_div_le_one_div_of_le ?_ ?_)
  · exact_mod_cast genus_matrix_size_pos g'
  · exact_mod_cast genus_matrix_size_mono hg'

theorem matrix_and_independence_conditions : ∀ g : ℕ, 2 ≤ g → ∀ M : ℕ, 0 < M → dual_ideal_norm_bound g ≤ M → 4 ∣ M →
    (∃ T : FramedConeData g M, T.CyclotomicConeConditions) ∧ level_algebraic_relation_condition g M ∧ matrix_dimension_condition g M ∧
      field_polynomial_bound g M := by
  intro g hg M hM hle h4
  have hL := finite_size_condition_of_four_dvd hM h4 hle
  have hF : ∀ g' ≤ g, derivation_rank_condition g' M := fun g' hg' => intermediate_polynomial_of_finite_size (hL.mono hg')
  obtain ⟨hfin, trace_bound_of_entry_bounds, -, -, log_height_rat_cast_le_1⟩ := hF g le_rfl
  exact ⟨exists_cyclotomic_cone dedekind_fiber.exists_integrally_closed_polynomial_quotient dedekind_fiber.dedekind_fiber_ideal_condition
    dedekind_fiber.two_le_height_of_prime_over_mapped_ideal dedekind_fiber.ideal_field_estimate hg hL hF, trace_bound_of_entry_bounds, matrix_condition_of_finite_submodules hfin, log_height_rat_cast_le_1⟩

end w_arith.AbelianHeights_1
