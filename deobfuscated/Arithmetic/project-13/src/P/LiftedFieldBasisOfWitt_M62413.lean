import P.WeightedMatrixConditionDirectSum_M50401
import P.LiftedFieldBasisOne_M54571
import P.LiftedFieldBasisOfWitt_M60068

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

open residue_matrix_of_last_coordinate_identity in
theorem modular_matrix_finset_criterion : modular_family_condition_1 := by
  intro lim exists_complementary_rank_minor levels h_arg_5840 p _ _ W _ D S U lam m hU hI ok o ho ξ coordinate_values ι coordinate_coefficient_family c t hξ h_loc_11991 h_loc_10644
      hoff hunif
  by_cases hc : o + 1 ≤ c ∨ t = 0
  · refine exists_complementary_rank_minor p W D S U lam m hU hI ok o ho ξ coordinate_values hξ h_loc_11991 _ _ hunif (lifted_field_basis_of_witt _) fun k => ?_
    cases k
    · exact ⟨1, by simp [residue_basis_matrix]⟩
    · refine ⟨0, ?_⟩
      simp only [residue_basis_matrix, Matrix.of_apply, ite_true, Int.cast_zero, sub_zero]
      rcases hc with hc | hc
      · exact dvd_mul_of_dvd_left (pow_dvd_pow _ hc) _
      · simp [hc]
  push Not at hc
  obtain ⟨hc, ht⟩ := hc
  have co_mul_vec_eq_map_of_real_mul_vec : c ≤ o := Nat.lt_succ_iff.1 hc
  set u : (padic_matrix_set_transform p)ˣ := Units.mk0 t ht
  set X := exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m)
  set V := binary_residue_family coordinate_coefficient_family X 0 with hV
  set V' : Bool → characteristic_locus → ZMod (p ^ (o + 1)) := fun b ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (V b ω) with hV'
  set e : Unit × Fin (m + 1) → ℝ≥0 := Pi.single ((), ⟨o, ho⟩) 1
  set e' : Unit × Fin (o + 1) → ℝ≥0 := Pi.single ((), Fin.last o) 1 with lie_bracket_eq_zero_of_ne
  set wei_121 : Matrix Unit Bool (witt_vector_ring p) := residue_basis_matrix ((p : witt_vector_ring p) ^ c) with hw0
  have h_loc_23543 : siegel_uniformization_1 fun ω b => V' b ω := uniformization_reduce_pow hunif (k := fun _ => o + 1) fun _ => by omega
  obtain ⟨⟨N, hN, h_le_634, h_loc_1758⟩, N', hN', h_le_3876, h_arg_7687⟩ :=
    levels p W D S U lam m hU hI ok o ho ξ coordinate_values ι coordinate_coefficient_family hξ h_loc_11991 h_loc_10644 hoff hunif
  obtain ⟨C, hC⟩ := h_arg_5840 p W D S U lam m hU hI ok o ho ι c u coordinate_coefficient_family N N' co_mul_vec_eq_map_of_real_mul_vec h_loc_10644 hunif h_le_634 h_loc_1758
      h_le_3876 h_arg_7687
  have hint : coordinate_values V' wei_121 e' = ξ V wei_121 e :=
    exists_complementary_rank_minor p W D S U lam m hU hI ok o ho ξ coordinate_values hξ h_loc_11991 V wei_121 hunif (lifted_field_basis_of_witt _) fun k => by
      cases k
      · exact ⟨1, by simp [hw0, residue_basis_matrix]⟩
      · exact ⟨(p : ℤ) ^ c, by simp [hw0, residue_basis_matrix]⟩
  have hy : coordinate_values V' wei_121 e' = S.G (recursive_weight_bound U) (o + 1) (o + 1)
      (fun ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (coordinate_coefficient_family ω + (p : ZMod (p ^ (m + 1))) ^ c * X ω)) := by
    set L : Bool → ℤ := fun b => if b then (p : ℤ) ^ c else 1 with hL
    have coefficient_norm_4 : L false = 1 := rfl
    have height_bihomogeneous_le : (Matrix.of fun (_ : Unit) β => ((L β : ℤ) : witt_vector_ring p)) = wei_121 := by
      ext _ b
      cases b <;> simp [hL, hw0, residue_basis_matrix]
    have hY := ResidueLinearMap.uniformization_linear_combination h_loc_23543 L coefficient_norm_4
    rw [← height_bihomogeneous_le, ResidueLinearMap.unit_label_weight_identity h_loc_11991.2 h_loc_23543 L coefficient_norm_4, lie_bracket_eq_zero_of_ne, S.eval_single_eq_coordinate ok.pf hY,
        Fin.val_last]
    congr 1
    funext ω
    have hle : o + 1 ≤ m + 1 := by omega
    simp only [Fintype.sum_bool, hL, hV', hV, binary_residue_family, ite_true, Bool.false_eq_true, ite_false,
        zero_mul, add_zero,
      Int.cast_one, one_mul, Int.cast_pow, Int.cast_natCast]
    rw [PrimeLocalAnalysis.residue_reduction_add hle, PrimeLocalAnalysis.reduce_prime_pow_mul hle, PrimeLocalAnalysis.prime_power_reduction_eq_cast_hom hle (_ ^ c), map_pow,
        map_natCast]
    ring
  have htu : ((u : (padic_matrix_set_transform p)ˣ) : padic_matrix_set_transform p) = t := rfl
  have hx : filtration_converges_at_prime p (fun D => unit_action_hom (N.tor p D (transform_padic_unit D u)) • S.G (recursive_weight_bound U) (o + 1) (o + 1)
      (fun ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (coordinate_coefficient_family ω + (p : ZMod (p ^ (m + 1))) ^ c * X ω)))
      (ξ V (residue_basis_matrix ((p : witt_vector_ring p) ^ c * WittVector.teichmuller p t)) e) := by
    have h : filtration_converges_at_prime p (fun D => unit_action_hom (N.tor p D (transform_padic_unit D u)) • ξ V wei_121 e)
        (ξ V (scale_witt_column true u wei_121) e) :=
      hN.2 wei_121 e u (lifted_field_basis_of_witt _)
    have aev_102 : scale_witt_column true u wei_121 = residue_basis_matrix ((p : witt_vector_ring p) ^ c * WittVector.teichmuller p t) := by
      ext _ b
      cases b <;> simp [scale_witt_column, hw0, residue_basis_matrix, htu, mul_comm]
    rw [aev_102, ← hint, hy] at h
    exact h
  have hx' : filtration_converges_at_prime p (fun D => unit_action_hom (N'.tor p D (transform_padic_unit D u⁻¹)) • S.G (recursive_weight_bound U)
      (o + 1) (o + 1)
      (fun ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (coordinate_coefficient_family ω + (p : ZMod (p ^ (m + 1))) ^ c * X ω)))
      (coordinate_values V' (residue_basis_matrix ((p : witt_vector_ring p) ^ c * WittVector.teichmuller p t)) e') := by
    have h : filtration_converges_at_prime p (fun D => unit_action_hom (N'.tor p D (transform_padic_unit D u⁻¹)) • coordinate_values V' wei_121 e')
        (coordinate_values V' (scale_witt_column false u⁻¹ wei_121) e') :=
      hN'.2 wei_121 e' u⁻¹ (lifted_field_basis_of_witt _)
    have hfr : IntegralDifferentialBasis (scale_witt_column false u⁻¹ wei_121) := by
      refine linearIndependent_unique_iff.2 fun h0 => ?_
      have := congrFun h0 false
      simp [scale_witt_column, hw0, residue_basis_matrix, htu, ht] at this
    have hunit : coordinate_values V' (Matrix.of fun α l =>
        WittVector.teichmuller p t * scale_witt_column false u⁻¹ wei_121 α l) e' =
        coordinate_values V' (scale_witt_column false u⁻¹ wei_121) e' := h_loc_11991.2.unit V' (scale_witt_column false u⁻¹ wei_121) e'
            (fun _ => WittVector.teichmuller p t) h_loc_23543 hfr
      fun _ => (Ne.isUnit ht).map (WittVector.teichmuller p)
    have height_bihomogeneous_le : (Matrix.of fun α l => WittVector.teichmuller p t * scale_witt_column false u⁻¹ wei_121 α l) =
        residue_basis_matrix ((p : witt_vector_ring p) ^ c * WittVector.teichmuller p t) := by
      ext _ b
      cases b
      · simp [scale_witt_column, hw0, residue_basis_matrix, htu, ← map_mul, mul_inv_cancel₀ ht]
      · simp [scale_witt_column, hw0, residue_basis_matrix, mul_comm]
    rw [← hunit, height_bihomogeneous_le, hy] at h
    exact h
  exact ResidueLinearMap.eq_of_square_corner_bounds_1 lim hx' hx ⟨C, hC⟩

end w_arith.AllDegreesForm_1.ExactFibreBounds

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

def is_nonzero_mod_prime : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : prime_measure_space_2 p) (n : ℕ) (ζ : IndependentSum W n)
      (ξ : local_measure_index W n) (κ : ℝ)
    (Z X : characteristic_locus → ZMod (p ^ n)) (L : ZMod (p ^ n) → Sig_100 W.M), SumPullbackCompatibility ζ ξ κ → SumUniformizationConditions ζ ξ →
    siegel_uniformization_1 (fun ω b => binary_residue_family Z X 0 b ω) → (∀ z, level_set_compatibility ζ ξ (binary_residue_family Z X z) false (L z)) →
    signed_level_realization_condition_2 ξ (binary_residue_family Z X 0) L

def is_unit_mod_prime : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : prime_measure_space_2 p) (n : ℕ) (ζ : IndependentSum W n) (ξ : local_measure_index W n)
    (V : Bool → characteristic_locus → ZMod (p ^ n)) (L : ZMod (p ^ n) → Sig_100 W.M), p ≠ 2 → SumUniformizationConditions ζ ξ →
    siegel_uniformization_1 (fun ω b => V b ω) → signed_level_realization_condition_2 ξ V L → signed_level_realization_condition_1 ξ V L

def is_square_mod_prime : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : prime_measure_space_2 p) (m : ℕ) (ζ : IndependentSum W (m + 1))
      (ξ : local_measure_index W (m + 1))
    (V : Bool → characteristic_locus → ZMod (p ^ (m + 1))) (L : ZMod (p ^ (m + 1)) → Sig_100 W.M), SumUniformizationConditions ζ ξ →
    siegel_uniformization_1 (fun ω b => V b ω) → signed_level_realization_condition_1 ξ V L → ∀ (z y : witt_vector_ring p) (a : Unit × Fin (m + 1) → ℝ≥0),
      ∃ c : ℝ, ∀ᶠ D in atTop, ∀ x : witt_vector_ring p, (WittVector.frobenius)^[D + m] x = z →
        SquareCornerBounds (unit_action_hom (lie_weight_condition_of_integral_eigenvalues L D x) • ξ V (residue_basis_matrix y) a) (ξ V (residue_basis_matrix (y + z)) a) (c / (p : ℝ) ^ D)

def modular_prime_condition_2 : Prop := even_theta_bound_1 fun {p} _ _ {W} _ S U lam o =>
  ∀ (ξ : local_measure_index W (o + 1)) (ι : ℕ ↪ ℕ) (Ω : Fin_101.{0} (padic_matrix_set_transform p))
      (X : EquivariantPrimeFamily o Ω (pri_101 p (recursive_weight_bound U) (recursive_weight_bound U)))
    (φ : Ω.toint_102.Hom W.M.toint_102) (hφ : Fin_101.is_measure_preserving φ), local_index_and_sum_pullback S U lam o ξ →
    (∀ N, weighted_bound_condition N → Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.ζ N) = S.blo_106 (recursive_weight_bound U) lam ι N) →
    siegel_uniformization_1 (fun ω b => binary_residue_family (exists_valuation_comparison_family ι (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o)) (exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p o)) 0 b ω) ∧
    ∀ z, level_set_compatibility (S.exists_simultaneous_valuation_witness (recursive_weight_bound U) (o + 1)) ξ
        (binary_residue_family (exists_valuation_comparison_family ι (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o)) (exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p o)) z) false
      ((X.energy_gap_le_perturbed_norm_sq z).map hφ)

def prime_residue_bound_2 : Prop := even_theta_bound_1 fun {p} _ _ {W} _ S U lam o =>
  ∀ (ξ : local_measure_index W (o + 1)) (ι : ℕ ↪ ℕ) (Ω : Fin_101.{0} (padic_matrix_set_transform p))
      (X : EquivariantPrimeFamily o Ω (pri_101 p (recursive_weight_bound U) (recursive_weight_bound U)))
    (φ : Ω.toint_102.Hom W.M.toint_102) (hφ : Fin_101.is_measure_preserving φ), local_index_and_sum_pullback S U lam o ξ →
    (∀ N, weighted_bound_condition N → Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.ζ N) = S.blo_106 (recursive_weight_bound U) lam ι N) →
    ((X.energy_gap_le_perturbed_norm_sq 0).map hφ).up =
      ξ (binary_residue_family (exists_valuation_comparison_family ι (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o)) (exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p o)) 0) (residue_basis_matrix 0)
          (Pi.single ((), Fin.last o) 1)

def modular_prime_hypothesis : Prop := even_theta_bound_1 fun {p} _ _ _ _ S U lam m =>
  (∀ o, ∃ coordinate_values, local_index_and_sum_pullback S U lam o coordinate_values) → (witt_test_condition S U lam m fun _ => True) →
      theta_measure_condition_1 S U lam →
    ∀ ξ, local_index_and_sum_pullback S U lam m ξ → independent_sum_matrix_condition (S.exists_simultaneous_valuation_witness (recursive_weight_bound U) (m + 1)) ξ (pri_101 p (recursive_weight_bound U) (recursive_weight_bound U))

end w_arith.AllDegreesForm_1.ExactFibreBounds

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

theorem even_theta_bound_of_residue_condition (h_arg_5840 : is_nonzero_mod_prime) (special_linear_element_1 : is_unit_mod_prime)
    (product : is_square_mod_prime) (levels : modular_prime_condition_2) (base : prime_residue_bound_2) :
    even_theta_bound_1 fun S U lam _ => theta_measure_condition_1 S U lam := by
  intro p _ _ W _ Dg S U lam _ hU hI ok o ξ ι Ω X φ hφ hξ e z
  have odd : p ≠ 2 := by have := S.meromorphic_data; omega
  obtain ⟨eventually_norm_sub_fderiv_le_second_variable, norm_kronecker_eq_mul⟩ := levels p W Dg S U lam o hU hI ok ξ ι Ω X φ hφ hξ e
  have T := h_arg_5840 p W (o + 1) _ ξ _ (exists_valuation_comparison_family ι (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o)) (exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p o))
      (fun y => (X.energy_gap_le_perturbed_norm_sq y).map hφ)
    hξ.2 hξ.1.1 eventually_norm_sub_fderiv_le_second_variable norm_kronecker_eq_mul
  have PeriodIsogenyData := special_linear_element_1 p W (o + 1) _ ξ _ _ odd hξ.1.1 eventually_norm_sub_fderiv_le_second_variable T
  obtain ⟨c, hc⟩ := product p W o _ ξ _ _ hξ.1.1 eventually_norm_sub_fderiv_le_second_variable PeriodIsogenyData z 0 (Pi.single ((), Fin.last o) 1)
  refine ⟨c, hc.mono fun M hM x hx => ?_⟩
  rw [base p W Dg S U lam o hU hI ok ξ ι Ω X φ hφ hξ e]
  simpa using hM x hx

theorem prime_residue_of_height_one_bound (h_arg_5840 : is_nonzero_mod_prime) (special_linear_element_1 : is_unit_mod_prime)
    (product : is_square_mod_prime) (levels : modular_prime_condition_2) (base : prime_residue_bound_2)
    (polynomial_bound_of_height_one : modular_prime_hypothesis) :
    prime_residue_condition_8 := by
  intro p _ _ W _ Dg S U lam m hU hI ok full agree ξ hξ
  exact polynomial_bound_of_height_one p W Dg S U lam m hU hI ok full agree
    (even_theta_bound_of_residue_condition h_arg_5840 special_linear_element_1 product levels base p W Dg S U lam m hU hI ok) ξ hξ

end w_arith.AllDegreesForm_1.ExactFibreBounds

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

namespace is_nonzero_mod_prime

variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ}

def parameter_matrix (r : ℤ) : Matrix Bool Bool ℤ :=
  Matrix.of fun α β => if α then (if β then 1 else 0) else (if β then r else 1)

omit [Fact p.Prime] in
theorem binary_residue_family_eq_matrix_sum (Z X : characteristic_locus → ZMod (p ^ n)) (z : ZMod (p ^ n)) :
    binary_residue_family Z X z = fun α ω => ∑ β, ((parameter_matrix (z.val : ℤ) α β : ℤ) : ZMod (p ^ n)) * binary_residue_family Z
        X 0 β ω := by
  funext α ω
  cases α <;> simp [binary_residue_family, parameter_matrix]
  ring

omit [Fact p.Prime] in
theorem uniformization_reindex {Z X : characteristic_locus → ZMod (p ^ n)} (h : siegel_uniformization_1 fun ω b => binary_residue_family Z X 0 b ω)
    (z : ZMod (p ^ n)) :
    siegel_uniformization_1 fun ω b => binary_residue_family Z X z b ω :=
  h.siegel_uniformization_of_ker_eq fun ω ω' => by
    simp only [funext_iff, Bool.forall_bool, binary_residue_family, zero_mul, add_zero, Bool.false_eq_true,
        ite_false, ite_true]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h1, h2], h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h2] at h1; exact add_right_cancel h1, h2⟩

omit [NeZero p] in
theorem lifted_basis_of_coeff_zero {w : Matrix Unit Bool (witt_vector_ring p)} (h : (w () false).coeff 0 ≠ 0) :
    IntegralDifferentialBasis w := by
  refine linearIndependent_unique_iff.2 fun h0 => h ?_
  simpa using congrFun h0 false

omit [NeZero p] in
theorem lifted_field_basis_of_witt (y : witt_vector_ring p) : IntegralDifferentialBasis (residue_basis_matrix y) :=
  lifted_basis_of_coeff_zero (by simp [residue_basis_matrix])

omit [NeZero p] in
theorem residue_basis_matrix_add_cast (r : ℤ) (s : witt_vector_ring p) :
    residue_basis_matrix s * (parameter_matrix r).map (Int.cast : ℤ → witt_vector_ring p) = residue_basis_matrix ((r : witt_vector_ring p) + s) := by
  refine Matrix.ext fun α β => ?_
  cases β <;> simp [Matrix.mul_apply, residue_basis_matrix, parameter_matrix]
  ring

end is_nonzero_mod_prime

open is_nonzero_mod_prime in
theorem nonzero_mod_prime : is_nonzero_mod_prime := by
  intro p _ _ W n ζ ξ κ Z X L hF _ hU hL z t y a
  have h_loc_12974 := uniformization_reindex hU z
  have pull : ∀ s, ξ (binary_residue_family Z X z) (residue_basis_matrix s) a =
      ξ (binary_residue_family Z X 0) (residue_basis_matrix ((z.val : witt_vector_ring p) + s)) a := by
    intro s
    have e := hF.pull (binary_residue_family Z X 0) (parameter_matrix (z.val : ℤ)) (residue_basis_matrix s) a hU
      (by rw [binary_residue_family_eq_matrix_sum Z X z] at h_loc_12974; exact h_loc_12974) (lifted_field_basis_of_witt s)
    rw [← binary_residue_family_eq_matrix_sum, residue_basis_matrix_add_cast] at e
    simpa using e
  have hframe : IntegralDifferentialBasis (scale_witt_column false t (residue_basis_matrix (y - (z.val : witt_vector_ring p)))) :=
    lifted_basis_of_coeff_zero (by simp [scale_witt_column, residue_basis_matrix])
  have e1 : ξ (binary_residue_family Z X 0) (residue_basis_matrix y) a =
      ξ (binary_residue_family Z X z) (residue_basis_matrix (y - (z.val : witt_vector_ring p))) a := by
    rw [pull, add_sub_cancel]
  have e2 : ξ (binary_residue_family Z X 0) (residue_basis_matrix ((z.val : witt_vector_ring p) + WittVector.teichmuller p
      ((t⁻¹ : (padic_matrix_set_transform p)ˣ) : padic_matrix_set_transform p) *
      (y - (z.val : witt_vector_ring p)))) a = ξ (binary_residue_family Z X z)
          (scale_witt_column false t (residue_basis_matrix (y - (z.val : witt_vector_ring p)))) a := by
    rw [← pull, ← hF.unit (binary_residue_family Z X z) _ a
        (fun _ => WittVector.teichmuller p ((t⁻¹ : (padic_matrix_set_transform p)ˣ) : padic_matrix_set_transform p)) h_loc_12974 hframe
      fun _ => (Units.isUnit _).map (WittVector.teichmuller p)]
    congr 1
    ext α β
    cases β
    · simp [scale_witt_column, residue_basis_matrix, ← mul_assoc, ← map_mul]
    · simp [scale_witt_column, residue_basis_matrix]
  have h := (hL z).2 _ a t (lifted_field_basis_of_witt (y - (z.val : witt_vector_ring p)))
  beta_reduce at h ⊢
  rw [← e1, ← e2] at h
  exact h

end w_arith.AllDegreesForm_1.ExactFibreBounds

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform prime_measure_space_2)

namespace is_unit_mod_prime

theorem filtration_tendsto_smul {p : ℕ} {L : Type} [CompleteValuedLattice L] {e f : ℕ → lattice_automorphism_subgroup L} {x : ℕ → Mri_100 L}
    {y z : Mri_100 L}
    (h : filtration_converges_at_prime p (fun D => e D • x D) y) (h' : filtration_converges_at_prime p (fun D => f D • y) z) :
    filtration_converges_at_prime p (fun D => f D • e D • x D) z := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨c + c', ?_⟩
  filter_upwards [hc, hc'] with D hD hD'
  exact add_div c c' _ ▸ (hD.smul (f D)).trans hD'

variable {p : ℕ} [Fact p.Prime]

theorem teichmuller_neg_one (hp : p ≠ 2) : WittVector.teichmuller p (-1 : padic_matrix_set_transform p) = -1 := by
  have sq : WittVector.teichmuller p (-1 : padic_matrix_set_transform p) * WittVector.teichmuller p (-1 : padic_matrix_set_transform p) = 1 := by
    rw [← map_mul, neg_one_mul, neg_neg, map_one]
  refine (mul_self_eq_one_iff.1 sq).resolve_left fun h => ?_
  have h0 := congrArg (fun x : witt_vector_ring p => x.coeff 0) h
  simp only [WittVector.teichmuller_coeff_zero, WittVector.one_coeff_zero] at h0
  have two : ((2 : ℕ) : padic_matrix_set_transform p) = 0 := by push_cast; linear_combination -h0
  have dvd : p ∣ 2 := (CharP.cast_eq_zero_iff (padic_matrix_set_transform p) p 2).1 two
  exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 dvd)

theorem transform_neg_one (D : ℕ) : transform_padic_unit D (-1 : (padic_matrix_set_transform p)ˣ) = -1 :=
  Units.ext (by simp [transform_padic_unit])

variable {W : prime_measure_space_2 p} {n : ℕ}

theorem unit_action_inverse_product (L : ZMod (p ^ n) → Sig_100 W.M) (D : ℕ) (w : ZMod (p ^ n)) (u : (padic_matrix_set_transform p)ˣ) :
    unit_action_hom (residue_unit L D w (pam_100 D (u : padic_matrix_set_transform p))) =
      unit_action_hom ((L 0).tor p D (transform_padic_unit D u⁻¹)) * unit_action_hom ((L (w * 2⁻¹)).tor p D (transform_padic_unit D (-1))) *
        unit_action_hom ((L 0).tor p D (transform_padic_unit D (-1))) * unit_action_hom ((L 0).tor p D (transform_padic_unit D u)) := by
  have h : pam_100 D (u : padic_matrix_set_transform p) ≠ 0 := (transform_padic_unit D u).ne_zero
  have hu : Units.mk0 (pam_100 D (u : padic_matrix_set_transform p)) h = transform_padic_unit D u := Units.ext rfl
  have hi : transform_padic_unit D u⁻¹ = (transform_padic_unit D u)⁻¹ := map_inv (Units.map _) u
  unfold residue_unit
  simp only [h, ↓reduceDIte]
  rw [hu, distinguished_exponent_value, hi, transform_neg_one]
  simp only [map_mul, map_inv, mul_assoc]

end is_unit_mod_prime

open is_unit_mod_prime in
theorem unit_mod_prime : is_unit_mod_prime := by
  intro p _ _ W n ζ ξ V L hp h_loc_17530 hU hT w t y a
  by_cases ht : t = 0
  · subst ht
    refine ⟨0, .of_forall fun D => ?_⟩
    have root : pam_100 D (0 : padic_matrix_set_transform p) = 0 := map_zero _
    beta_reduce
    simp only [root, residue_unit_zero, map_one, one_smul, zero_div, WittVector.teichmuller_zero, zero_mul,
        add_zero]
    exact SquareCornerBounds.exists_root_reflection_matrix _ le_rfl
  · set u := Units.mk0 t ht
    have step := filtration_tendsto_smul (filtration_tendsto_smul
        (filtration_tendsto_smul (hT 0 u y a) (hT 0 (-1) _ a))
      (hT (w * 2⁻¹) (-1) _ a)) (hT 0 u⁻¹ _ a)
    convert step using 1
    · funext D
      rw [show t = (u : padic_matrix_set_transform p) from rfl, unit_action_inverse_product, mul_smul, mul_smul, mul_smul]
    · have hframe : IntegralDifferentialBasis (residue_basis_matrix (y + WittVector.teichmuller p t * (w.val : witt_vector_ring p))) := by
        refine linearIndependent_unique_iff.2 fun h => ?_
        have h1 := congrFun h false
        simp [residue_basis_matrix] at h1
      refine h_loc_17530.congr V _ _ a hU hframe fun _ l => ?_
      cases l
      · simp [residue_basis_matrix]
      · simp only [residue_basis_matrix, Matrix.of_apply, ite_true, ZMod.val_zero, Nat.cast_zero, sub_zero,
            zero_add, inv_inv,
          Units.val_inv_eq_inv_val, Units.val_neg, Units.val_one, inv_neg, inv_one,
              teichmuller_neg_one hp]
        rw [show (u : padic_matrix_set_transform p) = t from rfl]
        have h_loc_10516 : WittVector.teichmuller p t * WittVector.teichmuller p t⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ ht, map_one]
        have hw : (p : witt_vector_ring p) ^ n ∣ (w.val : witt_vector_ring p) - 2 * ((w * 2⁻¹).val : witt_vector_ring p) := by
          have hcop : Nat.Coprime 2 (p ^ n) :=
            ((Nat.coprime_primes Nat.prime_two Fact.out).2 (Ne.symm hp)).pow_right n
          have h2 : (2 : ZMod (p ^ n)) * 2⁻¹ = 1 := by exact_mod_cast ZMod.coe_mul_inv_eq_one 2 hcop
          have hz : (((w.val : ℤ) - 2 * ((w * 2⁻¹).val : ℤ) : ℤ) : ZMod (p ^ n)) = 0 := by
            push_cast
            simp only [ZMod.natCast_val, ZMod.cast_id', id]
            rw [mul_left_comm, h2, mul_one, sub_self]
          have hd := map_dvd (Int.castRingHom (witt_vector_ring p))
              ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hz)
          rw [Int.coe_castRingHom] at hd
          push_cast at hd
          exact hd
        convert hw.mul_left (WittVector.teichmuller p t) using 1
        linear_combination (-y) * h_loc_10516

end w_arith.AllDegreesForm_1.ExactFibreBounds

end

end
