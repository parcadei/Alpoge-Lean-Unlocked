import P.ExistsUniformAdjointResidualBound_M47487
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open scoped ContDiff

namespace ProjectiveVarieties_1.centralizes_rational_vector
namespace decode_assignment
variable {n : ℕ} {F F' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace ℂ F'] [IsScalarTower ℝ ℂ F']

def exists_denominator_dual_derivation_basis (c : ℂ) (j : Fin n) : (E n →L[ℝ] F) →L[ℝ] F :=
  (1 / 2 : ℂ) • (ContinuousLinearMap.apply ℝ F (Pi.single j 1) + c • ContinuousLinearMap.apply ℝ F (Pi.single j I))
theorem dual_derivation_basis_apply (c : ℂ) (j : Fin n) (L : E n →L[ℝ] F) : exists_denominator_dual_derivation_basis c j L = (1 / 2 : ℂ) • (L (Pi.single j 1) + c • L (Pi.single j I)) := rfl
def deriv_eval_eq_sum_linear_coeff_mul_deriv (c : ℂ) (j : Fin n) (f : E n → F) (y : E n) : F := exists_denominator_dual_derivation_basis c j (fderiv ℝ f y)

variable {c c' : ℂ} {j k : Fin n} {f : E n → F} {y : E n}

theorem abs_val_form_le {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : E n → X} (h : ContDiffAt ℝ ∞ f y) : HasFDerivAt f (fderiv ℝ f y) y :=
  (h.differentiableAt (by simp)).hasFDerivAt
theorem smooth_fderiv {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : E n → X} (h : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ ∞ (fderiv ℝ f) y :=
  h.fderiv_right (m := ∞) le_rfl
theorem cont_diff_at_linear_comp (T : F →L[ℂ] F') (h : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ ∞ (fun z => T (f z)) y :=
  (T.restrictScalars ℝ).contDiff.contDiffAt.comp y h
theorem cont_diff_at_smul {φ : E n → ℂ} (hφ : ContDiffAt ℝ ∞ φ y) (h : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ ∞ (fun z => φ z • f z) y := hφ.smul h
theorem smooth_deriv_eval (h : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ ∞ (deriv_eval_eq_sum_linear_coeff_mul_deriv c j f) y :=
  (exists_denominator_dual_derivation_basis (F := F) c j).contDiff.contDiffAt.comp y (smooth_fderiv h)

theorem deriv_comp_continuous_linear_map (T : F →L[ℂ] F') (h : ContDiffAt ℝ ∞ f y) : deriv_eval_eq_sum_linear_coeff_mul_deriv c j (fun z => T (f z)) y = T (deriv_eval_eq_sum_linear_coeff_mul_deriv c j f y) := by
  have e : fderiv ℝ (fun z => T (f z)) y = (T.restrictScalars ℝ).comp (fderiv ℝ f y) :=
    ((T.restrictScalars ℝ).hasFDerivAt.comp y (abs_val_form_le h)).fderiv
  rw [deriv_eval_eq_sum_linear_coeff_mul_deriv, e, deriv_eval_eq_sum_linear_coeff_mul_deriv, dual_derivation_basis_apply, dual_derivation_basis_apply, map_smul, map_add, map_smul]
  rfl

theorem pos_def_sum_congruences {J : Type} [Fintype J] {g : J → E n → F} (h : ∀ s, ContDiffAt ℝ ∞ (g s) y) :
    deriv_eval_eq_sum_linear_coeff_mul_deriv c j (fun z => ∑ s, g s z) y = ∑ s, deriv_eval_eq_sum_linear_coeff_mul_deriv c j (g s) y := by
  rw [deriv_eval_eq_sum_linear_coeff_mul_deriv, (HasFDerivAt.fun_sum fun s _ => abs_val_form_le (h s)).fderiv, map_sum]
  rfl

theorem coordinate_derivative_scalar_product {φ : E n → ℂ} (hφ : ContDiffAt ℝ ∞ φ y) (h : ContDiffAt ℝ ∞ f y) :
    deriv_eval_eq_sum_linear_coeff_mul_deriv c j (fun z => φ z • f z) y = φ y • deriv_eval_eq_sum_linear_coeff_mul_deriv c j f y + deriv_eval_eq_sum_linear_coeff_mul_deriv c j φ y • f y := by
  rw [deriv_eval_eq_sum_linear_coeff_mul_deriv, ((abs_val_form_le hφ).fun_smul (abs_val_form_le h)).fderiv]
  simp only [deriv_eval_eq_sum_linear_coeff_mul_deriv, dual_derivation_basis_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  module

theorem coordinate_derivatives_commute [CompleteSpace F] (h : ContDiffAt ℝ ∞ f y) : deriv_eval_eq_sum_linear_coeff_mul_deriv c j (deriv_eval_eq_sum_linear_coeff_mul_deriv c' k f) y = deriv_eval_eq_sum_linear_coeff_mul_deriv c' k (deriv_eval_eq_sum_linear_coeff_mul_deriv c j f) y := by
  have e : ∀ c j, fderiv ℝ (deriv_eval_eq_sum_linear_coeff_mul_deriv c j f) y = (exists_denominator_dual_derivation_basis c j).comp (fderiv ℝ (fderiv ℝ f) y) := fun c j =>
    ((exists_denominator_dual_derivation_basis (F := F) c j).hasFDerivAt.comp y (abs_val_form_le (smooth_fderiv h))).fderiv
  have s := (h.isSymmSndFDerivAt (by simp)).eq
  rw [deriv_eval_eq_sum_linear_coeff_mul_deriv, e, deriv_eval_eq_sum_linear_coeff_mul_deriv, e]
  simp only [dual_derivation_basis_apply, ContinuousLinearMap.comp_apply]
  rw [s (Pi.single k 1) (Pi.single j 1), s (Pi.single k 1) (Pi.single j I), s (Pi.single k I) (Pi.single j 1), s (Pi.single k I) (Pi.single j I)]
  module

theorem exists_dual_tangent_expansion (L : E n →L[ℝ] F) (X : E n) : L X = ∑ j, X j • exists_denominator_dual_derivation_basis (-I) j L + ∑ j, starRingEnd ℂ (X j) • exists_denominator_dual_derivation_basis I j L := by
  have e : X = ∑ j, ((X j).re • (Pi.single j 1 : E n) + (X j).im • (Pi.single j I : E n)) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply, Finset.sum_add_distrib]
  conv_lhs => rw [e, map_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_add, map_smul, map_smul, dual_derivation_basis_apply, dual_derivation_basis_apply, ← algebraMap_smul ℂ (X j).re, ← algebraMap_smul ℂ (X j).im]
  match_scalars <;> apply Complex.ext <;> simp <;> ring

theorem subst_coeff_eq_sum (ξ : E n →L[ℝ] ℂ) : ξ = ∑ j, exists_denominator_dual_derivation_basis (-I) j ξ • derivation_eq_on_transcendence_basis j + ∑ j, exists_denominator_dual_derivation_basis I j ξ • exists_alg_equiv_of_fixed_values (derivation_eq_on_transcendence_basis j) := by
  refine ContinuousLinearMap.ext fun X => ?_
  rw [exists_dual_tangent_expansion ξ X]
  simp [derivation_eq_on_transcendence_basis, exists_alg_equiv_of_fixed_values, mul_comm]

theorem coordinate_composition_expansion (X : E n →L[ℝ] E n) (j : Fin n) : derivation_eq_on_transcendence_basis j ∘L dist_le_of_approximates_linear X = ∑ k, exists_denominator_dual_derivation_basis I k (derivation_eq_on_transcendence_basis j ∘L X) • exists_alg_equiv_of_fixed_values (derivation_eq_on_transcendence_basis k) := by
  have a1 : ∀ k : Fin n, I • (Pi.single k 1 : E n) = Pi.single k I := fun k => by rw [← Pi.single_smul', smul_eq_mul, mul_one]
  have a2 : ∀ k : Fin n, I • (Pi.single k I : E n) = -Pi.single k 1 := fun k => by rw [← Pi.single_smul', smul_eq_mul, I_mul_I, Pi.single_neg]
  have a3 : ∀ w, (derivation_eq_on_transcendence_basis j ∘L dist_le_of_approximates_linear X) w = (1 / 2 : ℂ) * (X w j + I * X (I • w) j) := fun w => by simp [derivation_eq_on_transcendence_basis, dist_le_of_approximates_linear, coordinate_relation_set]; ring
  have le_one_sub_inv_mul : ∀ w, (derivation_eq_on_transcendence_basis j ∘L X) w = X w j := fun _ => rfl
  have h1 : ∀ k, exists_denominator_dual_derivation_basis (-I) k (derivation_eq_on_transcendence_basis j ∘L dist_le_of_approximates_linear X) = 0 := fun k => by
    rw [dual_derivation_basis_apply, a3, a3, a1, a2, map_neg, Pi.neg_apply]
    simp only [smul_eq_mul]
    linear_combination (1 / 4 * X (Pi.single k 1) j) * I_mul_I
  have h2 : ∀ k, exists_denominator_dual_derivation_basis I k (derivation_eq_on_transcendence_basis j ∘L dist_le_of_approximates_linear X) = exists_denominator_dual_derivation_basis I k (derivation_eq_on_transcendence_basis j ∘L X) := fun k => by
    rw [dual_derivation_basis_apply, dual_derivation_basis_apply, a3, a3, le_one_sub_inv_mul, le_one_sub_inv_mul, a1, a2, map_neg, Pi.neg_apply]
    simp only [smul_eq_mul]
    linear_combination (-1 / 4 * X (Pi.single k 1) j) * I_mul_I
  rw [subst_coeff_eq_sum (derivation_eq_on_transcendence_basis j ∘L dist_le_of_approximates_linear X)]
  simp only [h1, h2, zero_smul, Finset.sum_const_zero, zero_add]

omit [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] in
theorem ad_kernel_stable {J : Type} [Fintype J] (u : J → J → F) (h : ∀ s t, u s t = -u t s) : ∑ s, ∑ t, u s t = 0 := by
  have e : ∑ s, ∑ t, u s t = -∑ s, ∑ t, u s t := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun t _ => h t s
  have e2 : (2 : ℂ) • ∑ s, ∑ t, u s t = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.2 e
  exact (smul_eq_zero.1 e2).resolve_left two_ne_zero

section gen
variable {J : Type} [Fintype J] (A : J → F →L[ℂ] F) (κ : J → ℂ) (ι : J → Fin n)
def ideal_tuple_condition (f : E n → F) (y : E n) : F := ∑ s, A s (deriv_eval_eq_sum_linear_coeff_mul_deriv (κ s) (ι s) f y)

theorem smooth_tuple_operator (h : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ ∞ (ideal_tuple_condition A κ ι f) y := ContDiffAt.sum fun s _ => cont_diff_at_linear_comp (A s) (smooth_deriv_eval h)
theorem operator_comp_linear (T : F →L[ℂ] F) (h : ContDiffAt ℝ ∞ f y) : ideal_tuple_condition A κ ι (fun z => T (f z)) y = ∑ s, A s (T (deriv_eval_eq_sum_linear_coeff_mul_deriv (κ s) (ι s) f y)) :=
  Finset.sum_congr rfl fun s _ => by rw [deriv_comp_continuous_linear_map T h]
theorem ideal_tuple_map_sum {J' : Type} [Fintype J'] {g : J' → E n → F} (h : ∀ s, ContDiffAt ℝ ∞ (g s) y) :
    ideal_tuple_condition A κ ι (fun z => ∑ s, g s z) y = ∑ s, ideal_tuple_condition A κ ι (g s) y := by
  simp only [ideal_tuple_condition, pos_def_sum_congruences h, map_sum]
  exact Finset.sum_comm
theorem differential_operator_smul {φ : E n → ℂ} (hφ : ContDiffAt ℝ ∞ φ y) (h : ContDiffAt ℝ ∞ f y) :
    ideal_tuple_condition A κ ι (fun z => φ z • f z) y = φ y • ideal_tuple_condition A κ ι f y + ∑ s, deriv_eval_eq_sum_linear_coeff_mul_deriv (κ s) (ι s) φ y • A s (f y) := by
  simp only [ideal_tuple_condition, coordinate_derivative_scalar_product hφ h, map_add, map_smul, Finset.sum_add_distrib, Finset.smul_sum]
theorem ideal_tuple_congr {g : E n → F} (h : f =ᶠ[𝓝 y] g) : ideal_tuple_condition A κ ι f y = ideal_tuple_condition A κ ι g y := by
  simp only [ideal_tuple_condition, deriv_eval_eq_sum_linear_coeff_mul_deriv, h.fderiv_eq]
theorem operator_commutator_eq_smul (T : F →L[ℂ] F) (w : ℂ) (hT : ∀ s, T * A s - A s * T = w • A s) (h : ContDiffAt ℝ ∞ f y) :
    T (ideal_tuple_condition A κ ι f y) - ideal_tuple_condition A κ ι (fun z => T (f z)) y = w • ideal_tuple_condition A κ ι f y := by
  rw [operator_comp_linear A κ ι T h, ideal_tuple_condition, map_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
  exact Finset.sum_congr rfl fun s _ => congrArg (fun S : F →L[ℂ] F => S (deriv_eval_eq_sum_linear_coeff_mul_deriv (κ s) (ι s) f y)) (hT s)
theorem derivative_weighted_sum (T : F →L[ℂ] F) (w : J → ℂ) (hT : ∀ s, A s * T + T * A s = w s • 1) (h : ContDiffAt ℝ ∞ f y) :
    T (ideal_tuple_condition A κ ι f y) + ideal_tuple_condition A κ ι (fun z => T (f z)) y = ∑ s, w s • deriv_eval_eq_sum_linear_coeff_mul_deriv (κ s) (ι s) f y := by
  rw [operator_comp_linear A κ ι T h, ideal_tuple_condition, map_sum, add_comm, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => congrArg (fun S : F →L[ℂ] F => S (deriv_eval_eq_sum_linear_coeff_mul_deriv (κ s) (ι s) f y)) (hT s)
theorem tuple_operator_anticommutes (T : F →L[ℂ] F) (hT : ∀ s, A s * T + T * A s = 0) (h : ContDiffAt ℝ ∞ f y) :
    ideal_tuple_condition A κ ι (fun z => T (f z)) y = -T (ideal_tuple_condition A κ ι f y) := by
  have := derivative_weighted_sum A κ ι T 0 (fun s => by rw [hT, Pi.zero_apply, zero_smul]) h
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] at this
  exact eq_neg_of_add_eq_zero_right this
theorem tuple_operator_square_zero [CompleteSpace F] (hA : ∀ s t, A s * A t + A t * A s = 0) (h : ContDiffAt ℝ ∞ f y) : ideal_tuple_condition A κ ι (ideal_tuple_condition A κ ι f) y = 0 := by
  have e := ideal_tuple_map_sum A κ ι (g := fun s z => A s (deriv_eval_eq_sum_linear_coeff_mul_deriv (κ s) (ι s) f z)) fun s => cont_diff_at_linear_comp (A s) (smooth_deriv_eval h)
  refine e.trans ?_
  simp only [fun s => operator_comp_linear A κ ι (A s) (smooth_deriv_eval (c := κ s) (j := ι s) h)]
  refine ad_kernel_stable _ fun s t => ?_
  rw [coordinate_derivatives_commute h]
  exact eq_neg_of_add_eq_zero_left (congrArg (fun S : F →L[ℂ] F => S _) (hA t s))
theorem tuple_operator_product_rule (hA : ∀ s t, A s * A t + A t * A s = 0) {φ : E n → ℂ} (hφ : ContDiffAt ℝ ∞ φ y) (h : ContDiffAt ℝ ∞ f y) :
    ideal_tuple_condition A κ ι (fun z => ∑ t, deriv_eval_eq_sum_linear_coeff_mul_deriv (κ t) (ι t) φ z • A t (f z)) y = -∑ t, deriv_eval_eq_sum_linear_coeff_mul_deriv (κ t) (ι t) φ y • A t (ideal_tuple_condition A κ ι f y) := by
  rw [ideal_tuple_map_sum A κ ι fun t => cont_diff_at_smul (smooth_deriv_eval hφ) (cont_diff_at_linear_comp (A t) h)]
  have e : ∀ t, ideal_tuple_condition A κ ι (fun z => deriv_eval_eq_sum_linear_coeff_mul_deriv (κ t) (ι t) φ z • A t (f z)) y =
      -(deriv_eval_eq_sum_linear_coeff_mul_deriv (κ t) (ι t) φ y • A t (ideal_tuple_condition A κ ι f y)) + ∑ s, deriv_eval_eq_sum_linear_coeff_mul_deriv (κ s) (ι s) (deriv_eval_eq_sum_linear_coeff_mul_deriv (κ t) (ι t) φ) y • A s (A t (f y)) := fun t => by
    rw [differential_operator_smul A κ ι (smooth_deriv_eval hφ) (cont_diff_at_linear_comp (A t) h), tuple_operator_anticommutes A κ ι (A t) (fun s => hA s t) h, smul_neg]
  refine (Finset.sum_congr rfl fun t _ => e t).trans ?_
  rw [Finset.sum_add_distrib, ad_kernel_stable, add_zero, Finset.sum_neg_distrib]
  intro s t
  rw [coordinate_derivatives_commute hφ, ← smul_neg]
  congr 1
  exact eq_neg_of_add_eq_zero_left (congrArg (fun S : F →L[ℂ] F => S _) (hA t s))
end gen

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : ExteriorOperatorData n V)
def hermitian_pairing_eq_twice_norm_sq : Fin n ⊕ Fin n → E n →L[ℝ] ℂ := Sum.elim derivation_eq_on_transcendence_basis fun j => exists_alg_equiv_of_fixed_values (derivation_eq_on_transcendence_basis j)
def mem_level_three_of_related : Fin n ⊕ Fin n → ℂ := Sum.elim (fun _ => -I) fun _ => I
theorem intertwiner_at_one : G.transform_function_at = ideal_tuple_condition G.a (fun _ => -I) id := by
  funext f y
  exact Finset.sum_congr rfl fun j _ => by rw [deriv_eval_eq_sum_linear_coeff_mul_deriv, dual_derivation_basis_apply, dependent_pair_germ_bound, neg_smul, sub_eq_add_neg]; rfl
theorem complex_differential_decomposition : G.extend_finsupp_equiv = ideal_tuple_condition G.b (fun _ => I) id := rfl
theorem d_eq_local_component_add_two_mul_lift_add_sub : G.deriv_adjoint_exponential = ideal_tuple_condition (fun s => G.e (hermitian_pairing_eq_twice_norm_sq s)) mem_level_three_of_related (Sum.elim id id) := by
  funext f y
  rw [ExteriorOperatorData.deriv_adjoint_exponential, intertwiner_at_one, complex_differential_decomposition, ideal_tuple_condition, ideal_tuple_condition, ideal_tuple_condition, Fintype.sum_sum_type]
  rfl
theorem eval_fderiv_eq_sum (φ : E n → ℂ) (z : E n) (u : V) : G.e (fderiv ℝ φ z) u = ∑ t, deriv_eval_eq_sum_linear_coeff_mul_deriv (mem_level_three_of_related t) (Sum.elim id id t) φ z • G.e (hermitian_pairing_eq_twice_norm_sq t) u := by
  conv_lhs => rw [subst_coeff_eq_sum (fderiv ℝ φ z)]
  rw [Fintype.sum_sum_type]
  simp only [map_add, map_sum, map_smul, add_apply, sum_apply, smul_apply]
  rfl
theorem fderiv_coordinate_expansion {W : E n → E n} {z : E n} (h : DifferentiableAt ℝ W z) (u : V) :
    G.translated_coordinate_estimate (fderiv ℝ W z) u = ∑ j, ∑ k, deriv_eval_eq_sum_linear_coeff_mul_deriv I k (fun z => W z j) z • G.b k (G.a' j u) := by
  rw [ExteriorOperatorData.translated_coordinate_estimate, sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : fderiv ℝ (fun z => W z j) z = derivation_eq_on_transcendence_basis j ∘L fderiv ℝ W z := ((derivation_eq_on_transcendence_basis j).hasFDerivAt.comp z h.hasFDerivAt).fderiv
  rw [coordinate_composition_expansion, ← e]
  simp only [map_sum, map_smul, mul_apply_eq_comp, sum_apply, smul_apply]
  rfl
end decode_assignment
open decode_assignment

theorem differential_continuity_of_smoothness : smooth_map_condition → adjoint_commutator_identity → differential_continuity_condition_3 := by
  intro _ aev_100 n V _ _ _ G f y h
  have := FiniteDimensional.complete ℂ V
  obtain ⟨d1, -, -, -, -, -, wt, -⟩ := aev_100 n V G
  have eval_product_coeff_relation : ∀ s t : Fin n ⊕ Fin n, G.e (hermitian_pairing_eq_twice_norm_sq s) * G.e (hermitian_pairing_eq_twice_norm_sq t) + G.e (hermitian_pairing_eq_twice_norm_sq t) * G.e (hermitian_pairing_eq_twice_norm_sq s) = 0 := fun s t => G.eval_product_coeff_relation _ _
  have map_polynomial_family_comp : ∀ s t, G.b s * G.b t + G.b t * G.b s = 0 := fun s t => G.eval_product_coeff_relation _ _
  have bounded_aeval_int : ∀ j k, G.b k * G.a' j + G.a' j * G.b k = 0 := fun j k => by
    refine (d1 (exists_alg_equiv_of_fixed_values (derivation_eq_on_transcendence_basis k)) (Pi.single j 1)).1.trans ?_
    have : exists_alg_equiv_of_fixed_values (derivation_eq_on_transcendence_basis k) (Pi.single j 1) - I * exists_alg_equiv_of_fixed_values (derivation_eq_on_transcendence_basis k) (I • Pi.single j 1) = 0 := by
      simp [exists_alg_equiv_of_fixed_values, derivation_eq_on_transcendence_basis, ← mul_assoc]
    rw [this, mul_zero, zero_smul]
  have n1 : G.N (G.transform_function_at f y) - G.transform_function_at (fun z => G.N (f z)) y = G.transform_function_at f y := by
    rw [intertwiner_at_one, operator_commutator_eq_smul _ _ _ G.N 1 (fun j => (wt j).1) h, one_smul]
  have power_growth_estimate_of_le_pow : G.N (G.extend_finsupp_equiv f y) - G.extend_finsupp_equiv (fun z => G.N (f z)) y = -G.extend_finsupp_equiv f y := by
    rw [complex_differential_decomposition, operator_commutator_eq_smul _ _ _ G.N (-1) (fun j => (wt j).2.1) h, neg_one_smul]
  refine ⟨by rw [intertwiner_at_one]; exact smooth_tuple_operator _ _ _ h, smooth_tuple_operator G.b (fun _ => I) id h, by rw [d_eq_local_component_add_two_mul_lift_add_sub]; exact tuple_operator_square_zero _ _ _ eval_product_coeff_relation h, tuple_operator_square_zero G.b (fun _ => I) id map_polynomial_family_comp h,
    ?_, n1, power_growth_estimate_of_le_pow, ?_, fun X => ?_, fun φ hφ => ⟨?_, ?_⟩, fun φ hφ => differential_operator_smul G.b (fun _ => I) id hφ h, fun W hW => ?_⟩
  · rw [ExteriorOperatorData.deriv_adjoint_exponential, ExteriorOperatorData.deriv_adjoint_exponential, map_add, add_sub_add_comm, n1, power_growth_estimate_of_le_pow, sub_eq_add_neg]
  · rw [d_eq_local_component_add_two_mul_lift_add_sub, operator_commutator_eq_smul _ _ _ G.h 1 (fun s => ?_) h, one_smul]
    rcases s with j | j
    · exact (wt j).2.2.2.2.1
    · exact (wt j).2.2.2.2.2.1
  · rw [d_eq_local_component_add_two_mul_lift_add_sub, derivative_weighted_sum _ _ _ (G.i X) (fun s => hermitian_pairing_eq_twice_norm_sq s X) (fun s => G.embed_doubled_index _ _) h, exists_dual_tangent_expansion (fderiv ℝ f y) X, Fintype.sum_sum_type]
    rfl
  · rw [d_eq_local_component_add_two_mul_lift_add_sub, differential_operator_smul _ _ _ hφ h, eval_fderiv_eq_sum]
  · simp only [eval_fderiv_eq_sum G φ]
    rw [d_eq_local_component_add_two_mul_lift_add_sub]
    exact tuple_operator_product_rule _ _ _ eval_product_coeff_relation hφ h
  · have hj : ∀ j, ContDiffAt ℝ ∞ (fun z => W z j) y := fun j => (derivation_eq_on_transcendence_basis j).contDiff.contDiffAt.comp y hW
    have a0 : ∀ j, ideal_tuple_condition G.b (fun _ => I) id (fun z => G.a' j (f z)) y = -G.a' j (ideal_tuple_condition G.b (fun _ => I) id f y) := fun j =>
      tuple_operator_anticommutes _ _ _ _ (bounded_aeval_int j) h
    have exists_uniform_adjoint_residual_bound : ∀ w u, G.exists_uniform_adjoint_residual_bound w u = ∑ j, w j • G.a' j u := fun w u => by
      rw [(d1 0 w).2.2.2, sum_apply]; rfl
    rw [complex_differential_decomposition, fderiv_coordinate_expansion G (abs_val_form_le hW).differentiableAt, fderiv_coordinate_expansion G (abs_val_form_le hW).differentiableAt]
    constructor
    · simp only [exists_uniform_adjoint_residual_bound]
      rw [ideal_tuple_map_sum _ _ _ fun j => cont_diff_at_smul (hj j) (cont_diff_at_linear_comp (G.a' j) h), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have e := differential_operator_smul G.b (fun _ => I) id (hj j) (cont_diff_at_linear_comp (G.a' j) h)
      rw [a0, smul_neg] at e
      exact (congrArg (· + _) e).trans (neg_add_cancel_comm _ _)
    · have ev : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ W z :=
        ((hW.of_le (m := 1) (by exact_mod_cast le_top)).eventually (by simp)).mono fun z hz => hz.differentiableAt one_ne_zero
      rw [ideal_tuple_congr _ _ _ (ev.mono fun z hz => fderiv_coordinate_expansion G hz (f z)),
        ideal_tuple_map_sum _ _ _ fun j => ContDiffAt.sum fun k _ => cont_diff_at_smul (smooth_deriv_eval (hj j)) (cont_diff_at_linear_comp (G.b k) (cont_diff_at_linear_comp (G.a' j) h))]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine (tuple_operator_product_rule G.b (fun _ => I) id map_polynomial_family_comp (hj j) (cont_diff_at_linear_comp (G.a' j) h)).trans ?_
      simp only [a0, map_neg, smul_neg, Finset.sum_neg_distrib, neg_neg]
      rfl

end ProjectiveVarieties_1.centralizes_rational_vector
