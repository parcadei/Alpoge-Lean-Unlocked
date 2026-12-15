import P.IntegralMatrixHypotheses_M67818
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.GrowthGroupPowersConjugatesAndClasses_M40508
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.B
open Matrix
open IsNilpotent (exp exp_eq_sum exp_add_of_commute exp_zero)
open L (SurjectiveParabolicLieEndomorphism)
open Lie (ProductFieldAutomorphism)
open E.ArithmeticCoordinates_2 (eval_two_relation_of_algebraic_coefficients chain_matrix_conditions_iff_descends ad_rat_cast)
variable {n m : ℕ} {L : IntegralLieBracket n} {L' : IntegralLieBracket m} {K K' : Type} [Field K] [CharZero K] [Field K'] [CharZero K']
variable {u g s ε : transform_compatible n K} {x : complex_coordinate_condition n K}
variable [IsAlgClosed K] (homogeneous_triple_comparison : polynomial_matrix_condition_1) (hk : (scaled_mul_mem_filtration L ℚ).det ≠ 0)
include homogeneous_triple_comparison hk
theorem exists_diagonal_action_on_eigenspaces (a : SurjectiveParabolicLieEndomorphism L s) (t : ideal_tuple_condition s) (φ : K → ℤ) (hφ : ∀ μ ∈ IntegralMatrixHypotheses s, ∀ ν ∈ IntegralMatrixHypotheses s, φ (μ * ν) = φ μ + φ ν) {z : K} (z0 : z ≠ 0) :
    ∃ τ ∈ U L K, ∀ (μ : K) v, s *ᵥ v = μ • v → τ *ᵥ v = z ^ φ μ • v := by
  classical
  obtain ⟨δ, hδ⟩ : ∃ δ : transform_compatible n K, ∀ (μ : K) v, s *ᵥ v = μ • v → δ *ᵥ v = (φ μ : K) • v := ⟨_, fun μ v h => by
    by_cases o : v = 0
    · rw [o, mulVec_zero, smul_zero]
    · exact (aeval_mul_vec_of_eigenvector_4 h (Lagrange.interpolate (eval_eq_sum_bounded_exponents (s := s)).toFinset id fun μ => (φ μ : K))).trans (congrArg (· • v)
        (Lagrange.eval_interpolate_at_node _ (Set.injOn_id _) (eval_eq_sum_bounded_exponents.mem_toFinset.2 ⟨v, o, h⟩)))⟩
  obtain ⟨y, rfl⟩ := paired_bounds_of_parity_reduction hk (δ := δ) (eq_of_eq_on_eigenvectors t (f := finite_scale_index.L.matrix_to_derivation_polynomial L K ∘ₗ δ.mulVecLin)
    (f' := (LinearMap.mulLeft K δ - LinearMap.mulRight K δ) ∘ₗ finite_scale_index.L.matrix_to_derivation_polynomial L K) fun μ v o h => matrix_ext_of_eigenvectors t fun ν w o' h' => by
      show ad L K (δ *ᵥ v) *ᵥ w = (δ * ad L K v - ad L K v * δ) *ᵥ w
      rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hδ μ v h, hδ ν w h', hδ (μ * ν) _ (by
        rw [a.exists_integral_commutator_expansion, h, h', finite_scale_index.L.ad_smul_of_comm_ring, smul_mulVec, mulVec_smul, mul_smul]), hφ μ ⟨v, o, h⟩ ν ⟨w, o', h'⟩, finite_scale_index.L.ad_smul_of_comm_ring, smul_mulVec,
        mulVec_smul, Int.cast_add, add_smul, add_sub_cancel_right])
  obtain ⟨c, c0, hc⟩ := homogeneous_triple_comparison n L hk
  obtain ⟨r, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z c0
  obtain ⟨τ, m, hτ⟩ := hc K y r (ne_zero_pow c0.ne' z0) ⟨(eval_eq_sum_bounded_exponents (s := s)).toFinset.image φ, matrix_ext_of_eigenvectors t fun μ v o h => by
    rw [← Polynomial.aeval_map_algebraMap K, aeval_mul_vec_of_eigenvector_4 (hδ μ v h), zero_mulVec, Polynomial.map_prod, Polynomial.eval_prod,
      Finset.prod_eq_zero (Finset.mem_image_of_mem φ (eval_eq_sum_bounded_exponents.mem_toFinset.2 ⟨v, o, h⟩)) (by simp), zero_smul]⟩
  exact ⟨τ, m, fun μ v h => by rw [hτ v _ (hδ μ v h), _root_.zpow_mul, _root_.zpow_natCast]⟩
theorem mem_level_of_group_lift (a : SurjectiveParabolicLieEndomorphism L s) (t : ideal_tuple_condition s) (Γ : Subgroup Kˣ) [IsMulTorsionFree Γ] (h : ∀ μ ∈ IntegralMatrixHypotheses s, ∃ γ : Γ, γ.1.1 = μ) : s ∈ U L K := by
  classical
  let w : Additive Γ → K := fun γ => γ.toMul.1.1
  have weighted_polynomial_degree : Function.Injective w := fun _ _ e => Additive.toMul.injective (Subtype.ext (Units.ext e))
  let M := Submodule.span ℤ (w ⁻¹' IntegralMatrixHypotheses s)
  haveI : Module.Finite ℤ M := .span_of_finite ℤ (eval_eq_sum_bounded_exponents.preimage weighted_polynomial_degree.injOn)
  have b := Module.Free.chooseBasis ℤ M
  have e : ∀ j (x : M), Function.extend (fun x : M => w x) (b.coord j) 0 (w x) = b.coord j x := fun j =>
    (weighted_polynomial_degree.comp Subtype.val_injective).extend_apply _ _
  have k : ∀ μ ∈ IntegralMatrixHypotheses s, ∃ x : M, w x = μ := fun μ m => let ⟨γ, e⟩ := h μ m
    ⟨⟨.ofMul γ, Submodule.subset_span (show w (.ofMul γ) ∈ IntegralMatrixHypotheses s from Set.mem_of_eq_of_mem e m)⟩, e⟩
  have l : ∀ T : Finset _, ∃ τ ∈ U L K, ∀ (x : M) v, s *ᵥ v = w x • v → τ *ᵥ v = w (∑ j ∈ T, b.repr x j • b j : M) • v := fun T => by
    induction T using Finset.cons_induction with
    | empty => exact ⟨1, one_mem _, fun x v _ => (one_mulVec v).trans (one_smul K v).symm⟩
    | cons j T m ih =>
      obtain ⟨τ, t1, t2⟩ := ih
      obtain ⟨τ', matrix_submodule_bound_combined, integral_base_of_positive_level⟩ := exists_diagonal_action_on_eigenspaces homogeneous_triple_comparison hk a t (Function.extend (fun x : M => w x) (b.coord j) 0) (fun μ m ν m' => by
        obtain ⟨x, rfl⟩ := k μ m
        obtain ⟨y, rfl⟩ := k ν m'
        rw [e, e, ← map_add, ← e]
        rfl) (z := w (b j)) (Units.ne_zero _)
      refine ⟨τ * τ', mul_mem t1 matrix_submodule_bound_combined, fun x v o => ?_⟩
      rw [← mulVec_mulVec, integral_base_of_positive_level _ v o, mulVec_smul, t2 x v o, e, smul_smul, Finset.sum_cons]
      exact congrArg (fun c => (c * _) • v) (Units.val_zpow_eq_zpow_val _ _).symm
  obtain ⟨τ, m, hτ⟩ := l Finset.univ
  rwa [matrix_ext_of_eigenvectors t (A := s) (B := τ) fun μ v o c => by
    obtain ⟨x, rfl⟩ := k μ ⟨v, o, c⟩
    rw [hτ x v c, b.sum_repr, c]]
omit hk in
theorem growth_subalgebra_le_of_standard {l : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis n l} (σ : growth_subalgebra.Std H) : growth_subalgebra.G H ⊤ (⊤ : Subring K) ≤ U H.L K := by
  refine sup_le (Submonoid.closure_le.2 ?_) (standard_subgroup_le σ _)
  · rintro _ ⟨ν, z, -, -, rfl⟩
    have weighted_polynomial_degree : Function.Injective fun k : ℤ => (2 : K) ^ k := fun a b e => zpow_right_injective₀ (a := (2 : ℚ)) two_pos (by norm_num)
      (Rat.cast_injective (α := K) (by simpa using e))
    have d : ∀ (z : Kˣ) i, H.exists_uniform_valuation_bound_of_is_algebraic ν z *ᵥ Pi.single i 1 = z.1 ^ (H.wt i ⬝ᵥ ν) • (Pi.single i 1 : complex_coordinate_condition n K) := fun z i => by
      rw [multivariate_polynomial_analytic_hypothesis.WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic, diagonal_mulVec_single, ← Pi.single_smul', Units.val_zpow_eq_zpow_val, smul_eq_mul]
    have k : ∀ μ ∈ IntegralMatrixHypotheses (H.exists_uniform_valuation_bound_of_is_algebraic ν (Units.mk0 (2 : K) two_ne_zero)), ∃ k : ℤ, (2 : K) ^ k = μ := fun μ ⟨v, o, e⟩ =>
      let ⟨i, c⟩ := Function.ne_iff.1 o
      ⟨_, (Units.val_zpow_eq_zpow_val (Units.mk0 (2 : K) two_ne_zero) _).symm.trans
        (mul_right_cancel₀ c ((mulVec_diagonal _ _ i).symm.trans (congrFun e i)))⟩
    obtain ⟨τ, m, hτ⟩ := exists_diagonal_action_on_eigenspaces homogeneous_triple_comparison σ.scaled_mul_mem_filtration (growth_subalgebra.weight_action_is_lie_automorphism ν (Units.mk0 (2 : K) two_ne_zero)) (eq_top_iff.2 ((Pi.basisFun K _).span_eq.ge.trans
      (Submodule.span_le.2 (by
        rintro _ ⟨i, rfl⟩
        rw [Pi.basisFun_apply]
        exact Submodule.mem_iSup_of_mem _ (Module.End.mem_eigenspace_iff.2 (d _ i))))))
      (Function.extend (fun k : ℤ => (2 : K) ^ k) id 0) (fun μ m ν m' => by
        obtain ⟨a, rfl⟩ := k μ m
        obtain ⟨b, rfl⟩ := k ν m'
        rw [← zpow_add₀ two_ne_zero, weighted_polynomial_degree.extend_apply, weighted_polynomial_degree.extend_apply, weighted_polynomial_degree.extend_apply]
        rfl) z.ne_zero
    rwa [ext_of_mulVec_single (M := H.exists_uniform_valuation_bound_of_is_algebraic ν z) (N := τ) fun i => by rw [hτ _ _ (d _ i), d, Units.val_mk0, weighted_polynomial_degree.extend_apply]; rfl]
end finite_scale_index.RankedValueSpace.B
