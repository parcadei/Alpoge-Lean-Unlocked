import P.ExistsUniformValuationBoundOfIsAlgebra_M40926
import P.ExistsPositiveTraceRatio_M89270
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.int_102
open Matrix Finset Pointwise
variable {m a b : ℕ} {T : ℝ} {x y : M m ℝ}
section
variable (h : 2 ≤ T)
include h
end
theorem trace_preserving_matrix_bound (m : ℕ) : PolynomialMethods.FiniteVariableFamily.determinant_product_equations (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds m) (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 3) PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds fun c => ∀ (s : Set (M m ℝ)) (π : M m ℝ →ₐ[ℝ] M m ℝ) (T : ℝ), 2 ≤ T → 1 ∈ s → (∀ x, (π x).trace = x.trace) →
    (∀ x ∈ s, x ∈ graph_coordinates.range ∧ has_normalized_inverse_data T 1 (π x)) → (∀ x ∈ Algebra.adjoin ℝ s, (∀ y ∈ Algebra.adjoin ℝ s, (x * y).trace = 0) → x = 0) →
    ∃ N w w' Δ, BoundedLatticePairs (N := N) (Algebra.adjoin ℝ s) (Submodule.span ℤ s ^ (m * m + 1)) π T c w w' Δ := by
  obtain ⟨k, hk⟩ : ∃ k, k = (1 + m) * (m * m + 1) := ⟨_, rfl⟩
  try have h_loc_15278 := PolynomialMethods.FiniteVariableFamily.EtaleSolution.eq hk
  obtain ⟨l, hl⟩ : ∃ l, l = (m * m).factorial + (k + k + m + m) * (m * m) := ⟨_, rfl⟩
  try have h_loc_15278 := PolynomialMethods.FiniteVariableFamily.EtaleSolution.eq hl
  refine ⟨l + k + m * m, fun s π T h o tr b nd => ?_⟩
  have local_congruence_of_intertwining : Monotone fun j => Submodule.span ℝ (s ^ j) := fun i j l => Submodule.span_mono (Set.pow_subset_pow_right o l)
  have fr : ∀ V : Submodule ℝ (M m ℝ), Module.finrank ℝ V ≤ m * m := fun V => V.finrank_le.trans_eq (by simp [Module.finrank_matrix])
  have wd : ∀ j, ∀ x ∈ s ^ j, x ∈ Algebra.adjoin ℝ s ∧ x ∈ graph_coordinates.range ∧ has_normalized_inverse_data T ((1 + m) * j) (π x) := fun j => by
    induction j with
    | zero =>
      rintro _ rfl
      exact ⟨one_mem _, one_mem _, fun i j => by rw [map_one, one_apply]; split_ifs <;> simp⟩
    | succ j ih =>
      rintro _ ⟨x, u, y, v, rfl⟩
      exact ⟨mul_mem (ih x u).1 (Algebra.subset_adjoin v), mul_mem (ih x u).2.1 (b y v).1,
        map_mul π x y ▸ ((ih x u).2.2.mul h (b y v).2).mono h (by grind)⟩
  have top : ∀ x ∈ Algebra.adjoin ℝ s, x ∈ Submodule.span ℝ (s ^ (m * m + 1)) := by
    obtain ⟨j, l, e⟩ : ∃ j < m * m + 1, Submodule.span ℝ (s ^ j) = Submodule.span ℝ (s ^ (j + 1)) := by
      by_contra! n
      have : ∀ j ≤ m * m + 1, j ≤ Module.finrank ℝ (Submodule.span ℝ (s ^ j)) := fun j => j.rec (fun _ => Nat.zero_le _)
        fun j ih l => (ih (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt ((local_congruence_of_intertwining j.le_succ).lt_of_ne (n j l)))
      exact absurd ((this _ le_rfl).trans (fr _)) (by omega)
    refine fun x u => local_congruence_of_intertwining l.le ((Algebra.adjoin_eq_span ℝ s).le.trans (Submodule.span_le.2 fun x u => ?_) u)
    induction u using Submonoid.closure_induction_right with
    | one => exact local_congruence_of_intertwining j.zero_le (Submodule.subset_span rfl)
    | mul_right x _ y v ih =>
      refine e.ge ?_
      rw [pow_succ, ← Submodule.span_mul_span]
      exact Submodule.mul_mem_mul ih (Submodule.subset_span v)
  obtain ⟨w, tez_100, twm_100, analytic_tensor_entry⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (s ^ (m * m + 1))
  have exists_symplectic_action_with_shift := fr (Submodule.span ℝ (s ^ (m * m + 1)))
  rw [← twm_100] at top
  clear twm_100
  generalize Module.finrank ℝ (Submodule.span ℝ (s ^ (m * m + 1))) = N at w tez_100 analytic_tensor_entry exists_symplectic_action_with_shift top
  choose W hW using fun i => (wd _ _ (tez_100 i)).2.1
  obtain ⟨G, hG⟩ : ∃ G : M N ℤ, ∀ i j, (w i * w j).trace = graph_coordinates G i j :=
    ⟨of fun i j => (W i * W j).trace, fun i j => by rw [← hW, ← hW, ← map_mul, trace_real_matrix_of_int]; rfl⟩
  have auxiliary_polynomial_substitution_1 : (graph_coordinates G)ᵀ = graph_coordinates G := Matrix.ext fun i j => by rw [transpose_apply, ← hG, ← hG, trace_mul_comm]
  have evr_100 : ∀ i, has_normalized_inverse_data T k (π (w i)) := fun i => hk ▸ (wd _ _ (tez_100 i)).2.2
  have blm_100 : has_normalized_inverse_data T (k + k + m + m) (graph_coordinates G) := fun i j => by
    rw [← hG, ← tr, map_mul]
    exact nonarchimedean_sum_le_of_forall_le_1 h fun p => (evr_100 i).mul h (evr_100 j) p p
  have def_100 : ∀ x : M N ℝ, has_normalized_inverse_data T (k + k + m + m) x → |x.det| ≤ T ^ l := fun x u =>
    (u.det h).trans (pow_le_restrict_scalars h (hl ▸ add_le_add (Nat.factorial_le exists_symplectic_action_with_shift) (Nat.mul_le_mul_left _ exists_symplectic_action_with_shift)))
  have d : (G.det : ℝ) = (graph_coordinates G).det := (Int.castRingHom ℝ).map_det G
  have ad : ∀ i j, (G.adjugate i j : ℝ) = (graph_coordinates G).adjugate i j := congrFun₂ ((Int.castRingHom ℝ).map_adjugate G)
  have t1 : ∀ (c : Fin N → ℝ) j, ((∑ i, c i • w i) * w j).trace = (c ᵥ* graph_coordinates G) j := fun c j => by
    simp [sum_mul, hG, vecMul, dotProduct]
  have t2 : ∀ (x : M m ℝ) i, (x * ∑ j, G.adjugate i j • w j).trace = ((graph_coordinates G).adjugate *ᵥ fun j => (x * w j).trace) i := fun x i => by
    simp only [mul_sum, mul_smul_comm, trace_sum, trace_smul, zsmul_eq_mul (_ : ℝ), ad]
    rfl
  have monodromy_sup : ∀ i, w i ∈ Submodule.span ℤ s ^ (m * m + 1) := fun i => Submodule.span_pow (R := ℤ) s _ ▸ Submodule.subset_span (tez_100 i)
  refine ⟨N, w, fun i => ∑ j, G.adjugate i j • w j, G.det, ⟨by omega, fun z => ?_, d ▸ (def_100 _ blm_100).trans (pow_le_restrict_scalars h (by omega))⟩,
    fun i => ⟨monodromy_sup i, sum_mem fun j _ => Submodule.smul_mem _ _ (monodromy_sup j), (evr_100 i).mono h (by omega), ?_, ?_⟩, fun x u => ?_⟩
  · obtain ⟨c, c0, e⟩ := exists_vecMul_eq_zero_iff.2 (d.symm.trans (Int.cast_eq_zero.2 z))
    refine c0 (funext (Fintype.linearIndependent_iff.1 analytic_tensor_entry c (nd _ (sum_mem fun i _ => Subalgebra.smul_mem _ (wd _ _ (tez_100 i)).1 _)
      fun y u => ?_)))
    obtain ⟨c', rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (top y u)
    simp [mul_sum, t1, e]
  · rw [map_sum]
    refine (has_normalized_inverse_data.pol_100 (a := l + k) h fun j p q => ?_).mono h (by omega)
    rw [map_zsmul, Matrix.smul_apply, zsmul_eq_mul, ad, adjugate_apply]
    refine support_exponent_le_of_total_degree_le h (def_100 _ fun u v => ?_) (evr_100 j p q)
    rw [updateRow_apply, Pi.single_apply]
    split_ifs
    exacts [abs_one.trans_le (one_le_pow₀ (one_le_two.trans h)), abs_zero.trans_le (by positivity), blm_100 u v]
  · simp only [t2, hG, d]
    exact (congrFun₂ ((congrArg _ auxiliary_polynomial_substitution_1).trans (adjugate_mul _)) i i).trans (by simp)
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (top x u)
  simp only [t2, t1]
  simp only [← Int.cast_smul_eq_zsmul ℝ, d, ad, smul_sum, smul_smul]
  refine ⟨sum_congr rfl fun i _ => ?_, Eq.trans (sum_congr rfl fun i _ => ?_) sum_comm⟩
  · rw [show (fun j => (c ᵥ* graph_coordinates G) j) = graph_coordinates G *ᵥ c by rw [← vecMul_transpose, auxiliary_polynomial_substitution_1], mulVec_mulVec, adjugate_mul]
    simp [smul_mulVec]
  · rw [← sum_smul]
    exact congrArg (· • w i) ((congrFun (vecMul_vecMul c (graph_coordinates G) (graph_coordinates G).adjugate) i).trans (by simp [mul_adjugate, vecMul_smul])).symm
end finite_scale_index.is_adjoint_weight_basis.int_102
