module
public import P.ExistsJointModularModel_M48907

@[expose] public section

noncomputable section
namespace w_arith.V.weighted_order_bound.MatrixImplicationChain.monomial_coefficient_condition

variable {K : Type} [Field K] [CharZero K] {r : ℕ} (v : Fin r → Derivation ℚ K K)

theorem iterated_derivation_eq_head_tail {m : ℕ} (u : Fin (m + 1) → Derivation ℚ K K) :
    exists_eventual_affine_exponent u = (u 0 : K →ₗ[ℚ] K) ∘ₗ exists_eventual_affine_exponent fun j => u j.succ := by
  simp only [exists_eventual_affine_exponent, List.ofFn_succ, List.prod_cons]
  rfl

theorem empty_derivation_word (u : Fin 0 → Derivation ℚ K K) : exists_eventual_affine_exponent u = LinearMap.id := by
  simp only [exists_eventual_affine_exponent, List.ofFn_zero, List.prod_nil]
  rfl

theorem composition_mem_operator_span {m j : ℕ} (h : j < m) (a : Fin j → Fin r) : exists_eventual_affine_exponent (v ∘ a) ∈ differential_operator_span v m :=
  Submodule.subset_span ⟨j, h, a, rfl⟩

theorem derivation_filtration_mono {m n : ℕ} (h : m ≤ n) : differential_operator_span v m ≤ differential_operator_span v n :=
  Submodule.span_mono fun _ ⟨j, hj, a, ha⟩ => ⟨j, hj.trans_le h, a, ha⟩

theorem derivation_comp_smul (D : Derivation ℚ K K) (k : K) (φ : K →ₗ[ℚ] K) :
    (D : K →ₗ[ℚ] K) ∘ₗ (k • φ) = D k • φ + k • ((D : K →ₗ[ℚ] K) ∘ₗ φ) := by
  ext x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply, Derivation.coeFn_coe,
    Derivation.leibniz, smul_eq_mul]
  ring

theorem derivation_comp_mem_succ (b : Fin r) {m : ℕ} {φ : K →ₗ[ℚ] K} (hφ : φ ∈ differential_operator_span v m) :
    (v b : K →ₗ[ℚ] K) ∘ₗ φ ∈ differential_operator_span v (m + 1) := by
  unfold differential_operator_span at hφ
  induction hφ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, a, rfl⟩ := hx
    have h : exists_eventual_affine_exponent (v ∘ (Fin.cons b a : Fin (j + 1) → Fin r)) = (v b : K →ₗ[ℚ] K) ∘ₗ exists_eventual_affine_exponent (v ∘ a) := by
      rw [iterated_derivation_eq_head_tail]
      simp [Function.comp_def]
    rw [← h]
    exact composition_mem_operator_span v (Nat.succ_lt_succ hj) _
  | zero => simp
  | add x y _ _ hx hy =>
    rw [LinearMap.comp_add]
    exact add_mem hx hy
  | smul k x hx ihx =>
    rw [derivation_comp_smul]
    exact add_mem (Submodule.smul_mem _ _ (derivation_filtration_mono v m.le_succ hx)) (Submodule.smul_mem _ _ ihx)

theorem sum_comp_linear_map {ι : Type} (s : Finset ι) (f : ι → K →ₗ[ℚ] K) (φ : K →ₗ[ℚ] K) :
    (∑ i ∈ s, f i) ∘ₗ φ = ∑ i ∈ s, f i ∘ₗ φ := by
  ext x
  simp [LinearMap.sum_apply]

theorem computable_sum_range_2 {ι : Type} (s : Finset ι) (φ : K →ₗ[ℚ] K) (f : ι → K →ₗ[ℚ] K) :
    φ ∘ₗ ∑ i ∈ s, f i = ∑ i ∈ s, φ ∘ₗ f i := by
  ext x
  simp [LinearMap.sum_apply, map_sum]

theorem sum_derivation_comp_mem_succ (c : Fin r → K) {m : ℕ} {φ : K →ₗ[ℚ] K} (hφ : φ ∈ differential_operator_span v m) :
    ((∑ b, c b • v b : Derivation ℚ K K) : K →ₗ[ℚ] K) ∘ₗ φ ∈ differential_operator_span v (m + 1) := by
  rw [Derivation.coe_sum_linearMap, sum_comp_linear_map]
  refine Submodule.sum_mem _ fun b _ => ?_
  rw [Derivation.coe_smul_linearMap, LinearMap.smul_comp]
  exact Submodule.smul_mem _ _ (derivation_comp_mem_succ v b hφ)

def coefficient_linear_map_1 {m : ℕ} (c : Fin m → Fin r → K) : K →ₗ[ℚ] K :=
  ∑ a : Fin m → Fin r, (∏ j, c j (a j)) • (exists_eventual_affine_exponent (v ∘ a) : K →ₗ[ℚ] K)

theorem iterated_derivation_succ_expansion {m : ℕ} (c : Fin (m + 1) → Fin r → K) :
    coefficient_linear_map_1 v c = ∑ b, ∑ a : Fin m → Fin r,
      (c 0 b * ∏ j, c j.succ (a j)) • ((v b : K →ₗ[ℚ] K) ∘ₗ exists_eventual_affine_exponent (v ∘ a)) := by
  rw [coefficient_linear_map_1, ← (Fin.consEquiv fun _ => Fin r).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [Fin.prod_univ_succ, iterated_derivation_eq_head_tail]
  simp [Function.comp_def]

theorem expand_product_linear_combinations {m : ℕ} (c : Fin (m + 1) → Fin r → K) (g : K) :
    ((∑ b, c 0 b • v b : Derivation ℚ K K) : K →ₗ[ℚ] K) ∘ₗ (g • coefficient_linear_map_1 v fun j => c j.succ) =
      (∑ b, ∑ a : Fin m → Fin r, (c 0 b * v b (g * ∏ j, c j.succ (a j))) • (exists_eventual_affine_exponent (v ∘ a) : K →ₗ[ℚ] K)) +
        g • coefficient_linear_map_1 v c := by
  rw [iterated_derivation_succ_expansion, coefficient_linear_map_1, Derivation.coe_sum_linearMap, sum_comp_linear_map]
  simp only [Finset.smul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [computable_sum_range_2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Derivation.coe_smul_linearMap, LinearMap.smul_comp, smul_smul, derivation_comp_smul]
  module

end w_arith.V.weighted_order_bound.MatrixImplicationChain.monomial_coefficient_condition

namespace w_arith.V.weighted_order_bound.MatrixImplicationChain.monomial_coefficient_condition

variable {K : Type} [Field K] [CharZero K] {r : ℕ} (v : Fin r → Derivation ℚ K K)

theorem derivation_remainder_mem_filtration (m : ℕ) (c : Fin m → Fin r → K) (g : K) :
    (exists_eventual_affine_exponent fun j => ∑ a, c j a • v a) ∘ₗ LinearMap.mulLeft ℚ g - g • coefficient_linear_map_1 v c ∈ differential_operator_span v m := by
  induction m with
  | zero =>
    convert (differential_operator_span v 0).zero_mem
    ext x
    simp [coefficient_linear_map_1, empty_derivation_word]
  | succ m ih =>
    have h := add_mem (sum_derivation_comp_mem_succ v (c 0) (ih (fun j => c j.succ)))
      (Submodule.sum_mem (differential_operator_span v (m + 1)) fun b (_ : b ∈ Finset.univ) =>
        Submodule.sum_mem _ fun (a : Fin m → Fin r) (_ : a ∈ Finset.univ) =>
        Submodule.smul_mem _ (c 0 b * v b (g * ∏ j, c j.succ (a j))) (composition_mem_operator_span v m.lt_succ_self a))
    beta_reduce at h
    rw [LinearMap.comp_sub, expand_product_linear_combinations] at h
    have hw : (exists_eventual_affine_exponent fun j : Fin (m + 1) => ∑ a, c j a • v a) =
        ((∑ b, c 0 b • v b : Derivation ℚ K K) : K →ₗ[ℚ] K) ∘ₗ exists_eventual_affine_exponent fun j : Fin m => ∑ a, c j.succ a • v a :=
      iterated_derivation_eq_head_tail _
    rw [hw, LinearMap.comp_assoc]
    convert h using 1
    abel

end w_arith.V.weighted_order_bound.MatrixImplicationChain.monomial_coefficient_condition

namespace w_arith.V.weighted_order_bound.MatrixImplicationChain

theorem finite_field_statement_holds : joint_modular_model_polynomial_relation := fun _ _ _ _ m v c g => monomial_coefficient_condition.derivation_remainder_mem_filtration v m c g

end w_arith.V.weighted_order_bound.MatrixImplicationChain
