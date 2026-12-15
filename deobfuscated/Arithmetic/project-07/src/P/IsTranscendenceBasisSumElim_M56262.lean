module

public import P.InvariantSiegelFamily_M48645

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace Ari_102
namespace weighted_atlas_transform
namespace NumberFieldGenerationBounds
variable {K : Type} [Field K] {M : Fin_101.{0} K}

theorem degree_lt_of_nat_degree_lt_1 {f : K[X]} {e : ℕ} (h : f.natDegree < e) : f.degree < e :=
  degree_le_natDegree.trans_lt (by exact_mod_cast h)

theorem degree_lt_of_nat_degree_lt {f : K[X]} {e : ℕ} (h : f ≠ 0 → f.natDegree < e) : f.degree < e := by
  rcases eq_or_ne f 0 with rfl | hf
  · exact WithBot.bot_lt_coe e
  · exact degree_lt_of_nat_degree_lt_1 (h hf)

theorem degree_mul_lt {u f : K[X]} {e m e' : ℕ} (hu : u.natDegree ≤ m) (hf : f.degree < e) (h : e + m ≤ e') :
    (u * f).degree < e' := degree_lt_of_nat_degree_lt fun eva_108 => by
  have := (natDegree_lt_iff_degree_lt (right_ne_zero_of_mul eva_108)).2 hf
  have := natDegree_mul_le (p := u) (q := f)
  omega

theorem degree_x_pow_lt {i e : ℕ} (h : i < e) : (X ^ i : K[X]).degree < e := degree_lt_of_nat_degree_lt_1 (by simpa using h)

theorem matrix_row_nat_degree_le_one (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) : (matrix_row_polynomial g i).natDegree ≤ 1 := natDegree_linear_le

theorem nat_degree_row_pow_le (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) (n : ℕ) : (matrix_row_polynomial g i ^ n).natDegree ≤ n := by
  simpa using natDegree_pow_le_of_le n (matrix_row_nat_degree_le_one g i)

def is_transcendence_basis_sum_elim (g : Matrix (Fin 2) (Fin 2) K) (e j : ℕ) : K[X] := matrix_row_polynomial g 0 ^ j * matrix_row_polynomial g 1 ^ (e - 1 - j)

theorem row_polynomial_pow_degree_lt (g : Matrix (Fin 2) (Fin 2) K) {e j : ℕ} (h : j < e) : (matrix_row_polynomial g 1 ^ (e - 1 - j)).degree < (e - j : ℕ) :=
  degree_lt_of_nat_degree_lt_1 (by have := nat_degree_row_pow_le g 1 (e - 1 - j); omega)

theorem basis_polynomial_degree_lt (g : Matrix (Fin 2) (Fin 2) K) {e j : ℕ} (h : j < e) : (is_transcendence_basis_sum_elim g e j).degree < e :=
  degree_mul_lt (nat_degree_row_pow_le g 0 j) (row_polynomial_pow_degree_lt g h) (by omega)

theorem polynomial_expansion_of_degree_lt {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {e : ℕ} {f : K[X]} (hf : f.degree < e) :
    ∃ c : Fin e → K, f = ∑ j, c j • is_transcendence_basis_sum_elim g e j := by
  have hu : IsUnit (symmetric_power_matrix g e).det := (det_symmetric_power_ne_zero hg e).isUnit
  refine ⟨(symmetric_power_matrix g e)⁻¹.mulVec fun i => f.coeff i, ?_⟩
  ext n
  rw [finsetSum_coeff]
  rcases lt_or_ge n e with hn | hn
  · have : (symmetric_power_matrix g e).mulVec ((symmetric_power_matrix g e)⁻¹.mulVec fun i => f.coeff i) ⟨n, hn⟩ = f.coeff n := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
    rw [← this, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by simp [symmetric_power_matrix, is_transcendence_basis_sum_elim, mul_comm]
  · rw [(degree_lt_iff_coeff_zero f e).1 hf n hn]
    exact (Finset.sum_eq_zero fun j _ => by
      rw [coeff_smul, (degree_lt_iff_coeff_zero _ e).1 (basis_polynomial_degree_lt g j.2) n hn, smul_zero]).symm

def exi_110 (e : ℕ) (f : K[X]) (w : M.W) : Fin e → M.W := fun r => f.coeff r • w
def truncated_polynomial_matrix (T : K[X] →ₗ[K] K[X]) (e e' : ℕ) : Matrix (Fin e') (Fin e) K := fun r i => (T (X ^ (i : ℕ))).coeff r

theorem proportional_iff_eventually_proportional (e : ℕ) (c : K) (f : K[X]) (w : M.W) : exi_110 e (c • f) w = c • exi_110 e f w := by
  funext r; simp [exi_110, mul_smul]
theorem reduction_preserves_sum {J : Type*} (s : Finset J) (e : ℕ) (f : J → K[X]) (w : M.W) :
    exi_110 e (∑ j ∈ s, f j) w = ∑ j ∈ s, exi_110 e (f j) w := by
  funext r; simp [exi_110, finsetSum_coeff, Finset.sum_smul]

theorem coefficient_matrix_eq_mul_left (u : K[X]) (e e' : ℕ) : rectangular_polynomial_matrix u e e' = truncated_polynomial_matrix (LinearMap.mulLeft K u) e e' := rfl

theorem sum_coeff_eq_map_coeff (T : K[X] →ₗ[K] K[X]) {e : ℕ} {f : K[X]} (hf : f.degree < e) (r : ℕ) :
    ∑ i : Fin e, (T (X ^ (i : ℕ))).coeff r * f.coeff i = (T f).coeff r := by
  have : f = ∑ i : Fin e, f.coeff i • X ^ (i : ℕ) := by
    rw [sum_fin (fun i a => a • (X : K[X]) ^ i) (by simp) hf]
    simpa only [smul_eq_C_mul] using (sum_C_mul_X_pow_eq f).symm
  conv_rhs => rw [this]
  simp [finsetSum_coeff, mul_comm]

theorem reduction_commutes_with_map (T : K[X] →ₗ[K] K[X]) {e : ℕ} (e' : ℕ) {f : K[X]} (hf : f.degree < e) (w : M.W) :
    arithmeticAction_1 M.W (truncated_polynomial_matrix T e e') (exi_110 e f w) = exi_110 e' (T f) w := by
  funext r
  simp only [binary_map_apply_eq_sum, truncated_polynomial_matrix, exi_110, ← mul_smul, ← Finset.sum_smul, sum_coeff_eq_map_coeff T hf]

theorem truncated_matrix_mul (S T : K[X] →ₗ[K] K[X]) {e e' : ℕ} (e'' : ℕ) (h : ∀ i < e, (T (X ^ i)).degree < e') :
    truncated_polynomial_matrix S e' e'' * truncated_polynomial_matrix T e e' = truncated_polynomial_matrix (S ∘ₗ T) e e'' := by
  ext r i
  exact sum_coeff_eq_map_coeff S (h i i.2) r

theorem map_map_truncated_matrix (S T : K[X] →ₗ[K] K[X]) {e e' : ℕ} (e'' : ℕ) (h : ∀ i < e, (T (X ^ i)).degree < e')
    (A : M.Sub (Fin e)) : (A.map (truncated_polynomial_matrix T e e')).map (truncated_polynomial_matrix S e' e'') = A.map (truncated_polynomial_matrix (S ∘ₗ T) e e'') := by
  rw [int_102.Sub.ring_map_comp_compatible, truncated_matrix_mul S T e'' h]

theorem map_coefficient_matrix_comp (u v : K[X]) {e e' : ℕ} (e'' : ℕ) (h : e + u.natDegree ≤ e') (A : M.Sub (Fin e)) :
    (A.map (rectangular_polynomial_matrix u e e')).map (rectangular_polynomial_matrix v e' e'') = A.map (rectangular_polynomial_matrix (v * u) e e'') := by
  rw [coefficient_matrix_eq_mul_left, coefficient_matrix_eq_mul_left, coefficient_matrix_eq_mul_left, map_map_truncated_matrix _ _ _ fun i hi => degree_mul_lt le_rfl (degree_x_pow_lt hi) h,
    LinearMap.mulLeft_mul]

theorem truncated_matrix_id (e : ℕ) : truncated_polynomial_matrix (LinearMap.id : K[X] →ₗ[K] K[X]) e e = 1 := by
  ext r i
  simp [truncated_polynomial_matrix, coeff_X_pow, Matrix.one_apply, Fin.val_inj]

theorem truncated_matrix_sum {J : Type*} (s : Finset J) (T : J → K[X] →ₗ[K] K[X]) (e e' : ℕ) :
    truncated_polynomial_matrix (∑ j ∈ s, T j) e e' = ∑ j ∈ s, truncated_polynomial_matrix (T j) e e' := by
  ext r i
  simp [truncated_polynomial_matrix, finsetSum_coeff, Matrix.sum_apply]

theorem arithmetic_action_sum {ι κ J : Type} [Fintype ι] (s : Finset J) (t : J → Matrix κ ι K) (x : ι → M.W) :
    arithmeticAction_1 M.W (∑ j ∈ s, t j) x = ∑ j ∈ s, arithmeticAction_1 M.W (t j) x := by
  funext r
  simp only [binary_map_apply_eq_sum, Matrix.sum_apply, Finset.sum_smul, Finset.sum_apply]
  exact Finset.sum_comm

theorem bounded_reduction_of_transcendence_basis (g : Matrix (Fin 2) (Fin 2) K) (e : ℕ) (x : Fin e → M.W) :
    arithmeticAction_1 M.W (symmetric_power_matrix g e) x = ∑ i : Fin e, exi_110 e (is_transcendence_basis_sum_elim g e i) (x i) := by
  funext r
  simp only [binary_map_apply_eq_sum, Finset.sum_apply]
  rfl

def exists_unimodular_of_eval_independent (g : Matrix (Fin 2) (Fin 2) K) (A : ℕ → M.Sub Unit) (e : ℕ) : M.Sub (Fin e) :=
  (deriv_eq_sum_of_weighted_sum fun j : Fin e => A j).map (symmetric_power_matrix g e)

theorem initial_segment_eq_fin_sum (A : ℕ → M.Sub Unit) (e : ℕ) : exists_unimodular_of_eval_independent 1 A e = deriv_eq_sum_of_weighted_sum fun j : Fin e => A j := by
  rw [exists_unimodular_of_eval_independent, symmetric_power_matrix_one, int_102.Sub.map_one_1]

theorem reduced_basis_mem_lattice (g : Matrix (Fin 2) (Fin 2) K) (A : ℕ → M.Sub Unit) {e j : ℕ} (hj : j < e) {w : M.W}
    (hw : (fun _ => w) ∈ (A j).1) : exi_110 e (is_transcendence_basis_sum_elim g e j) w ∈ (exists_unimodular_of_eval_independent g A e).1 := by
  refine ⟨Pi.single ⟨j, hj⟩ w, (mem_coordinate_product_iff _ _).2 fun i => ?_, ?_⟩
  · by_cases h : i = ⟨j, hj⟩
    · simpa [h] using hw
    · rw [Pi.single_eq_of_ne h]; exact (A i).1.zero_mem
  · rw [bounded_reduction_of_transcendence_basis, Finset.sum_eq_single ⟨j, hj⟩ (fun i _ h => ?_) (by simp), Pi.single_eq_same]
    funext r; simp [exi_110, h]

theorem row_polynomial_reduction_mem {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (A : ℕ → M.Sub Unit) {e i : ℕ} {w : M.W}
    (hw : ∀ r, i ≤ r → (fun _ => w) ∈ (A r).1) {f : K[X]} (hf : f.degree < (e - i : ℕ)) :
    exi_110 e (matrix_row_polynomial g 0 ^ i * f) w ∈ (exists_unimodular_of_eval_independent g A e).1 := by
  obtain ⟨c, rfl⟩ := polynomial_expansion_of_degree_lt hg hf
  rw [Finset.mul_sum, reduction_preserves_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  have hj := j.2
  have : matrix_row_polynomial g 0 ^ i * is_transcendence_basis_sum_elim g (e - i) j = is_transcendence_basis_sum_elim g e (i + j) := by
    rw [is_transcendence_basis_sum_elim, is_transcendence_basis_sum_elim, pow_add, mul_assoc, show e - i - 1 - j = e - 1 - (i + j) by omega]
  rw [mul_smul_comm, proportional_iff_eventually_proportional, this]
  exact Submodule.smul_mem _ _ (reduced_basis_mem_lattice g A (by omega) (hw _ (by omega)))

theorem truncated_image_le_of_basis_mem (g : Matrix (Fin 2) (Fin 2) K) (A : ℕ → M.Sub Unit) (T : K[X] →ₗ[K] K[X]) {e e' : ℕ}
    {B : M.Sub (Fin e')} (h : ∀ i < e, ∀ w, (fun _ => w) ∈ (A i).1 → exi_110 e' (T (is_transcendence_basis_sum_elim g e i)) w ∈ B.1) :
    (exists_unimodular_of_eval_independent g A e).map (truncated_polynomial_matrix T e e') ≤ B := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  rw [bounded_reduction_of_transcendence_basis, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [reduction_commutes_with_map T e' (basis_polynomial_degree_lt g i.2)]
  exact h i i.2 _ ((mem_coordinate_product_iff _ _).1 hx i)

theorem polynomial_matrix_degree_bound_3 (g : Matrix (Fin 2) (Fin 2) K) {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0)
    {A A' : ℕ → M.Sub Unit} (T : K[X] →ₗ[K] K[X]) {e e' : ℕ} (σ : ℕ → ℕ) (hA : ∀ i r, σ i ≤ r → A i ≤ A' r)
    (h : ∀ i < e, ∃ f : K[X], f.degree < (e' - σ i : ℕ) ∧ T (is_transcendence_basis_sum_elim g e i) = matrix_row_polynomial g' 0 ^ σ i * f) :
    (exists_unimodular_of_eval_independent g A e).map (truncated_polynomial_matrix T e e') ≤ exists_unimodular_of_eval_independent g' A' e' := by
  refine truncated_image_le_of_basis_mem g A T fun i hi w hw => ?_
  obtain ⟨f, hf, e⟩ := h i hi
  rw [e]
  exact row_polynomial_reduction_mem hg' A' (fun r hr => hA i r hr hw) hf

theorem coefficient_inclusion_preserves_filtration {a : Inv_100 M} (h : a.divisor_degree_bound) {e e' : ℕ} (he : e ≤ e') : (a e).map (rectangular_polynomial_matrix 1 e e') ≤ a e' := by
  induction e', he using Nat.le_induction with
  | base => rw [coefficient_matrix_eq_mul_left, LinearMap.mulLeft_one, truncated_matrix_id, int_102.Sub.map_one_1]
  | succ n hn ih =>
    have := (int_102.Sub.map_monomial_1 _ ih).trans (h 0 1 n)
    rw [affine_matrix_eq_coeff_matrix, map_coefficient_matrix_comp _ _ _ (by simpa using hn)] at this
    simpa using this

theorem monomial_shift_preserves_filtration {a : Inv_100 M} (h : a.divisor_degree_bound) (i : ℕ) {e e' : ℕ} (he : e + i ≤ e') :
    (a e).map (rectangular_polynomial_matrix (X ^ i) e e') ≤ a e' := by
  induction i generalizing e with
  | zero => simpa using coefficient_inclusion_preserves_filtration h he
  | succ i ih =>
    have := (int_102.Sub.map_monomial_1 _ (h 1 0 e)).trans (ih (e := e + 1) (by omega))
    rw [affine_matrix_eq_coeff_matrix, map_coefficient_matrix_comp _ _ _ (by simp)] at this
    simpa [pow_succ] using this

theorem map_coefficient_matrix_le {a : Inv_100 M} (h : a.divisor_degree_bound) {u : K[X]} {e e' : ℕ} (he : e + u.natDegree ≤ e') :
    (a e).map (rectangular_polynomial_matrix u e e') ≤ a e' := by
  have : rectangular_polynomial_matrix u e e' = ∑ i ∈ Finset.range (u.natDegree + 1), u.coeff i • rectangular_polynomial_matrix (X ^ i) e e' := by
    ext r j
    conv_lhs => rw [rectangular_polynomial_matrix, u.as_sum_range_C_mul_X_pow, Finset.sum_mul, finsetSum_coeff]
    simp [Matrix.sum_apply, rectangular_polynomial_matrix, mul_assoc]
  rintro _ ⟨x, hx, rfl⟩
  rw [this, arithmetic_action_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [matrix_action_smul]
  exact Submodule.smul_mem _ _ (monomial_shift_preserves_filtration h i (by have := Finset.mem_range.1 hi; omega) ⟨x, hx, rfl⟩)

end NumberFieldGenerationBounds
end weighted_atlas_transform
end Ari_102
