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
  · simp
  · exact degree_lt_of_nat_degree_lt_1 (h hf)

theorem degree_mul_lt {u f : K[X]} {e m e' : ℕ} (hu : u.natDegree ≤ m) (hf : f.degree < e)
    (h : e + m ≤ e') :
    (u * f).degree < e' := by
  refine degree_lt_of_nat_degree_lt fun h0 => ?_
  have := (natDegree_lt_iff_degree_lt (right_ne_zero_of_mul h0)).2 hf
  have := natDegree_mul_le (p := u) (q := f)
  omega

theorem degree_x_pow_lt {i e : ℕ} (h : i < e) : (X ^ i : K[X]).degree < e :=
  degree_lt_of_nat_degree_lt_1 (by rw [natDegree_X_pow]; exact h)

theorem matrix_row_nat_degree_le_one (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) : (matrix_row_polynomial g i).natDegree ≤ 1 :=
  natDegree_linear_le

theorem nat_degree_row_pow_le (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) (n : ℕ) :
    (matrix_row_polynomial g i ^ n).natDegree ≤ n :=
  by simpa using natDegree_pow_le_of_le n (matrix_row_nat_degree_le_one g i)

def is_transcendence_basis_sum_elim (g : Matrix (Fin 2) (Fin 2) K) (e j : ℕ) : K[X] := matrix_row_polynomial g 0 ^ j * matrix_row_polynomial g 1 ^ (e - 1 - j)

theorem row_polynomial_pow_degree_lt (g : Matrix (Fin 2) (Fin 2) K) {e j : ℕ} (h : j < e) :
    (matrix_row_polynomial g 1 ^ (e - 1 - j)).degree < (e - j : ℕ) :=
  degree_lt_of_nat_degree_lt_1 ((nat_degree_row_pow_le g 1 _).trans_lt (by omega))

theorem basis_polynomial_degree_lt (g : Matrix (Fin 2) (Fin 2) K) {e j : ℕ} (h : j < e) : (is_transcendence_basis_sum_elim g e j).degree < e :=
  degree_mul_lt (nat_degree_row_pow_le g 0 j) (row_polynomial_pow_degree_lt g h) (by omega)

theorem polynomial_expansion_of_degree_lt {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {e : ℕ} {f : K[X]}
    (hf : f.degree < e) :
    ∃ c : Fin e → K, f = ∑ j, c j • is_transcendence_basis_sum_elim g e j := by
  classical
  obtain ⟨c, hc⟩ := Matrix.mulVec_surjective_iff_isUnit.2
    ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (det_symmetric_power_ne_zero hg e)))
    fun i : Fin e => f.coeff i
  refine ⟨c, ext fun n => ?_⟩
  rw [finsetSum_coeff]
  simp only [coeff_smul, smul_eq_mul]
  by_cases hn : n < e
  · simp [← congrFun hc ⟨n, hn⟩, Matrix.mulVec, dotProduct, symmetric_power_matrix, is_transcendence_basis_sum_elim, mul_comm]
  · have hn : (e : WithBot ℕ) ≤ n := by exact_mod_cast not_lt.1 hn
    simp [coeff_eq_zero_of_degree_lt (hf.trans_le hn),
      fun j : Fin e => coeff_eq_zero_of_degree_lt ((basis_polynomial_degree_lt g j.2).trans_le hn)]

def exi_110 (e : ℕ) (f : K[X]) (w : M.W) : Fin e → M.W := fun r => f.coeff r • w
def truncated_polynomial_matrix (T : K[X] →ₗ[K] K[X]) (e e' : ℕ) : Matrix (Fin e') (Fin e) K :=
  fun r i => (T (X ^ (i : ℕ))).coeff r

theorem proportional_iff_eventually_proportional (e : ℕ) (c : K) (f : K[X]) (w : M.W) : exi_110 e (c • f) w = c • exi_110 e f w := by
  funext r
  simp [exi_110, mul_smul]

theorem reduction_preserves_sum {J : Type*} (s : Finset J) (e : ℕ) (f : J → K[X]) (w : M.W) :
    exi_110 e (∑ j ∈ s, f j) w = ∑ j ∈ s, exi_110 e (f j) w := by
  funext r
  simp [exi_110, finsetSum_coeff, Finset.sum_smul]

theorem coefficient_matrix_eq_mul_left (u : K[X]) (e e' : ℕ) : rectangular_polynomial_matrix u e e' = truncated_polynomial_matrix (LinearMap.mulLeft K u) e e' := rfl

theorem sum_coeff_eq_map_coeff (T : K[X] →ₗ[K] K[X]) {e : ℕ} {f : K[X]} (hf : f.degree < e) (r : ℕ) :
    ∑ i : Fin e, (T (X ^ (i : ℕ))).coeff r * f.coeff i = (T f).coeff r := by
  by_cases h0 : f = 0
  · simp [h0]
  have hn := (natDegree_lt_iff_degree_lt h0).2 hf
  conv_rhs => rw [as_sum_range' f e hn]
  simp [finsetSum_coeff, Finset.sum_range, ← smul_X_eq_monomial, mul_comm]

theorem reduction_commutes_with_map (T : K[X] →ₗ[K] K[X]) {e : ℕ} (e' : ℕ) {f : K[X]} (hf : f.degree < e)
    (w : M.W) :
    arithmeticAction_1 M.W (truncated_polynomial_matrix T e e') (exi_110 e f w) = exi_110 e' (T f) w := by
  funext r
  simp only [binary_map_apply_eq_sum, truncated_polynomial_matrix, exi_110, smul_smul, ← Finset.sum_smul, sum_coeff_eq_map_coeff T hf]

theorem truncated_matrix_mul (S T : K[X] →ₗ[K] K[X]) {e e' : ℕ} (e'' : ℕ)
    (h : ∀ i < e, (T (X ^ i)).degree < e') :
    truncated_polynomial_matrix S e' e'' * truncated_polynomial_matrix T e e' = truncated_polynomial_matrix (S ∘ₗ T) e e'' := by
  ext r i
  simp only [Matrix.mul_apply, truncated_polynomial_matrix, LinearMap.comp_apply]
  exact sum_coeff_eq_map_coeff S (h i i.2) r

theorem map_map_truncated_matrix (S T : K[X] →ₗ[K] K[X]) {e e' : ℕ} (e'' : ℕ)
    (h : ∀ i < e, (T (X ^ i)).degree < e')
    (A : M.Sub (Fin e)) :
    (A.map (truncated_polynomial_matrix T e e')).map (truncated_polynomial_matrix S e' e'') = A.map (truncated_polynomial_matrix (S ∘ₗ T) e e'') := by
  rw [int_102.Sub.ring_map_comp_compatible, truncated_matrix_mul S T e'' h]

theorem map_coefficient_matrix_comp (u v : K[X]) {e e' : ℕ} (e'' : ℕ) (h : e + u.natDegree ≤ e')
    (A : M.Sub (Fin e)) :
    (A.map (rectangular_polynomial_matrix u e e')).map (rectangular_polynomial_matrix v e' e'') = A.map (rectangular_polynomial_matrix (v * u) e e'') := by
  simp only [coefficient_matrix_eq_mul_left]
  rw [map_map_truncated_matrix _ _ e'' fun i hi => degree_mul_lt le_rfl (degree_x_pow_lt hi) h]
  congr 2
  exact LinearMap.ext fun p => by simp

theorem truncated_matrix_id (e : ℕ) : truncated_polynomial_matrix (LinearMap.id : K[X] →ₗ[K] K[X]) e e = 1 := by
  ext r i
  simp [truncated_polynomial_matrix, Matrix.one_apply, coeff_X_pow, Fin.val_inj]

theorem truncated_matrix_sum {J : Type*} (s : Finset J) (T : J → K[X] →ₗ[K] K[X]) (e e' : ℕ) :
    truncated_polynomial_matrix (∑ j ∈ s, T j) e e' = ∑ j ∈ s, truncated_polynomial_matrix (T j) e e' := by
  ext r i
  simp [truncated_polynomial_matrix, Matrix.sum_apply, LinearMap.sum_apply, finsetSum_coeff]

theorem arithmetic_action_sum {ι κ J : Type} [Fintype ι] (s : Finset J) (t : J → Matrix κ ι K) (x : ι → M.W) :
    arithmeticAction_1 M.W (∑ j ∈ s, t j) x = ∑ j ∈ s, arithmeticAction_1 M.W (t j) x := by
  ext k
  simp only [binary_map_apply_eq_sum, Finset.sum_apply, Matrix.sum_apply, Finset.sum_smul]
  exact Finset.sum_comm

theorem bounded_reduction_of_transcendence_basis (g : Matrix (Fin 2) (Fin 2) K) (e : ℕ) (x : Fin e → M.W) :
    arithmeticAction_1 M.W (symmetric_power_matrix g e) x = ∑ i : Fin e, exi_110 e (is_transcendence_basis_sum_elim g e i) (x i) := by
  funext r
  rw [binary_map_apply_eq_sum, Finset.sum_apply]
  rfl

def exists_unimodular_of_eval_independent (g : Matrix (Fin 2) (Fin 2) K) (A : ℕ → M.Sub Unit) (e : ℕ) : M.Sub (Fin e) :=
  (deriv_eq_sum_of_weighted_sum fun j : Fin e => A j).map (symmetric_power_matrix g e)

theorem initial_segment_eq_fin_sum (A : ℕ → M.Sub Unit) (e : ℕ) : exists_unimodular_of_eval_independent 1 A e = deriv_eq_sum_of_weighted_sum fun j : Fin e => A j := by
  simp only [exists_unimodular_of_eval_independent, symmetric_power_matrix_one, int_102.Sub.map_one_1]

theorem reduced_basis_mem_lattice (g : Matrix (Fin 2) (Fin 2) K) (A : ℕ → M.Sub Unit) {e j : ℕ} (hj : j < e)
    {w : M.W}
    (hw : (fun _ => w) ∈ (A j).1) : exi_110 e (is_transcendence_basis_sum_elim g e j) w ∈ (exists_unimodular_of_eval_independent g A e).1 := by
  classical
  rw [exists_unimodular_of_eval_independent, int_102.Sub.variable_pow_eq_sum_iff_map]
  refine ⟨Pi.single (⟨j, hj⟩ : Fin e) w, (mem_coordinate_product_iff _ _).2 fun i => ?_, ?_⟩
  · rcases eq_or_ne i ⟨j, hj⟩ with rfl | hi
    · simpa using hw
    · convert (A i).1.zero_mem using 1
      exact funext fun _ => by simp [Pi.single_eq_of_ne hi]
  · rw [bounded_reduction_of_transcendence_basis, Fintype.sum_eq_single (⟨j, hj⟩ : Fin e)]
    · simp
    exact fun i hi => funext fun r => by simp [exi_110, Pi.single_eq_of_ne hi]

theorem row_polynomial_reduction_mem {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (A : ℕ → M.Sub Unit)
    {e i : ℕ} {w : M.W}
    (hw : ∀ r, i ≤ r → (fun _ => w) ∈ (A r).1) {f : K[X]} (hf : f.degree < (e - i : ℕ)) :
    exi_110 e (matrix_row_polynomial g 0 ^ i * f) w ∈ (exists_unimodular_of_eval_independent g A e).1 := by
  obtain ⟨c, rfl⟩ := polynomial_expansion_of_degree_lt hg hf
  rw [Finset.mul_sum, reduction_preserves_sum]
  refine (exists_unimodular_of_eval_independent g A e).1.sum_mem fun k _ => ?_
  have hk : i + k < e := by have := k.2; omega
  have hb : matrix_row_polynomial g 0 ^ i * (c k • is_transcendence_basis_sum_elim g (e - i) k) = c k • is_transcendence_basis_sum_elim g e (i + k) := by
    simp only [mul_smul_comm, is_transcendence_basis_sum_elim, ← mul_assoc, ← pow_add,
      show e - i - 1 - (k : ℕ) = e - 1 - (i + k) by omega]
  rw [hb, proportional_iff_eventually_proportional]
  exact (exists_unimodular_of_eval_independent g A e).1.smul_mem _ (reduced_basis_mem_lattice g A hk (hw _ (Nat.le_add_right i k)))

theorem truncated_image_le_of_basis_mem (g : Matrix (Fin 2) (Fin 2) K) (A : ℕ → M.Sub Unit) (T : K[X] →ₗ[K] K[X])
    {e e' : ℕ}
    {B : M.Sub (Fin e')}
    (h : ∀ i < e, ∀ w, (fun _ => w) ∈ (A i).1 → exi_110 e' (T (is_transcendence_basis_sum_elim g e i)) w ∈ B.1) :
    (exists_unimodular_of_eval_independent g A e).map (truncated_polynomial_matrix T e e') ≤ B := by
  rw [exists_unimodular_of_eval_independent, int_102.Sub.ring_map_comp_compatible, int_102.Sub.map_le_iff_le_comap_2, int_102.Sub.le_iff_pointwise]
  intro x hx
  rw [int_102.Sub.mem_matrix_preimage_iff, matrix_mul_action_eq_comp_apply, bounded_reduction_of_transcendence_basis, map_sum]
  refine B.1.sum_mem fun i _ => ?_
  rw [reduction_commutes_with_map T e' (basis_polynomial_degree_lt g i.2)]
  exact h i i.2 _ ((mem_coordinate_product_iff _ x).1 hx i)

theorem polynomial_matrix_degree_bound_3 (g : Matrix (Fin 2) (Fin 2) K) {g' : Matrix (Fin 2) (Fin 2) K}
    (hg' : g'.det ≠ 0)
    {A A' : ℕ → M.Sub Unit} (T : K[X] →ₗ[K] K[X]) {e e' : ℕ} (σ : ℕ → ℕ)
    (hA : ∀ i r, σ i ≤ r → A i ≤ A' r)
    (h : ∀ i < e, ∃ f : K[X], f.degree < (e' - σ i : ℕ) ∧ T (is_transcendence_basis_sum_elim g e i) = matrix_row_polynomial g' 0 ^ σ i * f) :
    (exists_unimodular_of_eval_independent g A e).map (truncated_polynomial_matrix T e e') ≤ exists_unimodular_of_eval_independent g' A' e' := by
  refine truncated_image_le_of_basis_mem g A T fun i hi w hw => ?_
  obtain ⟨f, hf, hT⟩ := h i hi
  rw [hT]
  exact row_polynomial_reduction_mem hg' A' (fun r hr => int_102.Sub.le_iff_pointwise.1 (hA i r hr) hw) hf

private theorem coefficient_matrix_one_diagonal (e : ℕ) : rectangular_polynomial_matrix (1 : K[X]) e e = 1 := by
  rw [coefficient_matrix_eq_mul_left, LinearMap.mulLeft_one, truncated_matrix_id]

private theorem map_pow_le_filtration {a : Inv_100 M} {v : K[X]} (wed_100 : v.natDegree ≤ 1)
    (h : ∀ n, (a n).map (rectangular_polynomial_matrix v n (n + 1)) ≤ a (n + 1)) (e d : ℕ) :
    (a e).map (rectangular_polynomial_matrix (v ^ d) e (e + d)) ≤ a (e + d) := by
  induction d with
  | zero => rw [pow_zero, add_zero, coefficient_matrix_one_diagonal, int_102.Sub.map_one_1]
  | succ d ih =>
    have := natDegree_pow_le_of_le d wed_100
    rw [pow_succ', ← map_coefficient_matrix_comp (e' := e + d) _ _ _ (by omega)]
    exact (int_102.Sub.map_monomial_1 _ ih).trans (h _)

theorem coefficient_inclusion_preserves_filtration {a : Inv_100 M} (h : a.divisor_degree_bound) {e e' : ℕ} (he : e ≤ e') :
    (a e).map (rectangular_polynomial_matrix 1 e e') ≤ a e' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le he
  simpa using map_pow_le_filtration (v := 1) (by simp) (fun n => by simpa [affine_matrix_eq_coeff_matrix] using h 0 1 n) e d

theorem monomial_shift_preserves_filtration {a : Inv_100 M} (h : a.divisor_degree_bound) (i : ℕ) {e e' : ℕ} (he : e + i ≤ e') :
    (a e).map (rectangular_polynomial_matrix (X ^ i) e e') ≤ a e' := by
  rw [← one_mul (X ^ i : K[X]), ← map_coefficient_matrix_comp (e' := e + i) _ _ _ (by simp)]
  exact (int_102.Sub.map_monomial_1 _ (map_pow_le_filtration natDegree_X_le
    (fun n => by simpa [affine_matrix_eq_coeff_matrix] using h 1 0 n) e i)).trans (coefficient_inclusion_preserves_filtration h he)

theorem map_coefficient_matrix_le {a : Inv_100 M} (h : a.divisor_degree_bound) {u : K[X]} {e e' : ℕ} (he : e + u.natDegree ≤ e') :
    (a e).map (rectangular_polynomial_matrix u e e') ≤ a e' := by
  have h_mem_1416 : rectangular_polynomial_matrix u e e' =
      ∑ k ∈ Finset.range (u.natDegree + 1), u.coeff k • rectangular_polynomial_matrix (X ^ k) e e' := by
    ext r i
    simp only [rectangular_polynomial_matrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    conv_lhs => rw [u.as_sum_range_C_mul_X_pow]
    simp only [Finset.sum_mul, finsetSum_coeff, mul_assoc, coeff_C_mul]
  rw [int_102.Sub.map_le_iff_le_comap_2, int_102.Sub.le_iff_pointwise]
  intro x hx
  rw [int_102.Sub.mem_matrix_preimage_iff, h_mem_1416, arithmetic_action_sum]
  refine (a e').1.sum_mem fun k hk => ?_
  rw [matrix_action_smul]
  refine (a e').1.smul_mem _
    (int_102.Sub.le_iff_pointwise.1 (monomial_shift_preserves_filtration h k ?_) (int_102.Sub.variable_pow_eq_sum_iff_map.2 ⟨x, hx, rfl⟩))
  have := Finset.mem_range.1 hk
  omega

end NumberFieldGenerationBounds
end weighted_atlas_transform
end Ari_102
