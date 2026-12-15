module

public import P.EvalMemComplexityFiltration_M64247
public import P.InfinitePlaceLogSum_M76010
import P.ExistsUniformIndepResiduePair_M41742

@[expose] public section

open Polynomial hiding map_map
open scoped BigOperators
noncomputable section
namespace Ari_102
namespace weighted_atlas_transform
namespace PolynomialMatrices_2
open int_102.Sub Fin_101 PolynomialMatrixAction
variable {K : Type} [Field K] {M : Fin_101.{0} K}

theorem coefficient_matrix_add (p q : K[X]) (e e' : ℕ) : rectangular_polynomial_matrix (p + q) e e' = rectangular_polynomial_matrix p e e' + rectangular_polynomial_matrix q e e' := by
  ext i j
  simp [rectangular_polynomial_matrix, add_mul]

theorem coefficient_matrix_const_mul (c : K) (p : K[X]) (e e' : ℕ) : rectangular_polynomial_matrix (C c * p) e e' = c • rectangular_polynomial_matrix p e e' := by
  ext i j
  simp [rectangular_polynomial_matrix, mul_assoc]

theorem homogeneous_evaluation_of_power (p : K × K) {d j : ℕ} (h : j ≤ d) : PolynomialMatrices_1.val p d (X ^ j) = p.1 ^ j * p.2 ^ (d - j) := by
  rw [PolynomialMatrices_1.generating_point_specialization, Finset.sum_eq_single ⟨j, by omega⟩ (fun i _ hi => ?_) (by simp)]
  · simp
  · rw [coeff_X_pow, ite_eq_right fun h' => hi (Fin.ext h'), mul_zero]

theorem monomial_row_mul_coefficient_matrix (p : K × K) {q : K[X]} {m e e' : ℕ} (hq : q.natDegree ≤ m) (he : e' = e + m) :
    binary_monomial_row p e' * rectangular_polynomial_matrix q e e' = PolynomialMatrices_1.val p m q • binary_monomial_row p e := by
  ext u j
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by have := j.2; omega⟩
  obtain rfl : e' = m + d + 1 := by omega
  have hj : (j : ℕ) ≤ d := Nat.lt_succ_iff.1 j.2
  have h := PolynomialMatrices_1.residue_congr_mul p hq ((natDegree_X_pow_le (j : ℕ)).trans hj)
  rw [PolynomialMatrices_1.generating_point_specialization, homogeneous_evaluation_of_power p hj] at h
  exact h

theorem derivation_minor_bound_1 {p : K × K} (hp : p ≠ 0) (m : ℕ) : ∃ j ≤ m, PolynomialMatrices_1.val p m (X ^ j) ≠ 0 := by
  by_cases h : p.1 = 0
  · refine ⟨0, m.zero_le, ?_⟩
    rw [homogeneous_evaluation_of_power p m.zero_le, pow_zero, one_mul]
    exact pow_ne_zero _ fun h₂ => hp (Prod.ext h h₂)
  · exact ⟨m, le_rfl, by simp [homogeneous_evaluation_of_power p le_rfl, h]⟩

theorem exists_homogeneous_division_remainder {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {n : ℕ} {p : K[X]}
    (hp : p.natDegree ≤ n + 1) :
    ∃ (u : K[X]) (c : K), u.natDegree ≤ n ∧ p = matrix_row_polynomial g 0 * u + C c * matrix_row_polynomial g 1 ^ (n + 1) := by
  obtain ⟨y, hy⟩ := PolynomialMatrices_1.symmetric_power_mul_vec_surjective hg (PolynomialMatrices_1.eval_two_relation_of_algebraic_coefficients (n + 2) p)
  rw [PolynomialMatrices_1.matrix_row_polynomial_expansion] at hy
  have deg : p.degree < (n + 2 : ℕ) := degree_le_natDegree.trans_lt (Nat.cast_lt.2 (by omega))
  refine ⟨_, y 0, natDegree_le_iff_degree_le.2
    (Order.le_of_lt_succ (PolynomialMatrices_1.row_monomial_degree_lt g fun j : Fin (n + 1) => y j.succ)), ?_⟩
  rw [PolynomialMatrices_1.eq_of_truncated_polynomial_eq deg (PolynomialMatrices_1.row_monomial_degree_lt g y) hy, Fin.sum_univ_succ, add_comm, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.val_succ, show n + 2 - 1 - (j + 1) = n + 1 - 1 - j by omega]
    ring
  · simp

theorem comap_bot_eq_map_row_pow {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q m : ℕ) :
    exi_108 (induced_rectangular_matrix g q (m + q)) (⊥ : M.Sub _) = (⊤ : M.Sub _).map (rectangular_polynomial_matrix (matrix_row_polynomial g 0 ^ q) m (m + q)) := by
  refine kernel_eq_image_of_exact ?_ fun x hx => ?_
  · ext i j
    exact congrFun (PolynomialMatrices_1.row_power_mul_vec_zero hg q (PolynomialMatrices_1.degree_pow_lt_of_fin j)) i
  · obtain ⟨f, hf, rfl⟩ := PolynomialMatrices_1.exists_polynomial_of_coefficients x
    obtain ⟨u, hu, rfl⟩ := PolynomialMatrices_1.exists_differentiable_factor_1 hg hf hx
    exact ⟨_, PolynomialMatrices_1.dimension_mul_polynomial _ hu _⟩

section CMFieldProperties_1
variable {𝒰 : Set (M.Sub Unit)} {ι J : Type} [Fintype ι] [Fintype J] {A : J → M.Sub ι}

theorem generated_sublattice_finset_inf (h : ∀ j, int_102.GeneratedSublattice 𝒰 ι (A j)) : int_102.GeneratedSublattice 𝒰 ι (⨅ j, A j : M.Sub ι) :=
  Finset.inf_univ_eq_iInf A ▸ int_102.GeneratedSublattice.ideal_condition_finset_inf _ fun j _ => h j

theorem generated_sublattice_isup (h : ∀ j, int_102.GeneratedSublattice 𝒰 ι (A j)) : int_102.GeneratedSublattice 𝒰 ι (⨆ j, A j : M.Sub ι) :=
  Finset.sup_univ_eq_iSup A ▸ int_102.GeneratedSublattice.integral_hypotheses_finite_union _ fun j _ => h j
end CMFieldProperties_1

variable {e e' e'' : ℕ}

def is_unit_of_specialized_block_matrix (A : M.Sub (Fin e)) (e' : ℕ) : M.Sub (Fin e') :=
  ⨆ i : Fin (e' - e + 1), A.map (rectangular_polynomial_matrix (X ^ (i : ℕ)) e e')

variable {A : M.Sub (Fin e)}

theorem witt_lift_of_coordinate_congruence (he : e ≤ e') {B : M.Sub (Fin e')}
    (h : ∀ i, i + e ≤ e' → A.map (rectangular_polynomial_matrix (X ^ i) e e') ≤ B) : is_unit_of_specialized_block_matrix A e' ≤ B :=
  iSup_le fun i => h i (by have := i.2; omega)

theorem map_coefficient_matrix_le_1 {p : K[X]} (hp : p.natDegree + e ≤ e') : A.map (rectangular_polynomial_matrix p e e') ≤ is_unit_of_specialized_block_matrix A e' := by
  have sum : rectangular_polynomial_matrix p e e' = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i • rectangular_polynomial_matrix (X ^ i) e e' := by
    ext i j
    conv_lhs => rw [rectangular_polynomial_matrix, p.as_sum_range_C_mul_X_pow, Finset.sum_mul, finsetSum_coeff]
    simp only [Matrix.sum_apply, Matrix.smul_apply, rectangular_polynomial_matrix, mul_assoc, coeff_C_mul, smul_eq_mul]
  rw [sum]
  refine map_sum_le_1 _ _ fun i hi => (map_smul_le _ _ _).trans ?_
  exact le_iSup_of_le (α := M.Sub _) ⟨i, by have := Finset.mem_range.1 hi; omega⟩ le_rfl

theorem bounded_adjoin_representation_generator (A : M.Sub (Fin e)) : is_unit_of_specialized_block_matrix A e = A := by
  refine le_antisymm (witt_lift_of_coordinate_congruence le_rfl fun i hi => ?_) ?_
  · rw [show i = 0 by omega, pow_zero, coefficient_matrix_one_diag, int_102.Sub.map_one_1]
  · simpa [coefficient_matrix_one_diag] using map_coefficient_matrix_le_1 (A := A) (p := 1) (e' := e) (by simp)

theorem extend_bottom_eq_bottom (e e' : ℕ) : is_unit_of_specialized_block_matrix (⊥ : M.Sub (Fin e)) e' = ⊥ := by simp [is_unit_of_specialized_block_matrix]

theorem matrix_subspace_mono {A B : M.Sub (Fin e)} (h : A ≤ B) (e' : ℕ) : is_unit_of_specialized_block_matrix A e' ≤ is_unit_of_specialized_block_matrix B e' :=
  iSup_mono fun _ => map_monomial_1 _ h

theorem specialized_block_bound_monotone {a : Inv_100 M} (ha : a.divisor_degree_bound) (he : e ≤ e') : is_unit_of_specialized_block_matrix (a e) e' ≤ a e' :=
  witt_lift_of_coordinate_congruence he fun i hi => map_polynomial_le_of_map_variable_le ha fun j hj => by rw [natDegree_X_pow]; omega

theorem coefficient_matrix_map_le (he : e ≤ e') {q : K[X]} (hq : q.natDegree + e' ≤ e'') :
    (is_unit_of_specialized_block_matrix A e').map (rectangular_polynomial_matrix q e' e'') ≤ is_unit_of_specialized_block_matrix A e'' := by
  refine map_le_iff_le_comap_2.2 (witt_lift_of_coordinate_congruence he fun i hi => map_le_iff_le_comap_2.1 ?_)
  rw [ring_map_comp_compatible, polynomial_coefficient_matrix_mul q (by simpa using hi)]
  exact map_coefficient_matrix_le_1 (by have := nat_degree_mul_x_pow_le q i; omega)

theorem block_specialization_le_iterate (he : e ≤ e') (lie_bracket_eq_zero_of_ne : e' ≤ e'') : is_unit_of_specialized_block_matrix A e'' ≤ is_unit_of_specialized_block_matrix (is_unit_of_specialized_block_matrix A e') e'' := by
  refine witt_lift_of_coordinate_congruence (he.trans lie_bracket_eq_zero_of_ne) fun i hi => ?_
  obtain ⟨a, b, rfl, ha, hb⟩ : ∃ a b, i = b + a ∧ a + e ≤ e' ∧ b + e' ≤ e'' :=
    ⟨min i (e' - e), i - min i (e' - e), by omega, by omega, by omega⟩
  rw [pow_add, ← polynomial_coefficient_matrix_mul _ (e' := e') (by simpa using ha), ← ring_map_comp_compatible]
  exact (map_monomial_1 _ (map_coefficient_matrix_le_1 (by simpa using ha))).trans (map_coefficient_matrix_le_1 (by simpa using hb))

theorem map_block_binary_monomial {p : K × K} (hp : p ≠ 0) (he : e ≤ e') : (is_unit_of_specialized_block_matrix A e').map (binary_monomial_row p e') = A.map (binary_monomial_row p e) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le he
  apply le_antisymm
  · refine map_le_iff_le_comap_2.2 (witt_lift_of_coordinate_congruence he fun i hi => map_le_iff_le_comap_2.1 ?_)
    rw [ring_map_comp_compatible, monomial_row_mul_coefficient_matrix p (m := m) (by rw [natDegree_X_pow]; omega) rfl]
    exact map_smul_le _ _ _
  · obtain ⟨j, hj, val⟩ := derivation_minor_bound_1 hp m
    rw [← map_unit_smul val.isUnit, ← monomial_row_mul_coefficient_matrix p (by simpa using hj) rfl, ← ring_map_comp_compatible]
    exact map_monomial_1 _ (map_coefficient_matrix_le_1 (by rw [natDegree_X_pow]; omega))

section Pair
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem block_succ_le_row_images (j : ℕ) : is_unit_of_specialized_block_matrix A (e + j + 1) ≤
    (is_unit_of_specialized_block_matrix A (e + j)).map (linear_form_mul_matrix (g 0 0) (g 0 1) (e + j)) ⊔ A.map (rectangular_polynomial_matrix (matrix_row_polynomial g 1 ^ (j + 1)) e (e + j + 1)) := by
  refine witt_lift_of_coordinate_congruence (by omega) fun i hi => ?_
  obtain ⟨u, c, hu, eq⟩ := exists_homogeneous_division_remainder hg (p := X ^ i) (n := j) (by rw [natDegree_X_pow]; omega)
  rw [eq, coefficient_matrix_add, coefficient_matrix_const_mul]
  refine (map_add_le_sup _ _ _).trans (sup_le_sup ?_ (map_smul_le _ _ _))
  rw [← polynomial_coefficient_matrix_mul _ (e' := e + j) (by omega), ← ring_map_comp_compatible, affine_matrix_eq_coeff_matrix]
  exact map_monomial_1 _ (map_coefficient_matrix_le_1 (by omega))

theorem comap_le_linear_form_image (n : ℕ) :
    exi_108 (rectangular_polynomial_matrix (matrix_row_polynomial g 1 ^ n) (e + 1) (e + n + 1)) ((⊤ : M.Sub _).map (linear_form_mul_matrix (g 0 0) (g 0 1) (e + n))) ≤
      (⊤ : M.Sub _).map (linear_form_mul_matrix (g 0 0) (g 0 1) e) := by
  have hp : matrix_coordinate_pair g ≠ 0 := fun h => hg (by
    obtain ⟨h₀, h₁⟩ := Prod.mk_eq_zero.1 h
    simp [Matrix.det_fin_two, h₁, neg_eq_zero.1 h₀])
  have ker : ∀ d, (⊤ : M.Sub _).map (linear_form_mul_matrix (g 0 0) (g 0 1) d) = exi_108 (binary_monomial_row (matrix_coordinate_pair g) (d + 1)) ⊥ := fun d => by
    rw [binary_monomial_bound_of_ne_zero hp, matrix_coordinate_pair, neg_neg]
  have val : PolynomialMatrices_1.val (matrix_coordinate_pair g) n (matrix_row_polynomial g 1 ^ n) ≠ 0 := by
    rw [PolynomialMatrices_1.val_row_polynomial_pow]
    refine pow_ne_zero _ fun h => hg ?_
    rw [Matrix.det_fin_two]
    simp only [matrix_coordinate_pair] at h
    linear_combination h
  rw [ker, ker, matrix_pullback_comp, monomial_row_mul_coefficient_matrix _ (PolynomialMatrices_1.nat_degree_row_pow_le g 1 n) (by omega),
    matrix_map_unit_smul val.isUnit]

theorem block_le_linear_form_image {a : Inv_100 M} (ha : a.divisor_degree_bound) (sat : PolynomialComapCompatibility a (matrix_row_polynomial g 1) 1) (e j : ℕ) :
    is_unit_of_specialized_block_matrix (a e) (e + j + 1) ⊓ (a (e + j)).map (linear_form_mul_matrix (g 0 0) (g 0 1) (e + j)) ≤
      (is_unit_of_specialized_block_matrix (a e) (e + j)).map (linear_form_mul_matrix (g 0 0) (g 0 1) (e + j)) := by
  have hl : (g 0 0, g 0 1) ≠ 0 := fun h => hg (by
    obtain ⟨h₀, h₁⟩ := Prod.mk_eq_zero.1 h
    simp [Matrix.det_fin_two, h₀, h₁])
  have low := map_monomial_1 (linear_form_mul_matrix (g 0 0) (g 0 1) (e + j)) (specialized_block_bound_monotone ha (Nat.le_add_right e j))
  refine (inf_le_inf_right _ (block_succ_le_row_images hg j)).trans ((sup_inf_assoc_of_le _ low).trans_le (sup_le le_rfl ?_))
  rcases e with _ | d
  · rw [sub_eq_of_is_empty (a 0) ⊥, int_102.Sub.map_bot_1, bot_inf_eq]
    exact bot_le
  rintro _ ⟨⟨f, hf, rfl⟩, f₁, hf₁, e₁⟩
  have deg := PolynomialMatrices_1.nat_degree_row_pow_le g 1
  have iterate_growth_rate := PolynomialMatrices_1.matrix_row_nat_degree_le_one g 0
  have log_106 := PolynomialMatrices_1.matrix_row_nat_degree_le_one g 1
  obtain ⟨f₂, -, rfl⟩ : f ∈ ((⊤ : M.Sub _).map (linear_form_mul_matrix (g 0 0) (g 0 1) d)).1 := by
    have := comap_le_linear_form_image (M := M) hg (e := d) (j + 1)
    rw [show d + (j + 1) = d + 1 + j by omega] at this
    exact this (mem_matrix_preimage_iff.2 ⟨f₁, subfield_condition_top _, e₁⟩)
  have comm : rectangular_polynomial_matrix (matrix_row_polynomial g 1 ^ (j + 1)) (d + 1) (d + 1 + j + 1) * linear_form_mul_matrix (g 0 0) (g 0 1) d =
      linear_form_mul_matrix (g 0 0) (g 0 1) (d + 1 + j) * rectangular_polynomial_matrix (matrix_row_polynomial g 1 ^ (j + 1)) d (d + 1 + j) := by
    rw [affine_matrix_eq_coeff_matrix, affine_matrix_eq_coeff_matrix, polynomial_coefficient_matrix_mul _ (by have := nat_degree_linear_factor_le_one (g 0 0) (g 0 1); omega),
      polynomial_coefficient_matrix_mul _ (by have := deg (j + 1); omega), mul_comm]
  rw [matrix_action_comp_1, comm, ← matrix_action_comp_1] at e₁ ⊢
  have e₂ : f₁ = arithmeticAction_1 M.W (rectangular_polynomial_matrix (matrix_row_polynomial g 1 ^ (j + 1)) d (d + 1 + j)) f₂ :=
    sub_eq_zero.1 (mem_bot_of_empty_variables.1 ((MatrixPolynomials.linear_form_preimage_bot hl _).le (mem_matrix_preimage_iff.2 (mem_bot_of_empty_variables.2 (by rw [map_sub, e₁, sub_self])))))
  have hf₂ : f₂ ∈ (a d).1 := ((sat.pow (j + 1)).comap_eq d _ (by omega)).le (mem_matrix_preimage_iff.2 (e₂ ▸ hf₁))
  refine ⟨_, ?_, rfl⟩
  rw [pow_succ, ← polynomial_coefficient_matrix_mul _ (e' := d + 1) (by omega), ← matrix_action_comp_1]
  exact map_coefficient_matrix_le_1 (by have := deg j; omega) ⟨_, (sat.comap_eq d _ rfl).ge hf₂, rfl⟩
end Pair

end PolynomialMatrices_2
end weighted_atlas_transform
end Ari_102
