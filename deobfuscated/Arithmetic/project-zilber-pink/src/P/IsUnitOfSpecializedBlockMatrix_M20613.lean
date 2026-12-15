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
  ext r i
  simp [rectangular_polynomial_matrix, add_mul]

theorem coefficient_matrix_const_mul (c : K) (p : K[X]) (e e' : ℕ) : rectangular_polynomial_matrix (C c * p) e e' = c • rectangular_polynomial_matrix p e e' := by
  ext r i
  simp [rectangular_polynomial_matrix, mul_assoc]

theorem homogeneous_evaluation_of_power (p : K × K) {d j : ℕ} (h : j ≤ d) : PolynomialMatrices_1.val p d (X ^ j) = p.1 ^ j * p.2 ^ (d - j) := by
  rw [PolynomialMatrices_1.generating_point_specialization,
    Fin.sum_univ_eq_sum_range (fun i => p.1 ^ i * p.2 ^ (d - i) * (X ^ j : K[X]).coeff i)]
  simp [coeff_X_pow, Nat.lt_succ_of_le h]

theorem monomial_row_mul_coefficient_matrix (p : K × K) {q : K[X]} {m e e' : ℕ} (hq : q.natDegree ≤ m) (he : e' = e + m) :
    binary_monomial_row p e' * rectangular_polynomial_matrix q e e' = PolynomialMatrices_1.val p m q • binary_monomial_row p e := by
  subst he
  ext u ⟨i, hi⟩
  have key := PolynomialMatrices_1.residue_congr_mul p hq (f' := X ^ i) (d' := e - 1) (by rw [natDegree_X_pow]; omega)
  rw [homogeneous_evaluation_of_power p (by omega : i ≤ e - 1), PolynomialMatrices_1.generating_point_specialization p (m + (e - 1)) (q * X ^ i),
    Fin.sum_univ_eq_sum_range (fun r : ℕ => p.1 ^ r * p.2 ^ (m + (e - 1) - r) * (q * X ^ i : K[X]).coeff r),
    show m + (e - 1) + 1 = e + m by omega] at key
  simp only [Matrix.mul_apply, binary_monomial_row, rectangular_polynomial_matrix, Matrix.smul_apply, smul_eq_mul]
  rw [show e + m - 1 = m + (e - 1) by omega,
    Fin.sum_univ_eq_sum_range (fun r : ℕ => p.1 ^ r * p.2 ^ (m + (e - 1) - r) * (q * X ^ i : K[X]).coeff r), ← key]

theorem derivation_minor_bound_1 {p : K × K} (hp : p ≠ 0) (m : ℕ) : ∃ j ≤ m, PolynomialMatrices_1.val p m (X ^ j) ≠ 0 := by
  by_cases h2 : p.2 = 0
  · have h1 : p.1 ≠ 0 := fun h1 => hp (Prod.ext h1 h2)
    exact ⟨m, le_rfl, by simp [homogeneous_evaluation_of_power, h1]⟩
  · exact ⟨0, Nat.zero_le m, by rw [homogeneous_evaluation_of_power p (Nat.zero_le m)]; simp [h2]⟩

theorem exists_homogeneous_division_remainder {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {n : ℕ} {p : K[X]}
    (hp : p.natDegree ≤ n + 1) :
    ∃ (u : K[X]) (c : K), u.natDegree ≤ n ∧ p = matrix_row_polynomial g 0 * u + C c * matrix_row_polynomial g 1 ^ (n + 1) := by
  obtain ⟨y, hy⟩ := PolynomialMatrices_1.symmetric_power_mul_vec_surjective hg (PolynomialMatrices_1.eval_two_relation_of_algebraic_coefficients (n + 2) p)
  rw [PolynomialMatrices_1.matrix_row_polynomial_expansion] at hy
  have hpd : p.degree < (n + 2 : ℕ) :=
    (degree_le_of_natDegree_le hp).trans_lt (by norm_cast; omega)
  have hp' := PolynomialMatrices_1.eq_of_truncated_polynomial_eq hpd (PolynomialMatrices_1.row_monomial_degree_lt g y) hy
  refine ⟨∑ j : Fin (n + 1), C (y j.succ) * (matrix_row_polynomial g 0 ^ (j : ℕ) * matrix_row_polynomial g 1 ^ (n - j)), y 0, ?_, ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
    have := PolynomialMatrices_1.nat_degree_row_pow_le g 0 j
    have := PolynomialMatrices_1.nat_degree_row_pow_le g 1 (n - j)
    omega
  · rw [hp', Fin.sum_univ_succ, Finset.mul_sum, add_comm (C (y 0) * _)]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fin.val_succ, show n + 2 - 1 - ((j : ℕ) + 1) = n - j by omega, pow_succ]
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

theorem generated_sublattice_finset_inf (h : ∀ j, int_102.GeneratedSublattice 𝒰 ι (A j)) : int_102.GeneratedSublattice 𝒰 ι (⨅ j, A j : M.Sub ι) := by
  rw [← Finset.inf_univ_eq_iInf]
  exact int_102.GeneratedSublattice.ideal_condition_finset_inf _ fun j _ => h j

theorem generated_sublattice_isup (h : ∀ j, int_102.GeneratedSublattice 𝒰 ι (A j)) : int_102.GeneratedSublattice 𝒰 ι (⨆ j, A j : M.Sub ι) := by
  rw [← Finset.sup_univ_eq_iSup]
  exact int_102.GeneratedSublattice.integral_hypotheses_finite_union _ fun j _ => h j
end CMFieldProperties_1

section Maps
variable {ι κ J : Type} [Fintype ι] [Fintype κ]

private theorem map_add_le_sup (s t : Matrix κ ι K) (B : M.Sub ι) : B.map (s + t) ≤ B.map s ⊔ B.map t := by
  rintro _ ⟨x, hx, rfl⟩
  rw [witt_action_add]
  exact Submodule.add_mem_sup ⟨x, hx, rfl⟩ ⟨x, hx, rfl⟩

private theorem map_smul_le (c : K) (t : Matrix κ ι K) (B : M.Sub ι) : B.map (c • t) ≤ B.map t := by
  rintro _ ⟨x, hx, rfl⟩
  rw [matrix_action_smul]
  exact Submodule.smul_mem _ c ⟨x, hx, rfl⟩

private theorem cone_map_equivariant {c : K} (hc : c ≠ 0) (t : Matrix κ ι K) (B : M.Sub ι) : B.map (c • t) = B.map t :=
  le_antisymm (map_smul_le c t B) (by simpa [smul_smul, inv_mul_cancel₀ hc] using map_smul_le c⁻¹ (c • t) B)

private theorem matrix_map_bot_smul {c : K} (hc : c ≠ 0) (t : Matrix κ ι K) :
    exi_108 (c • t) (⊥ : M.Sub κ) = exi_108 t ⊥ := by
  ext x
  simp only [mem_matrix_preimage_iff, matrix_action_smul, bot_val, Submodule.mem_bot, smul_eq_zero, hc, false_or]

private theorem map_sum_le_1 (s : Finset J) (t : J → Matrix κ ι K) (B : M.Sub ι) {D : M.Sub κ}
    (h : ∀ j ∈ s, B.map (t j) ≤ D) : B.map (∑ j ∈ s, t j) ≤ D := by
  refine Finset.sum_induction _ (fun t => B.map t ≤ D) (fun _ _ h₁ h₂ => ?_) (by simp) h
  exact (map_add_le_sup _ _ _).trans (sup_le h₁ h₂)
end Maps

variable {e e' e'' : ℕ}

def is_unit_of_specialized_block_matrix (A : M.Sub (Fin e)) (e' : ℕ) : M.Sub (Fin e') :=
  ⨆ i : Fin (e' - e + 1), A.map (rectangular_polynomial_matrix (X ^ (i : ℕ)) e e')

variable {A : M.Sub (Fin e)}

theorem witt_lift_of_coordinate_congruence (he : e ≤ e') {B : M.Sub (Fin e')}
    (h : ∀ i, i + e ≤ e' → A.map (rectangular_polynomial_matrix (X ^ i) e e') ≤ B) : is_unit_of_specialized_block_matrix A e' ≤ B :=
  iSup_le fun i => h i (by omega)

theorem map_coefficient_matrix_le_1 {p : K[X]} (hp : p.natDegree + e ≤ e') : A.map (rectangular_polynomial_matrix p e e') ≤ is_unit_of_specialized_block_matrix A e' := by
  have hmul : rectangular_polynomial_matrix p e e' = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i • rectangular_polynomial_matrix (X ^ i) e e' := by
    ext r j
    simp only [rectangular_polynomial_matrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
    rw [Finset.sum_mul, finsetSum_coeff]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, coeff_C_mul]
  rw [hmul]
  refine map_sum_le_1 _ _ _ fun i hi => (map_smul_le _ _ _).trans ?_
  exact le_iSup_of_le (⟨i, by simp at hi; omega⟩ : Fin (e' - e + 1)) le_rfl

theorem bounded_adjoin_representation_generator (A : M.Sub (Fin e)) : is_unit_of_specialized_block_matrix A e = A := by
  refine le_antisymm (witt_lift_of_coordinate_congruence le_rfl fun i hi => ?_) ?_
  · obtain rfl : i = 0 := by omega
    rw [pow_zero, coefficient_matrix_one_diag, int_102.Sub.map_one_1]
  · simpa [coefficient_matrix_one_diag] using map_coefficient_matrix_le_1 (A := A) (p := 1) (e' := e) (by simp)

theorem extend_bottom_eq_bottom (e e' : ℕ) : is_unit_of_specialized_block_matrix (⊥ : M.Sub (Fin e)) e' = ⊥ :=
  bot_unique (iSup_le fun _ => (int_102.Sub.map_bot_1 _).le)

theorem matrix_subspace_mono {A B : M.Sub (Fin e)} (h : A ≤ B) (e' : ℕ) : is_unit_of_specialized_block_matrix A e' ≤ is_unit_of_specialized_block_matrix B e' :=
  iSup_mono fun _ => int_102.Sub.map_monomial_1 _ h

theorem specialized_block_bound_monotone {a : Inv_100 M} (ha : a.divisor_degree_bound) (he : e ≤ e') : is_unit_of_specialized_block_matrix (a e) e' ≤ a e' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le he
  exact witt_lift_of_coordinate_congruence he fun i hi => map_shift_le ha e d i (by omega)

theorem coefficient_matrix_map_le (he : e ≤ e') {q : K[X]} (hq : q.natDegree + e' ≤ e'') :
    (is_unit_of_specialized_block_matrix A e').map (rectangular_polynomial_matrix q e' e'') ≤ is_unit_of_specialized_block_matrix A e'' := by
  rw [is_unit_of_specialized_block_matrix, Fin_101.map_isup]
  refine iSup_le fun i => ?_
  have hi : (X ^ (i : ℕ) : K[X]).natDegree + e ≤ e' := by rw [natDegree_X_pow]; omega
  rw [int_102.Sub.ring_map_comp_compatible, polynomial_coefficient_matrix_mul q hi]
  have := natDegree_mul_le (p := q) (q := X ^ (i : ℕ))
  exact map_coefficient_matrix_le_1 (by omega)

theorem block_specialization_le_iterate (he : e ≤ e') (lie_bracket_eq_zero_of_ne : e' ≤ e'') : is_unit_of_specialized_block_matrix A e'' ≤ is_unit_of_specialized_block_matrix (is_unit_of_specialized_block_matrix A e') e'' := by
  refine witt_lift_of_coordinate_congruence (he.trans lie_bracket_eq_zero_of_ne) fun i hi => ?_
  obtain ⟨i₁, i₂, rfl, h₁, h₂⟩ : ∃ i₁ i₂, i = i₂ + i₁ ∧ i₁ + e ≤ e' ∧ i₂ + e' ≤ e'' :=
    ⟨min i (e' - e), i - min i (e' - e), by omega, by omega, by omega⟩
  have h₁' : (X ^ i₁ : K[X]).natDegree + e ≤ e' := by rwa [natDegree_X_pow]
  have h₂' : (X ^ i₂ : K[X]).natDegree + e' ≤ e'' := by rwa [natDegree_X_pow]
  rw [pow_add, ← polynomial_coefficient_matrix_mul _ h₁', ← int_102.Sub.ring_map_comp_compatible]
  exact (int_102.Sub.map_monomial_1 _ (map_coefficient_matrix_le_1 h₁')).trans (map_coefficient_matrix_le_1 h₂')

theorem map_block_binary_monomial {p : K × K} (hp : p ≠ 0) (he : e ≤ e') : (is_unit_of_specialized_block_matrix A e').map (binary_monomial_row p e') = A.map (binary_monomial_row p e) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le he
  have exists_weighted_homogeneous_monic_relation : ∀ i ≤ d, (X ^ i : K[X]).natDegree ≤ d := fun i hi => by rwa [natDegree_X_pow]
  refine le_antisymm ?_ ?_
  · rw [is_unit_of_specialized_block_matrix, Fin_101.map_isup]
    refine iSup_le fun i => ?_
    rw [int_102.Sub.ring_map_comp_compatible, monomial_row_mul_coefficient_matrix p (exists_weighted_homogeneous_monic_relation i (by omega)) rfl]
    exact map_smul_le _ _ _
  · obtain ⟨j, hj, eva_108⟩ := derivation_minor_bound_1 hp d
    rw [← cone_map_equivariant eva_108, ← monomial_row_mul_coefficient_matrix p (exists_weighted_homogeneous_monic_relation j hj) rfl, ← int_102.Sub.ring_map_comp_compatible]
    exact int_102.Sub.map_monomial_1 _ (map_coefficient_matrix_le_1 (by rw [natDegree_X_pow]; omega))

section Pair
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem block_succ_le_row_images (j : ℕ) : is_unit_of_specialized_block_matrix A (e + j + 1) ≤
    (is_unit_of_specialized_block_matrix A (e + j)).map (linear_form_mul_matrix (g 0 0) (g 0 1) (e + j)) ⊔ A.map (rectangular_polynomial_matrix (matrix_row_polynomial g 1 ^ (j + 1)) e (e + j + 1)) := by
  refine witt_lift_of_coordinate_congruence (by omega) fun i hi => ?_
  obtain ⟨u, c, hu, h_loc_15161⟩ := exists_homogeneous_division_remainder hg (n := j) (p := X ^ i) (by rw [natDegree_X_pow]; omega)
  rw [h_loc_15161, coefficient_matrix_add, coefficient_matrix_const_mul]
  refine (map_add_le_sup _ _ _).trans (sup_le_sup ?_ (map_smul_le _ _ _))
  have hu' : u.natDegree + e ≤ e + j := by omega
  rw [← polynomial_coefficient_matrix_mul _ hu' (e + j + 1), ← int_102.Sub.ring_map_comp_compatible, affine_matrix_eq_coeff_matrix]
  exact int_102.Sub.map_monomial_1 _ (map_coefficient_matrix_le_1 hu')

theorem comap_le_linear_form_image (n : ℕ) :
    exi_108 (rectangular_polynomial_matrix (matrix_row_polynomial g 1 ^ n) (e + 1) (e + n + 1)) ((⊤ : M.Sub _).map (linear_form_mul_matrix (g 0 0) (g 0 1) (e + n))) ≤
      (⊤ : M.Sub _).map (linear_form_mul_matrix (g 0 0) (g 0 1) e) := by
  have hz : ((-g 0 1, g 0 0) : K × K) ≠ 0 := by
    intro h
    simp_all [Prod.ext_iff, Matrix.det_fin_two]
  have hr : ∀ k, (⊤ : M.Sub (Fin k)).map (linear_form_mul_matrix (g 0 0) (g 0 1) k) = exi_108 (binary_monomial_row (-g 0 1, g 0 0) (k + 1)) ⊥ := by
    intro k
    rw [binary_monomial_bound_of_ne_zero hz]
    simp
  have wed_100 : PolynomialMatrices_1.val (-g 0 1, g 0 0) n (matrix_row_polynomial g 1 ^ n) = g.det ^ n := by
    rw [PolynomialMatrices_1.val_row_polynomial_pow, Matrix.det_fin_two]; dsimp only; ring
  rw [hr, hr, matrix_pullback_comp, monomial_row_mul_coefficient_matrix _ (PolynomialMatrices_1.nat_degree_row_pow_le g 1 n) (by omega), wed_100,
    matrix_map_bot_smul (pow_ne_zero n hg)]

private theorem exists_linear_form_action_lift {k n : ℕ} (hk : k = e + n) {f : Fin (e + 1) → M.W} {f₁ : Fin k → M.W}
    (h : arithmeticAction_1 M.W (rectangular_polynomial_matrix (matrix_row_polynomial g 1 ^ n) (e + 1) (k + 1)) f = arithmeticAction_1 M.W (linear_form_mul_matrix (g 0 0) (g 0 1) k) f₁) :
    ∃ f₂, arithmeticAction_1 M.W (linear_form_mul_matrix (g 0 0) (g 0 1) e) f₂ = f := by
  subst hk
  obtain ⟨f₂, -, hf₂⟩ := comap_le_linear_form_image hg n ⟨f₁, trivial, h.symm⟩
  exact ⟨f₂, hf₂⟩

theorem block_le_linear_form_image {a : Inv_100 M} (ha : a.divisor_degree_bound) (sat : PolynomialComapCompatibility a (matrix_row_polynomial g 1) 1) (e j : ℕ) :
    is_unit_of_specialized_block_matrix (a e) (e + j + 1) ⊓ (a (e + j)).map (linear_form_mul_matrix (g 0 0) (g 0 1) (e + j)) ≤
      (is_unit_of_specialized_block_matrix (a e) (e + j)).map (linear_form_mul_matrix (g 0 0) (g 0 1) (e + j)) := by
  refine (inf_le_inf_right _ (block_succ_le_row_images hg (A := a e) j)).trans ?_
  rw [sup_inf_assoc_of_le _ (int_102.Sub.map_monomial_1 _ (specialized_block_bound_monotone ha (Nat.le_add_right e j)))]
  refine sup_le le_rfl ?_
  rintro _ ⟨⟨f, -, rfl⟩, f₁, hmem, hy⟩
  refine ⟨f₁, ?_, hy⟩
  have hl : ((g 0 0, g 0 1) : K × K) ≠ 0 := by
    intro h
    simp_all [Prod.ext_iff, Matrix.det_fin_two]
  have inj : ∀ {k : ℕ}, Function.Injective (arithmeticAction_1 M.W (linear_form_mul_matrix (g 0 0) (g 0 1) k)) := by
    intro k x y h
    have hm : x - y ∈ (exi_108 (linear_form_mul_matrix (g 0 0) (g 0 1) k) (⊥ : M.Sub _)).1 := by
      rw [mem_matrix_preimage_iff, map_sub, h, sub_self]; exact zero_mem _
    rwa [MatrixPolynomials.linear_form_preimage_bot hl, bot_val, Submodule.mem_bot, sub_eq_zero] at hm
  cases e with
  | zero =>
    obtain rfl : f₁ = 0 := inj (by rw [hy, Subsingleton.elim f 0, map_zero, map_zero])
    exact zero_mem _
  | succ e₀ =>
    obtain ⟨f₂, rfl⟩ := exists_linear_form_action_lift hg (e := e₀) (k := e₀ + 1 + j) (n := j + 1) (by omega) hy.symm
    have h1 : (C (g 0 0) * X + C (g 0 1)).natDegree + e₀ ≤ e₀ + 1 := by
      have := nat_degree_linear_factor_le_one (g 0 0) (g 0 1); omega
    have h2 : (matrix_row_polynomial g 1 ^ (j + 1)).natDegree + e₀ ≤ e₀ + 1 + j := by
      have := PolynomialMatrices_1.nat_degree_row_pow_le g 1 (j + 1); omega
    have h3 : (matrix_row_polynomial g 1).natDegree + e₀ ≤ e₀ + 1 := by
      have := PolynomialMatrices_1.matrix_row_nat_degree_le_one g 1; omega
    have h4 : (matrix_row_polynomial g 1 ^ j).natDegree + (e₀ + 1) ≤ e₀ + 1 + j := by
      have := PolynomialMatrices_1.nat_degree_row_pow_le g 1 j; omega
    have h_loc_21243 : rectangular_polynomial_matrix (matrix_row_polynomial g 1 ^ (j + 1)) (e₀ + 1) (e₀ + 1 + j + 1) * linear_form_mul_matrix (g 0 0) (g 0 1) e₀ =
        linear_form_mul_matrix (g 0 0) (g 0 1) (e₀ + 1 + j) * rectangular_polynomial_matrix (matrix_row_polynomial g 1 ^ (j + 1)) e₀ (e₀ + 1 + j) := by
      rw [affine_matrix_eq_coeff_matrix, affine_matrix_eq_coeff_matrix, polynomial_coefficient_matrix_mul _ h1, polynomial_coefficient_matrix_mul _ h2, mul_comm (matrix_row_polynomial g 1 ^ (j + 1))]
    have hf₁ : f₁ = arithmeticAction_1 M.W (rectangular_polynomial_matrix (matrix_row_polynomial g 1 ^ j) (e₀ + 1) (e₀ + 1 + j))
        (arithmeticAction_1 M.W (rectangular_polynomial_matrix (matrix_row_polynomial g 1) e₀ (e₀ + 1)) f₂) := by
      rw [matrix_action_comp_1, polynomial_coefficient_matrix_mul _ h3, ← pow_succ]
      exact inj (by rw [hy, matrix_action_comp_1, matrix_action_comp_1, h_loc_21243])
    rw [hf₁] at hmem ⊢
    have h_loc_11548 : arithmeticAction_1 M.W (rectangular_polynomial_matrix (matrix_row_polynomial g 1) e₀ (e₀ + 1)) f₂ ∈ (a (e₀ + 1)).1 := by
      rwa [← (sat.pow j).comap_eq (e₀ + 1) (e₀ + 1 + j) rfl]
    exact map_coefficient_matrix_le_1 (A := a (e₀ + 1)) h4 ⟨_, h_loc_11548, rfl⟩
end Pair

end PolynomialMatrices_2
end weighted_atlas_transform
end Ari_102
