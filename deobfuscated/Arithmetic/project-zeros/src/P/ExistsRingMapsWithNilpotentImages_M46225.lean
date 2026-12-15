module
public import P.RationalAdjointSpan_M30052
public import P.SubspaceBoundOfTrivialKernel_M29584
public import P.IsTranscendenceBasisSumElim_M56262

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace Ari_102.weighted_atlas_transform
namespace ProjectiveResidueMatrices
open int_102.Sub Fin_101
variable {K : Type} [Field K] {M : Fin_101.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem arithmetic_action_mem_constant_family (t : Matrix κ ι K) {S : M.Sub Unit} {x : ι → M.W} (hx : x ∈ (deriv_eq_sum_of_weighted_sum fun _ : ι => S).1) :
    arithmeticAction_1 M.W t x ∈ (deriv_eq_sum_of_weighted_sum fun _ : κ => S).1 := by
  refine (mem_coordinate_product_iff _ _).2 fun j => ?_
  rw [show (fun _ : Unit => arithmeticAction_1 M.W t x j) = ∑ i, t j i • fun _ : Unit => x i by
    funext; simp [binary_map_apply_eq_sum, Finset.sum_apply]]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ((mem_coordinate_product_iff _ _).1 hx i)

theorem mem_constant_family_domain [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) {S : M.Sub Unit} {x : ι → M.W}
    (hx : arithmeticAction_1 M.W t x ∈ (deriv_eq_sum_of_weighted_sum fun _ : ι => S).1) : x ∈ (deriv_eq_sum_of_weighted_sum fun _ : ι => S).1 := by
  have h := arithmetic_action_mem_constant_family t⁻¹ hx
  rwa [matrix_action_comp_1, Matrix.nonsing_inv_mul t (isUnit_iff_ne_zero.2 ht), one_matrix_action] at h

theorem map_size_le (t : Matrix κ ι K) (A : M.Sub ι) : eta_100 (M := M) (A.map t) ≤ eta_100 A := by
  linarith [weight_eq_map_add_inf_ker t A, subspace_measure_nonneg_1 (A ⊓ int_102.Sub.exi_108 t ⊥)]

theorem measure_le_transformed_measure (t : Matrix κ ι K) {A : M.Sub ι} {B Z : M.Sub κ} (h : A.map t ≤ B ⊔ Z) :
    eta_100 A ≤ eta_100 (M := M) (A ⊓ Z.exi_108 t) + eta_100 B := by
  have h₂ := weight_eq_map_add_inf_ker t (A ⊓ Z.exi_108 t)
  rw [int_102.Sub.map_inf_comap, inf_assoc, inf_eq_right.2 (int_102.Sub.monotone_setoid_comap t bot_le)] at h₂
  linarith [weight_eq_map_add_inf_ker t A, weight_sup_add_weight_inf (A.map t) Z, weight_sup_add_weight_inf B Z, subspace_measure_nonneg_1 (B ⊓ Z),
    ratio_multiplier_mono (sup_le h le_sup_right : A.map t ⊔ Z ≤ B ⊔ Z)]

theorem generation_bound_mono {g g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {c : K} (h : g 0 = c • g' 0)
    {A : ℕ → M.Sub Unit} (hA : Monotone A) (e : ℕ) : NumberFieldGenerationBounds.exists_unimodular_of_eval_independent g A e ≤ NumberFieldGenerationBounds.exists_unimodular_of_eval_independent g' A e := by
  have hl : matrix_row_polynomial g 0 = C c * matrix_row_polynomial g' 0 := by
    simp only [matrix_row_polynomial, congrFun h 0, congrFun h 1, Pi.smul_apply, smul_eq_mul, C_mul]; ring
  have hm := NumberFieldGenerationBounds.polynomial_matrix_degree_bound_3 g hg' (A := A) (A' := A) LinearMap.id (e := e) (e' := e) id
    (fun i r hir => hA hir) fun i hi => ⟨C c ^ i * matrix_row_polynomial g 1 ^ (e - 1 - i), NumberFieldGenerationBounds.degree_lt_of_nat_degree_lt_1 ?_, ?_⟩
  · rwa [NumberFieldGenerationBounds.truncated_matrix_id, int_102.Sub.map_one_1] at hm
  · refine (natDegree_mul_le.trans ?_).trans_lt (show e - 1 - i < e - id i by simp; omega)
    rw [← C_pow, natDegree_C, zero_add]
    exact NumberFieldGenerationBounds.nat_degree_row_pow_le g 1 _
  · rw [LinearMap.id_apply, NumberFieldGenerationBounds.is_transcendence_basis_sum_elim, hl, mul_pow, id]; ring

theorem invariant_family_rank_sum {a : Inv_100 M} {p : K × K} (hp : p ≠ 0)
    (h : ∀ e, (a (e + 1)).exi_108 (linear_form_mul_matrix p.2 (-p.1) e) ≤ a e) (e : ℕ) :
    eta_100 (a e) ≤ ∑ r ∈ Finset.range e, eta_100 (M := M) ((a (r + 1)).map (binary_monomial_row p (r + 1))) := by
  induction e with
  | zero => simp [show a 0 = ⊥ from Subtype.ext Submodule.eq_bot_of_subsingleton, bottom_weight_eq_zero]
  | succ e ih =>
    have hk : a (e + 1) ⊓ exi_108 (binary_monomial_row p (e + 1)) ⊥ =
        (exi_108 (linear_form_mul_matrix p.2 (-p.1) e) (a (e + 1))).map (linear_form_mul_matrix p.2 (-p.1) e) := by
      rw [binary_monomial_bound_of_ne_zero hp, inf_comm, ← int_102.Sub.map_inf_comap, top_inf_eq]
    have h₁ := weight_eq_map_add_inf_ker (binary_monomial_row p (e + 1)) (a (e + 1))
    rw [hk] at h₁
    rw [Finset.sum_range_succ]
    linarith [map_size_le (linear_form_mul_matrix p.2 (-p.1) e) (exi_108 (linear_form_mul_matrix p.2 (-p.1) e) (a (e + 1))),
      ratio_multiplier_mono (h e)]

theorem monomial_row_mul_coefficient_matrix (s : K) {q : K[X]} {e e' : ℕ} (h : e + q.natDegree ≤ e') :
    binary_monomial_row (s, 1) e' * rectangular_polynomial_matrix q e e' = q.eval s • binary_monomial_row (s, 1) e := by
  ext u i
  have hd : (q * X ^ (i : ℕ)).natDegree < e' :=
    (natDegree_mul_le.trans (by rw [natDegree_X_pow])).trans_lt (by omega)
  have hs : ∑ r : Fin e', s ^ (r : ℕ) * (q * X ^ (i : ℕ)).coeff r = (q * X ^ (i : ℕ)).eval s := by
    simp [eval_eq_sum_range' hd, ← Fin.sum_univ_eq_sum_range, mul_comm]
  simp only [Matrix.mul_apply, binary_monomial_row, rectangular_polynomial_matrix, one_pow, mul_one, Matrix.smul_apply, smul_eq_mul]
  rw [hs, eval_mul, eval_pow, eval_X]

variable {k : ℕ} (D : Data_1 M k)

def indexed_matrix_polynomial (i : ℕ) : K[X] := ∏ v, matrix_row_polynomial (D.g v) 0 ^ i

theorem nat_degree_row_product_le (s : Finset (Fin k)) (i : ℕ) : (∏ v ∈ s, matrix_row_polynomial (D.g v) 0 ^ i).natDegree ≤ s.card * i := by
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  simpa using Finset.sum_le_card_nsmul _ _ _ fun v _ => NumberFieldGenerationBounds.nat_degree_row_pow_le (D.g v) 0 i

theorem nat_degree_le_mul (i : ℕ) : (indexed_matrix_polynomial D i).natDegree ≤ k * i := by
  simpa [indexed_matrix_polynomial] using nat_degree_row_product_le D Finset.univ i

def exists_ring_maps_with_nilpotent_images (S : M.Sub Unit) (i : ℕ) : Inv_100 M := fun e =>
  (D.map_111 (k * i + e) ⊓ deriv_eq_sum_of_weighted_sum fun _ => S).exi_108 (rectangular_polynomial_matrix (indexed_matrix_polynomial D i) e (k * i + e))

theorem mem_valuation_refinement {S : M.Sub Unit} {i e : ℕ} {x : Fin e → M.W} (hS : x ∈ (deriv_eq_sum_of_weighted_sum fun _ => S).1)
    (hx : ∀ v, x ∈ (NumberFieldGenerationBounds.exists_unimodular_of_eval_independent (D.g v) (fun r => (D.z v).step (D.R v - (i + r : ℕ))) e).1) : x ∈ (exists_ring_maps_with_nilpotent_images D S i e).1 := by
  refine Submodule.mem_inf.2 ⟨?_, arithmetic_action_mem_constant_family _ hS⟩
  rw [Data_1.map_111, ← Finset.inf_univ_eq_iInf, int_102.Sub.finset_inf_val, Finset.inf_univ_eq_iInf,
    Submodule.mem_iInf]
  intro v
  have hle := NumberFieldGenerationBounds.polynomial_matrix_degree_bound_3 (D.g v) (D.det v)
    (A := fun r => (D.z v).step (D.R v - (i + r : ℕ)))
    (A' := fun j : ℕ => (D.z v).step (D.R v - j))
    (LinearMap.mulLeft K (indexed_matrix_polynomial D i)) (e := e) (e' := k * i + e) (fun r => i + r)
    (fun r j hj => (D.z v).anti (by gcongr))
    fun r hr => ⟨(∏ w ∈ Finset.univ.erase v, matrix_row_polynomial (D.g w) 0 ^ i) * matrix_row_polynomial (D.g v) 1 ^ (e - 1 - r),
      NumberFieldGenerationBounds.degree_lt_of_nat_degree_lt_1 ?_, ?_⟩
  · exact hle ⟨x, hx v, rfl⟩
  · refine (natDegree_mul_le.trans (add_le_add (nat_degree_row_product_le D _ i)
      (NumberFieldGenerationBounds.nat_degree_row_pow_le (D.g v) 1 _))).trans_lt ?_
    have := Nat.le_mul_of_pos_left i v.pos
    simp [Nat.sub_one_mul]
    omega
  · rw [LinearMap.mulLeft_apply, indexed_matrix_polynomial, ← Finset.mul_prod_erase _ _ (Finset.mem_univ v), NumberFieldGenerationBounds.is_transcendence_basis_sum_elim,
      pow_add]; ring

private theorem coefficient_matrix_mul {u v : K[X]} {e e' : ℕ} (e'' : ℕ) (h : e + u.natDegree ≤ e') :
    rectangular_polynomial_matrix v e' e'' * rectangular_polynomial_matrix u e e' = rectangular_polynomial_matrix (v * u) e e'' := by
  rw [NumberFieldGenerationBounds.coefficient_matrix_eq_mul_left, NumberFieldGenerationBounds.coefficient_matrix_eq_mul_left, NumberFieldGenerationBounds.coefficient_matrix_eq_mul_left,
    NumberFieldGenerationBounds.truncated_matrix_mul _ _ _ fun i hi => NumberFieldGenerationBounds.degree_mul_lt le_rfl (NumberFieldGenerationBounds.degree_x_pow_lt hi) h, LinearMap.mulLeft_mul]

variable [Infinite K]

theorem exists_between_not_mem : ∃ s : K, ∀ v, (matrix_row_polynomial (D.g v) 0).eval s ≠ 0 := by
  have eva_108 : ∏ v, matrix_row_polynomial (D.g v) 0 ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ wed_100 => D.det v (by
    have h₀ := congrArg (coeff · 0) wed_100
    have h₁ := congrArg (coeff · 1) wed_100
    simp [matrix_row_polynomial] at h₀ h₁
    simp [Matrix.det_fin_two, h₀, h₁])
  by_contra! h
  exact eva_108 (Polynomial.funext fun s => by simpa [eval_prod, Finset.prod_eq_zero_iff] using h s)

theorem refinement_measure_le_sum (S : M.Sub Unit) (i : ℕ) {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    eta_100 (exists_ring_maps_with_nilpotent_images D S i e) ≤ ∑ r ∈ Finset.range e, eta_100 (M := M) (S ⊓ (D.exi_107.exi_113 p).step (D.arithmetic_compatibility_of_three_comparisons - (k * i + r : ℕ))) := by
  obtain ⟨s, hs⟩ := exists_between_not_mem D
  have hq : ((s, 1) : K × K) ≠ 0 := by simp
  have hP : (indexed_matrix_polynomial D i).eval s ≠ 0 := by simp [indexed_matrix_polynomial, eval_prod, Finset.prod_eq_zero_iff, pow_eq_zero_iff', hs]
  have hoff : D.uniform_polynomial_criterion (-s, -1) := ⟨by simp,
    fun v wed_100 => hs v (by
      simp only [Data_1.polynomial_expression_bound_map_of_monomials] at wed_100
      simp [matrix_row_polynomial]
      linear_combination -wed_100)⟩
  have h_exists_135 : ∀ e, (exists_ring_maps_with_nilpotent_images D S i (e + 1)).exi_108 (linear_form_mul_matrix 1 (-s) e) ≤ exists_ring_maps_with_nilpotent_images D S i e := fun e => by
    have hc : rectangular_polynomial_matrix (indexed_matrix_polynomial D i) (e + 1) (k * i + e + 1) * linear_form_mul_matrix 1 (-s) e =
        linear_form_mul_matrix 1 (-s) (k * i + e) * rectangular_polynomial_matrix (indexed_matrix_polynomial D i) e (k * i + e) := by
      rw [affine_matrix_eq_coeff_matrix, affine_matrix_eq_coeff_matrix,
        coefficient_matrix_mul _ (by linarith [natDegree_linear_le (a := (1 : K)) (b := -s)]),
        coefficient_matrix_mul _ (by linarith [nat_degree_le_mul D i]), mul_comm (indexed_matrix_polynomial D i)]
    rw [exists_ring_maps_with_nilpotent_images, exists_ring_maps_with_nilpotent_images, ← add_assoc, int_102.Sub.matrix_pullback_comp, hc, ← int_102.Sub.matrix_pullback_comp, int_102.Sub.comap_inf_1,
      D.pullback_degree_filtration_eq hoff,
      Inv_100.saturated_constant_sum S 1 (-s) (k * i + e) fun h => one_ne_zero (congrArg Prod.fst h)]
  refine (invariant_family_rank_sum hq h_exists_135 e).trans (Finset.sum_le_sum fun r _ => ?_)
  set n := k * i + (r + 1) with hn
  set b : SaturatedSiegelFamilyData M := (D.model_at_level n).log_quadratic_bound (SaturatedSiegelFamilyData.const S)
  have com_102 : (exists_ring_maps_with_nilpotent_images D S i (r + 1)).map (binary_monomial_row (s, 1) (r + 1)) ≤ b.exi_113 (s, 1) := by
    refine le_trans ?_ (le_iSup (fun e => (b.b e).map (binary_monomial_row (s, 1) e)) n)
    rintro _ ⟨f, hf, rfl⟩
    rw [← inv_smul_smul₀ hP (arithmeticAction_1 M.W (binary_monomial_row (s, 1) (r + 1)) f), ← matrix_action_smul,
      ← monomial_row_mul_coefficient_matrix s (by linarith [nat_degree_le_mul D i] : r + 1 + _ ≤ n), ← matrix_action_comp_1]
    exact Submodule.smul_mem _ _ ⟨_, (inf_le_inf_right _ (D.degree_piece_le_of_le le_rfl) : D.map_111 n ⊓ _ ≤ _) hf, rfl⟩
  have hlo_133 : b.exi_113 p ≤ S ⊓ (D.exi_107.exi_113 p).step (D.arithmetic_compatibility_of_three_comparisons - (k * i + r : ℕ)) := by
    have hidx : D.exists_common_coordinate_indexing ((D.arithmetic_compatibility_of_three_comparisons : ℝ) - ((k * i + r : ℕ) : ℝ)) = n := by
      rw [Data_1.exists_common_coordinate_indexing, Int.ceil_sub_natCast, Int.ceil_natCast]
      omega
    rw [D.binary_monomial_pushforward, hidx, inf_comm]
    exact le_inf (SaturatedSiegelFamilyData.fiber_bound_mono (SaturatedSiegelFamilyData.le_iff_pointwise.2 fun _ => inf_le_left) p)
      ((SaturatedSiegelFamilyData.fiber_bound_mono (SaturatedSiegelFamilyData.le_iff_pointwise.2 fun _ => inf_le_right) p).trans (SaturatedSiegelFamilyData.const_fiber S p).le)
  calc _ ≤ eta_100 (b.exi_113 (s, 1)) := ratio_multiplier_mono com_102
    _ = eta_100 (b.exi_113 p) := by rw [SaturatedSiegelFamilyData.fiber_rank_eq b hq, SaturatedSiegelFamilyData.fiber_rank_eq b hp]
    _ ≤ _ := ratio_multiplier_mono hlo_133

end ProjectiveResidueMatrices
end Ari_102.weighted_atlas_transform
