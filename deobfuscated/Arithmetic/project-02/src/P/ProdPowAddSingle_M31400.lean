module
public import P.WeierstrassLevelStructure_M98458
public import P.EncardGeOfShortVector_M56525
public import P.AdjoinTermMemValuationAlgebra_M41897
public import P.ExistsBoundedQuotientRemainder_M46104

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {s : WeightedBasisData} {φ k : Type} [Field k] [IsAlgClosed k]

def PivotLineSystem.polynomial_index_exponent (c : PivotLineSystem s φ) (p : ℕ) (f : φ) (l : Fin (two_mul_sub_one_mul_pred s.σ.g 4)) {m : ℕ}
    (τ : Fin m → Fin (two_mul_sub_one_mul_pred s.σ.g 4)) (i : chart_finite_index s.σ.g) : dimension_indexed_polynomial_indices s.σ.g → ℕ :=
  ∑ n, Pi.single (s.weighted_basis_entry (τ n)) 1 + Pi.single (.inl i) 1 + Pi.single (.inr true) (p - 1) +
    fun j => p * c.exists_polynomial_gl_curve_of_nilpotent f l j

theorem PivotLineSystem.weighted_degree_upper_bound (c : PivotLineSystem s φ) (p : ℕ) (f : φ) (l : Fin (two_mul_sub_one_mul_pred s.σ.g 4)) {m : ℕ}
    (τ : Fin m → Fin (two_mul_sub_one_mul_pred s.σ.g 4)) (i : chart_finite_index s.σ.g) :
    ∑ j, c.polynomial_index_exponent p f l τ i j ≤ m + 1 + p + p * (Fintype.card (dimension_indexed_polynomial_indices s.σ.g) * s.scaled_genus_degree_succ) := by
  have h_loc_6107 : ∀ (a : dimension_indexed_polynomial_indices s.σ.g) (v : ℕ), ∑ j, (Pi.single a v : dimension_indexed_polynomial_indices s.σ.g → ℕ) j = v :=
    fun a v => by simp [Pi.single_apply]
  have h_inj_131 : ∑ j, p * (c.exists_polynomial_gl_curve_of_nilpotent f l j : ℕ) ≤ p * (Fintype.card (dimension_indexed_polynomial_indices s.σ.g) * s.scaled_genus_degree_succ) := by
    rw [← Finset.mul_sum]
    refine Nat.mul_le_mul_left _ ((Finset.sum_le_sum fun j _ => (c.exists_polynomial_gl_curve_of_nilpotent f l j).isLt.le).trans ?_)
    simp
  simp only [PivotLineSystem.polynomial_index_exponent, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_apply]
  rw [Finset.sum_comm]
  simp only [h_loc_6107, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have : p - 1 ≤ p := Nat.sub_le p 1
  linarith

private theorem prod_pow_add_single_1 {ι M : Type} [Fintype ι] [DecidableEq ι] [CommMonoid M] (u : ι → M) (a : ι)
    (n : ℕ) : ∏ j, u j ^ (Pi.single a n : ι → ℕ) j = u a ^ n := by
  simp [Pi.single_apply, pow_ite]

omit [IsAlgClosed k] in
private theorem trace_smul_eq_aeval_smul {K : Type} [Field K] [Algebra k K] {T w : K} {Q : k[X]}
    (hQ : Algebra.trace k⟮T⟯ K w = aeval (AdjoinSimple.gen k T) Q) (a : k) :
    Algebra.trace k⟮T⟯ K (algebraMap k K a * w) = aeval (AdjoinSimple.gen k T) (a • Q) := by
  rw [← Algebra.smul_def, LinearMap.map_smul_of_tower, hQ, map_smul]

namespace WeightedThetaTable

variable (t : WeightedThetaTable s φ k) (c : PivotLineSystem s φ) (C : WeierstrassLevelStructure t.base.core)

abbrev indexed_field_coordinate (a : Fin (two_mul_sub_one_mul_pred s.σ.g 4)) : C.K :=
  t.base.polynomial_coordinate C ⟨ValuationUnitChart.exists_admissible_scale_index s.σ.g s.σ.two_le, a⟩

def valuation_evaluation (f : φ) : PadicComplexValuation k C.K → C.K :=
  ∑ l, (t.base.size_le_2 * t.base.computable_inv ^ (8 * c.ε f) * t.M f l) •
    local_parameter_term k C.ξ 4 (t.base.normalized_coordinate_value C (c.line f l))
      (t.base.frame_pole_value C (c.line f l) ^ 4 *
        ∏ j, t.base.transformed_coordinate_bound C (t.classes.scale f) (c.line f l) j ^ (c.exists_polynomial_gl_curve_of_nilpotent f l j : ℕ)) (c.index f l)

variable {t c} (h : t.IsNormalizedClassScaling c)
include h

omit [IsAlgClosed k] in
private theorem IsNormalizedClassScaling.base_inverse_ne_zero : t.base.computable_inv ≠ 0 :=
  right_ne_zero_of_mul_eq_one h.base.mul_inverse

omit [IsAlgClosed k] in
private theorem IsNormalizedClassScaling.pow_mul_inverse_pow (n : ℕ) : t.base.q ^ n * t.base.computable_inv ^ n = 1 := by
  rw [← mul_pow, h.base.mul_inverse, one_pow]

omit [IsAlgClosed k] in
private theorem IsNormalizedClassScaling.scale_weighted_basis_ne_zero (f : φ) (a : Fin (two_mul_sub_one_mul_pred s.σ.g 4)) :
    t.classes.scale f (s.weighted_basis_entry a) ≠ 0 := fun h0 =>
  pow_ne_zero (8 * c.ε f) h.base_inverse_ne_zero (by rw [← h.theta_mul_scale f a, h0, mul_zero])

private theorem IsNormalizedClassScaling.line_transformed_coordinate_product (f : φ) (l a : Fin (two_mul_sub_one_mul_pred s.σ.g 4)) :
    valuation_scalar_value k C.ξ (t.indexed_field_coordinate C a • local_parameter_term k C.ξ 4 (t.base.normalized_coordinate_value C (c.line f l))
      (t.base.frame_pole_value C (c.line f l) ^ 4 *
        ∏ j, t.base.transformed_coordinate_bound C (t.classes.scale f) (c.line f l) j ^ (c.exists_polynomial_gl_curve_of_nilpotent f l j : ℕ)) (c.index f l)) =
      (t.classes.scale f (s.weighted_basis_entry a))⁻¹ *
        ((t.classes.table f (c.line f l)).τ (c.exists_smooth_cutoff_ball f l a)).coeff (c.index f l) := by
  set η := c.line f l
  set sc := t.classes.scale f
  set u := t.base.transformed_coordinate_bound C sc η
  set T := t.base.normalized_coordinate_value C η
  set μ := t.base.frame_pole_value C η
  have hx := t.base.valuation_condition_of_reconstruction C
  have hT : valuation_tuple_condition k T := h.base.normalized_coordinate_valuation_condition C η
  have hD : rat_func_derivation k C.ξ T ≠ 0 := (parameter_iff_derivation_ne_zero hx).1 hT
  have aev_102 := h.scale_weighted_basis_ne_zero f a
  have hu : u (s.weighted_basis_entry a) * rat_func_derivation k C.ξ T ^ 4 =
      algebraMap k C.K (sc (s.weighted_basis_entry a)) * t.indexed_field_coordinate C a * μ ^ 4 :=
    h.base.transformed_coordinate_inl_mul_den C sc η _
  have hH : Algebra.trace k⟮T⟯ C.K (∏ j, u j ^ (c.exists_smooth_cutoff_ball f l a j : ℕ)) =
      aeval (AdjoinSimple.gen k T) ((t.classes.table f η).τ (c.exists_smooth_cutoff_ball f l a)) :=
    (h.base.local_trace_normalized_coordinates C (h.classes f η (c.shifted_point_mem_ball f l))).trace (c.exists_smooth_cutoff_ball f l a)
  have height_bound_prod : ∏ j, u j ^ (c.exists_smooth_cutoff_ball f l a j : ℕ) = u (s.weighted_basis_entry a) * ∏ j, u j ^ (c.exists_polynomial_gl_curve_of_nilpotent f l j : ℕ) := by
    simp_rw [c.map_compatibility_1, pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero, Finset.prod_ite_eq',
      Finset.mem_univ, ite_true, mul_comm]
  have he : t.indexed_field_coordinate C a / rat_func_derivation k C.ξ T ^ 4 * (μ ^ 4 * ∏ j, u j ^ (c.exists_polynomial_gl_curve_of_nilpotent f l j : ℕ)) =
      algebraMap k C.K (sc (s.weighted_basis_entry a))⁻¹ * ∏ j, u j ^ (c.exists_smooth_cutoff_ball f l a j : ℕ) := by
    rw [height_bound_prod, map_inv₀]
    have h_ne_zero_706 : algebraMap k C.K (sc (s.weighted_basis_entry a)) ≠ 0 := (_root_.map_ne_zero _).2 aev_102
    field_simp
    linear_combination (-(∏ j, u j ^ (c.exists_polynomial_gl_curve_of_nilpotent f l j : ℕ))) * hu
  rw [valuation_scalar_trace_coefficient hx hT (h' := t.indexed_field_coordinate C a / rat_func_derivation k C.ξ T ^ 4)
    (div_mul_cancel₀ _ (pow_ne_zero _ hD)).symm (by rw [he]; exact trace_smul_eq_aeval_smul hH _),
    coeff_smul, smul_eq_mul]

theorem IsNormalizedClassScaling.pivot_polynomial_relation (f : φ) :
    local_value_condition_1 k C.ξ (t.indexed_field_coordinate C) (fun a => if a = c.pivot then 1 else 0) (t.valuation_evaluation c C f) := by
  have hx := t.base.valuation_condition_of_reconstruction C
  refine ⟨Submodule.sum_mem _ fun l _ => smul_mem_valuation_algebra (adjoin_term_mem_valuation_algebra _ _ _ _ _) _, fun a => ?_⟩
  rw [WeightedThetaTable.valuation_evaluation, valuation_scalar_sum hx (fun l => adjoin_term_mem_valuation_algebra _ _ _ _ _)]
  simp_rw [h.line_transformed_coordinate_product C f]
  have aev_102 := h.scale_weighted_basis_ne_zero f a
  have e : ∀ l, t.base.size_le_2 * t.base.computable_inv ^ (8 * c.ε f) * t.M f l *
      ((t.classes.scale f (s.weighted_basis_entry a))⁻¹ *
        ((t.classes.table f (c.line f l)).τ (c.exists_smooth_cutoff_ball f l a)).coeff (c.index f l)) =
      t.base.size_le_2 * t.base.computable_inv ^ (8 * c.ε f) * (t.classes.scale f (s.weighted_basis_entry a))⁻¹ *
        (t.M f l * ((t.classes.table f (c.line f l)).τ (c.exists_smooth_cutoff_ball f l a)).coeff (c.index f l)) := fun l => by ring
  simp_rw [e]
  rw [← Finset.mul_sum, h.dual f a]
  split_ifs
  · calc _ = (t.base.U * t.base.size_le_2) * (t.base.q ^ (8 * c.ε f) * t.base.computable_inv ^ (8 * c.ε f)) *
          (t.classes.scale f (s.weighted_basis_entry a) * (t.classes.scale f (s.weighted_basis_entry a))⁻¹) := by ring
      _ = 1 := by rw [h.base.mul_inverse_eq_one, h.pow_mul_inverse_pow, mul_inv_cancel₀ aev_102, one_mul, one_mul]
  · rw [mul_zero]

private theorem IsNormalizedClassScaling.frame_index_trace_identity {p : ℕ} [Fact p.Prime] [CharP k p] (f : φ)
    (l : Fin (two_mul_sub_one_mul_pred s.σ.g 4)) {m : ℕ} (τ : Fin m → Fin (two_mul_sub_one_mul_pred s.σ.g 4)) (i : chart_finite_index s.σ.g)
    (hi : 6 ≤ i.1.1) (hi' : i.1.1 ≤ 9) (hm : 4 * m + i.1.1 + p = p * 4 + 1) {Q : k[X]}
    (hQ : Algebra.trace k⟮t.base.normalized_coordinate_value C (c.line f l)⟯ C.K
        (∏ j, t.base.transformed_coordinate_bound C (t.classes.scale f) (c.line f l) j ^ c.polynomial_index_exponent p f l τ i j) =
      aeval (AdjoinSimple.gen k (t.base.normalized_coordinate_value C (c.line f l))) Q) :
    valuation_scalar_value k C.ξ (((∏ n, t.indexed_field_coordinate C (τ n)) * t.base.polynomial_coordinate C i) •
        local_parameter_term k C.ξ 4 (t.base.normalized_coordinate_value C (c.line f l))
          (t.base.frame_pole_value C (c.line f l) ^ 4 *
            ∏ j, t.base.transformed_coordinate_bound C (t.classes.scale f) (c.line f l) j ^ (c.exists_polynomial_gl_curve_of_nilpotent f l j : ℕ)) (c.index f l) ^ p) =
      (∏ n, t.θ f (τ n)) * ((t.base.q ^ (8 * c.ε f)) ^ m * t.base.q ^ (c.A * c.ε f)) *
        Q.coeff (p * (c.index f l + 1) - 1) := by
  set η := c.line f l
  set sc := t.classes.scale f
  set u := t.base.transformed_coordinate_bound C sc η
  set T := t.base.normalized_coordinate_value C η
  set μ := t.base.frame_pole_value C η
  set E := ∏ j, u j ^ (c.exists_polynomial_gl_curve_of_nilpotent f l j : ℕ)
  set a := algebraMap k C.K
  have hx := t.base.valuation_condition_of_reconstruction C
  have hT : valuation_tuple_condition k T := h.base.normalized_coordinate_valuation_condition C η
  have hD : rat_func_derivation k C.ξ T ≠ 0 := (parameter_iff_derivation_ne_zero hx).1 hT
  have hμ0 : μ ≠ 0 := h.base.frame_pole_value_ne_zero C η
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have h_loc_2432 : ∀ b, t.indexed_field_coordinate C b * μ ^ 4 =
      a (t.θ f b * t.base.q ^ (8 * c.ε f)) * u (s.weighted_basis_entry b) * rat_func_derivation k C.ξ T ^ 4 := by
    intro b
    have hb : u (s.weighted_basis_entry b) * rat_func_derivation k C.ξ T ^ 4 = a (sc (s.weighted_basis_entry b)) * t.indexed_field_coordinate C b * μ ^ 4 :=
      h.base.transformed_coordinate_inl_mul_den C sc η _
    have key : t.θ f b * t.base.q ^ (8 * c.ε f) * sc (s.weighted_basis_entry b) = 1 := by
      have h2 : t.θ f b * sc (s.weighted_basis_entry b) = t.base.computable_inv ^ (8 * c.ε f) := h.theta_mul_scale f b
      rw [mul_right_comm, h2, mul_comm, h.pow_mul_inverse_pow]
    calc t.indexed_field_coordinate C b * μ ^ 4 =
          a (t.θ f b * t.base.q ^ (8 * c.ε f) * sc (s.weighted_basis_entry b)) * t.indexed_field_coordinate C b * μ ^ 4 := by
          rw [key, map_one, one_mul]
      _ = a (t.θ f b * t.base.q ^ (8 * c.ε f)) * (a (sc (s.weighted_basis_entry b)) * t.indexed_field_coordinate C b * μ ^ 4) := by
          rw [map_mul]; ring
      _ = _ := by rw [← hb]; ring
  have haux : t.base.polynomial_coordinate C i * μ ^ i.1.1 =
      a (t.base.q ^ (c.A * c.ε f)) * u (.inl i) * rat_func_derivation k C.ξ T ^ i.1.1 := by
    have hb : u (.inl i) * rat_func_derivation k C.ξ T ^ i.1.1 = a (sc (.inl i)) * t.base.polynomial_coordinate C i * μ ^ i.1.1 :=
      h.base.transformed_coordinate_inl_mul_den C sc η i
    have key : t.base.q ^ (c.A * c.ε f) * sc (.inl i) = 1 := by
      have h2 : sc (.inl i) = t.base.computable_inv ^ (c.A * c.ε f) := h.middle_index_condition f i hi hi'
      rw [h2, h.pow_mul_inverse_pow]
    calc t.base.polynomial_coordinate C i * μ ^ i.1.1 =
          a (t.base.q ^ (c.A * c.ε f) * sc (.inl i)) * t.base.polynomial_coordinate C i * μ ^ i.1.1 := by
          rw [key, map_one, one_mul]
      _ = a (t.base.q ^ (c.A * c.ε f)) * (a (sc (.inl i)) * t.base.polynomial_coordinate C i * μ ^ i.1.1) := by
          rw [map_mul]; ring
      _ = _ := by rw [← hb]; ring
  have height_bound_prod : (∏ n, t.indexed_field_coordinate C (τ n)) * μ ^ (4 * m) =
      a ((∏ n, t.θ f (τ n)) * (t.base.q ^ (8 * c.ε f)) ^ m) * (∏ n, u (s.weighted_basis_entry (τ n))) *
        rat_func_derivation k C.ξ T ^ (4 * m) := by
    have e : ∀ z : C.K, z ^ (4 * m) = ∏ _n : Fin m, z ^ 4 := fun z => by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    have eq : (t.base.q ^ (8 * c.ε f)) ^ m = ∏ _n : Fin m, t.base.q ^ (8 * c.ε f) := by simp
    rw [e, e, eq, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, map_prod, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun n _ => by rw [h_loc_2432, map_mul]
  have h_loc_24055 : u (.inr true) = μ := by
    have h1 : u (.inr true) = a (sc (.inr true)) * μ := t.base.transformed_coordinate_eq_scaled_pole C sc η
    have h2 : sc (.inr true) = 1 := h.scale_inr_true f
    rw [h1, h2, map_one, one_mul]
  have hW : ∏ j, u j ^ c.polynomial_index_exponent p f l τ i j =
      (∏ n, u (s.weighted_basis_entry (τ n))) * u (.inl i) * μ ^ (p - 1) * E ^ p := by
    simp only [PivotLineSystem.polynomial_index_exponent, Pi.add_apply, pow_add, Finset.prod_mul_distrib, Finset.sum_apply]
    simp_rw [← Finset.prod_pow_eq_pow_sum]
    rw [Finset.prod_comm]
    simp_rw [prod_pow_add_single_1, pow_one, h_loc_24055, pow_mul', Finset.prod_pow]
    rfl
  have h_loc_3471 : (∏ n, t.indexed_field_coordinate C (τ n)) * t.base.polynomial_coordinate C i * (μ ^ 4 * E) ^ p =
      a ((∏ n, t.θ f (τ n)) * (t.base.q ^ (8 * c.ε f)) ^ m) * a (t.base.q ^ (c.A * c.ε f)) *
        (∏ j, u j ^ c.polynomial_index_exponent p f l τ i j) * rat_func_derivation k C.ξ T ^ (4 * m + i.1.1) := by
    apply mul_right_cancel₀ (pow_ne_zero (4 * m + i.1.1) hμ0)
    have hμp : (μ ^ 4) ^ p = μ ^ (p - 1) * μ ^ (4 * m + i.1.1) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    have leibniz_defect_le_1 : ∀ z : C.K, z ^ (4 * m + i.1.1) = z ^ (4 * m) * z ^ i.1.1 := fun z => pow_add _ _ _
    rw [hW, mul_pow, hμp, leibniz_defect_le_1 μ, leibniz_defect_le_1 (rat_func_derivation k C.ξ T)]
    linear_combination (μ ^ (p - 1) * E ^ p * μ ^ (4 * m) * μ ^ i.1.1 * t.base.polynomial_coordinate C i * μ ^ i.1.1) *
        height_bound_prod +
      (μ ^ (p - 1) * E ^ p * μ ^ (4 * m) * μ ^ i.1.1 * a ((∏ n, t.θ f (τ n)) * (t.base.q ^ (8 * c.ε f)) ^ m) *
        (∏ n, u (s.weighted_basis_entry (τ n))) * rat_func_derivation k C.ξ T ^ (4 * m)) * haux
  have hQ' : Algebra.trace k⟮T⟯ C.K ((∏ n, t.indexed_field_coordinate C (τ n)) * t.base.polynomial_coordinate C i /
      rat_func_derivation k C.ξ T ^ (4 * m + i.1.1) * (μ ^ 4 * E) ^ p) =
      aeval (AdjoinSimple.gen k T)
        (((∏ n, t.θ f (τ n)) * (t.base.q ^ (8 * c.ε f)) ^ m * t.base.q ^ (c.A * c.ε f)) • Q) := by
    rw [div_mul_eq_mul_div, h_loc_3471, mul_div_cancel_right₀ _ (pow_ne_zero _ hD), ← map_mul]
    exact trace_smul_eq_aeval_smul hQ _
  rw [valuation_scalar_frobenius_trace p hx hT hm (div_mul_cancel₀ _ (pow_ne_zero _ hD)).symm hQ', coeff_smul,
    smul_eq_mul]
  ring

theorem IsNormalizedClassScaling.prime_degree_relation {p : ℕ} [Fact p.Prime] [CharP k p] (f : φ) {m r : ℕ}
    (τ : Fin m → Fin (two_mul_sub_one_mul_pred s.σ.g 4)) (i : chart_finite_index s.σ.g) (hi : 6 ≤ i.1.1) (hi' : i.1.1 ≤ 9)
    (hm : 4 * m + i.1.1 + p = p * 4 + 1) (hr : 8 * p = 8 * m + c.A + p + r)
    {Q : Fin (two_mul_sub_one_mul_pred s.σ.g 4) → k[X]}
    (hQ : ∀ l, Algebra.trace k⟮t.base.normalized_coordinate_value C (c.line f l)⟯ C.K
        (∏ j, t.base.transformed_coordinate_bound C (t.classes.scale f) (c.line f l) j ^ c.polynomial_index_exponent p f l τ i j) =
      aeval (AdjoinSimple.gen k (t.base.normalized_coordinate_value C (c.line f l))) (Q l)) :
    valuation_scalar_value k C.ξ (((∏ n, t.indexed_field_coordinate C (τ n)) * t.base.polynomial_coordinate C i) • t.valuation_evaluation c C f ^ p) =
      t.encard_ge_of_short_vector c f ^ p * ((t.base.computable_inv ^ c.ε f) ^ r * (∏ n, t.θ f (τ n)) *
        ∑ l, t.M f l ^ p * (Q l).coeff (p * (c.index f l + 1) - 1)) := by
  have hx := t.base.valuation_condition_of_reconstruction C
  have key : (t.base.computable_inv ^ (8 * c.ε f)) ^ p * ((t.base.q ^ (8 * c.ε f)) ^ m * t.base.q ^ (c.A * c.ε f)) =
      (t.base.computable_inv ^ c.ε f) ^ p * (t.base.computable_inv ^ c.ε f) ^ r := by
    have e1 : (t.base.computable_inv ^ (8 * c.ε f)) ^ p =
        t.base.computable_inv ^ (c.ε f * (8 * m + c.A)) * ((t.base.computable_inv ^ c.ε f) ^ p * (t.base.computable_inv ^ c.ε f) ^ r) := by
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      congr 1
      calc 8 * c.ε f * p = c.ε f * (8 * p) := by ring
        _ = _ := by rw [hr]; ring
    have e2 : (t.base.q ^ (8 * c.ε f)) ^ m * t.base.q ^ (c.A * c.ε f) = t.base.q ^ (c.ε f * (8 * m + c.A)) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      ring
    rw [e1, e2]
    linear_combination ((t.base.computable_inv ^ c.ε f) ^ p * (t.base.computable_inv ^ c.ε f) ^ r) *
      h.pow_mul_inverse_pow (c.ε f * (8 * m + c.A))
  rw [WeightedThetaTable.valuation_evaluation, valuation_scalar_frobenius_sum p hx (fun l => adjoin_term_mem_valuation_algebra _ _ _ _ _), WeightedThetaTable.encard_ge_of_short_vector,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [h.frame_index_trace_identity C f l τ i hi hi' hm (hQ l)]
  linear_combination (t.base.size_le_2 ^ p * t.M f l ^ p * (∏ n, t.θ f (τ n)) *
    (Q l).coeff (p * (c.index f l + 1) - 1)) * key

end WeightedThetaTable

end w_arith.scalar_extension_condition_1
