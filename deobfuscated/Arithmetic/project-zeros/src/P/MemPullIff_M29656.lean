module

public import P.IsTranscendenceBasisSumElim_M56262

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace Ari_102
namespace weighted_atlas_transform
namespace NumberFieldGenerationBounds
variable {K : Type} [Field K] {M : Fin_101.{0} K} {q : ℕ}

def coordinate_linear_operator_1 (K : Type) [Field K] (q r : ℕ) : K[X] →ₗ[K] K[X] :=
  (basisMonomials K).constr K fun i => if i % q = r then X ^ (i / q) else 0
def polynomial_linear_operator_1 (K : Type) [Field K] (q r : ℕ) : K[X] →ₗ[K] K[X] :=
  LinearMap.mulLeft K (X ^ r) ∘ₗ (expand K q).toLinearMap

theorem shifted_expand_eq_pow_mul_expand (r : ℕ) (f : K[X]) : polynomial_linear_operator_1 K q r f = X ^ r * expand K q f := rfl

theorem coordinate_operator_monomial (r i : ℕ) :
    coordinate_linear_operator_1 K q r (X ^ i) = if i % q = r then X ^ (i / q) else 0 := by
  have h : (X ^ i : K[X]) = basisMonomials K i := by
    simp [coe_basisMonomials, monomial_one_right_eq_X_pow]
  rw [h, coordinate_linear_operator_1, Module.Basis.constr_basis]

theorem linear_map_ext_on_monomials {S T : K[X] →ₗ[K] K[X]} (h : ∀ i, S (X ^ i) = T (X ^ i)) : S = T :=
  (basisMonomials K).ext fun i => by
    simpa [coe_basisMonomials, monomial_one_right_eq_X_pow] using h i

theorem eq_mul_add_iff_mod_div {r : ℕ} (hr : r < q) (i j : ℕ) :
    i = q * j + r ↔ i % q = r ∧ j = i / q := by
  rw [eq_comm (a := j), and_comm, Nat.div_mod_unique (by omega)]
  omega

theorem coeff_coordinate_operator {r : ℕ} (hr : r < q) (f : K[X]) (j : ℕ) :
    (coordinate_linear_operator_1 K q r f).coeff j = f.coeff (q * j + r) := by
  have key : (lcoeff K j).comp (coordinate_linear_operator_1 K q r) = lcoeff K (q * j + r) :=
    (basisMonomials K).ext fun i => by
      simp only [coe_basisMonomials, monomial_one_right_eq_X_pow, LinearMap.comp_apply,
        lcoeff_apply, coordinate_operator_monomial]
      split_ifs with h <;> simp [coeff_X_pow, eq_comm (a := q * j + r), eq_mul_add_iff_mod_div hr, h]
  exact LinearMap.congr_fun key f

theorem list_coordinate_eq_if {r : ℕ} (hr : r < q) (e : ℕ) : exists_independent_subfamily_span_eq K q r e = truncated_polynomial_matrix (coordinate_linear_operator_1 K q r) e _ := by
  funext j i
  show (if (i : ℕ) = q * j + r then 1 else 0) = (coordinate_linear_operator_1 K q r (X ^ (i : ℕ))).coeff j
  rw [coeff_coordinate_operator hr, coeff_X_pow]
  exact if_congr eq_comm rfl rfl

theorem lt_div_iff_mul_add_lt {r : ℕ} (hr : r < q) (e j : ℕ) : j < (e + q - 1 - r) / q ↔ q * j + r < e := by
  have hq : 0 < q := by omega
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hq, Nat.add_mul, Nat.one_mul, Nat.mul_comm j q]
  omega

theorem degree_coordinate_operator_lt {r : ℕ} (hr : r < q) {f : K[X]} {e e' : ℕ} (hf : f.degree < e)
    (h : ∀ j, q * j + r < e → j < e') : (coordinate_linear_operator_1 K q r f).degree < e' := by
  rw [degree_lt_iff_coeff_zero] at hf ⊢
  exact fun m hm => (coeff_coordinate_operator hr f m).trans (hf _ (not_lt.1 fun h' => (h m h').not_ge hm))

theorem coordinate_operator_expand_mul (hq : 0 < q) (r : ℕ) (a f : K[X]) :
    coordinate_linear_operator_1 K q r (expand K q a * f) = a * coordinate_linear_operator_1 K q r f := by
  have key (k i : ℕ) : coordinate_linear_operator_1 K q r (expand K q (X ^ k) * X ^ i) = X ^ k * coordinate_linear_operator_1 K q r (X ^ i) := by
    rw [map_pow, expand_X, ← pow_mul, ← pow_add, coordinate_operator_monomial, coordinate_operator_monomial, Nat.mul_add_mod,
      Nat.mul_add_div hq]
    split_ifs <;> simp [pow_add]
  have h1 : ∀ i : ℕ, ∀ b, coordinate_linear_operator_1 K q r (expand K q b * X ^ i) = b * coordinate_linear_operator_1 K q r (X ^ i) :=
    fun i b => LinearMap.congr_fun (linear_map_ext_on_monomials
      (S := coordinate_linear_operator_1 K q r ∘ₗ LinearMap.mulRight K (X ^ i) ∘ₗ (expand K q).toLinearMap)
      (T := LinearMap.mulRight K (coordinate_linear_operator_1 K q r (X ^ i)))
      fun k => by simpa [mul_comm] using key k i) b
  exact LinearMap.congr_fun (linear_map_ext_on_monomials (S := coordinate_linear_operator_1 K q r ∘ₗ LinearMap.mulLeft K (expand K q a))
    (T := LinearMap.mulLeft K a ∘ₗ coordinate_linear_operator_1 K q r) fun i => by simpa using h1 i a) f

theorem sum_coordinate_operators (hq : 0 < q) :
    ∑ r : Fin q, polynomial_linear_operator_1 K q r ∘ₗ coordinate_linear_operator_1 K q r = LinearMap.id := by
  refine linear_map_ext_on_monomials fun i => ?_
  rw [LinearMap.sum_apply, Finset.sum_eq_single ⟨i % q, Nat.mod_lt i hq⟩]
  · rw [LinearMap.comp_apply, coordinate_operator_monomial, ite_eq_left rfl, shifted_expand_eq_pow_mul_expand, map_pow, expand_X,
      ← pow_mul, ← pow_add, Nat.mod_add_div, LinearMap.id_apply]
  · exact fun b _ hb => by
      rw [LinearMap.comp_apply, coordinate_operator_monomial, ite_eq_right fun h => hb (Fin.ext h.symm), map_zero]
  · simp

theorem mem_pull_iff {a : Inv_100 M} {e : ℕ} {x : Fin e → M.W} :
    x ∈ (a.pull q e).1 ↔ ∀ r : Fin q, arithmeticAction_1 M.W (exists_independent_subfamily_span_eq K q r e) x ∈ (a _).1 := by
  change x ∈ (⨅ r : Fin q, (a _).exi_108 (exists_independent_subfamily_span_eq K q r e)).1 ↔ _
  rw [← Finset.inf_univ_eq_iInf, int_102.Sub.finset_inf_val, Finset.inf_univ_eq_iInf, Submodule.mem_iInf]
  exact forall_congr' fun r => int_102.Sub.mem_matrix_preimage_iff

theorem coefficient_matrix_composition (hq : 0 < q) (T : K[X] →ₗ[K] K[X]) (e e' : ℕ) :
    truncated_polynomial_matrix T e e' =
      ∑ r : Fin q, truncated_polynomial_matrix (T ∘ₗ polynomial_linear_operator_1 K q r) ((e + q - 1 - r) / q) e' * exists_independent_subfamily_span_eq K q r e := by
  have hT : T = ∑ r : Fin q, (T ∘ₗ polynomial_linear_operator_1 K q r) ∘ₗ coordinate_linear_operator_1 K q r := by
    refine LinearMap.ext fun f => ?_
    simpa using (congrArg T (LinearMap.congr_fun (sum_coordinate_operators (K := K) hq) f)).symm
  nth_rw 1 [hT]
  rw [truncated_matrix_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [list_coordinate_eq_if r.2, truncated_matrix_mul]
  exact fun i hi => degree_coordinate_operator_lt r.2 (degree_x_pow_lt hi) fun j hj => (lt_div_iff_mul_add_lt r.2 e j).2 hj

theorem map_pull_le_pull_1 (hq : 0 < q) {a : Inv_100 M} (T : K[X] →ₗ[K] K[X]) {e e' : ℕ}
    {B : M.Sub (Fin e')}
    (h : ∀ r < q, (a ((e + q - 1 - r) / q)).map (truncated_polynomial_matrix (T ∘ₗ polynomial_linear_operator_1 K q r) _ e') ≤ B) :
    (a.pull q e).map (truncated_polynomial_matrix T e e') ≤ B := by
  refine int_102.Sub.le_iff_pointwise.2 fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := int_102.Sub.variable_pow_eq_sum_iff_map.1 hy
  rw [coefficient_matrix_composition hq, arithmetic_action_sum]
  refine Submodule.sum_mem _ fun r _ => ?_
  rw [matrix_mul_action_eq_comp_apply]
  exact int_102.Sub.le_iff_pointwise.1 (h r r.2) (int_102.Sub.variable_pow_eq_sum_iff_map.2 ⟨_, mem_pull_iff.1 hx r, rfl⟩)

theorem le_pull_of_coordinate_bounds {a : Inv_100 M} {e : ℕ} {B : M.Sub (Fin e)}
    (h : ∀ r < q, B.map (truncated_polynomial_matrix (coordinate_linear_operator_1 K q r) e _) ≤ a ((e + q - 1 - r) / q)) :
    B ≤ a.pull q e := by
  refine int_102.Sub.le_iff_pointwise.2 fun x hx => mem_pull_iff.2 fun r => ?_
  rw [list_coordinate_eq_if r.2]
  exact int_102.Sub.le_iff_pointwise.1 (h r r.2) (int_102.Sub.variable_pow_eq_sum_iff_map.2 ⟨x, hx, rfl⟩)

theorem pull_le_of_pointwise {a b : Inv_100 M} {e : ℕ} (h : ∀ r < q, a ((e + q - 1 - r) / q) ≤ b _) :
    a.pull q e ≤ b.pull q e :=
  iInf_mono fun r => int_102.Sub.monotone_setoid_comap _ (h r r.2)

private theorem polynomial_matrix_degree_bound_1 (hq : 0 < q) {a : Inv_100 M} (h : a.divisor_degree_bound) (u : K[X]) {N e r m : ℕ}
    (hr : r < q) (hN : u.natDegree ≤ N) (hm : (e + N + q - 1 - r) / q ≤ m) :
    (a.pull q e).map (truncated_polynomial_matrix (coordinate_linear_operator_1 K q r ∘ₗ LinearMap.mulLeft K u) e m) ≤ a m := by
  refine map_pull_le_pull_1 hq _ fun s hs => ?_
  have hT : (coordinate_linear_operator_1 K q r ∘ₗ LinearMap.mulLeft K u) ∘ₗ polynomial_linear_operator_1 K q s =
      LinearMap.mulLeft K (coordinate_linear_operator_1 K q r (u * X ^ s)) := by
    refine LinearMap.ext fun f => ?_
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, shifted_expand_eq_pow_mul_expand]
    rw [show u * (X ^ s * expand K q f) = expand K q f * (u * X ^ s) by ring,
      coordinate_operator_expand_mul hq, mul_comm]
  rw [hT, ← coefficient_matrix_eq_mul_left]
  by_cases wed_100 : coordinate_linear_operator_1 K q r (u * X ^ s) = 0
  · rw [wed_100, show rectangular_polynomial_matrix (0 : K[X]) _ _ = 0 by funext i j; simp [rectangular_polynomial_matrix], int_102.Sub.map_zero_matrix]
    exact bot_le
  refine map_coefficient_matrix_le h (le_trans ?_ hm)
  have hc := leadingCoeff_ne_zero.2 wed_100
  rw [← coeff_natDegree, coeff_coordinate_operator hr] at hc
  have h1 : q * (coordinate_linear_operator_1 K q r (u * X ^ s)).natDegree + r ≤ N + s := by
    by_contra hlt
    exact hc <| coeff_eq_zero_of_natDegree_lt <|
      (natDegree_mul_le.trans (Nat.add_le_add hN (natDegree_X_pow_le s))).trans_lt (by omega)
  have h2 := Nat.div_mul_le_self (e + q - 1 - s) q
  rw [Nat.le_div_iff_mul_le hq, Nat.add_mul, Nat.mul_comm (coordinate_linear_operator_1 K q r (u * X ^ s)).natDegree]
  omega

theorem map_pull_le_pull (hq : 0 < q) {a : Inv_100 M} (h : a.divisor_degree_bound) {u : K[X]} {e e' : ℕ}
    (he : e + u.natDegree ≤ e') : (a.pull q e).map (rectangular_polynomial_matrix u e e') ≤ a.pull q e' := by
  refine le_pull_of_coordinate_bounds fun r hr => ?_
  rw [coefficient_matrix_eq_mul_left, map_map_truncated_matrix _ _ _ fun i hi => by
    rw [LinearMap.mulLeft_apply]; exact degree_mul_lt le_rfl (degree_x_pow_lt hi) he]
  exact polynomial_matrix_degree_bound_1 hq h u hr le_rfl (Nat.div_le_div_right (by omega))

def polynomial_matrix_condition_over_field (K : Type) [Field K] (q : ℕ) : Prop :=
  0 < q ∧ ∀ α β : K, (C α * X + C β) ^ q = expand K q (C (α ^ q) * X + C (β ^ q))

theorem pull_is_saturated (hq : polynomial_matrix_condition_over_field K q) {a : Inv_100 M} (h : a.IsSaturated_1) (hm : a.divisor_degree_bound) : (a.pull q).IsSaturated_1 := by
  intro α β e hαβ
  have tan_101 := hq.1
  have coefficient_linear_map_3 : ∀ i < e, (LinearMap.mulLeft K (C α * X + C β) (X ^ i)).degree < (e + 1 : ℕ) :=
    fun i hi => by
      rw [LinearMap.mulLeft_apply]; exact degree_mul_lt natDegree_linear_le (degree_x_pow_lt hi) le_rfl
  refine le_antisymm ?_ ?_
  · refine le_pull_of_coordinate_bounds fun r hr => ?_
    have eva_108 : (α ^ q, β ^ q) ≠ 0 := by simpa [tan_101.ne'] using hαβ
    rw [← h (α ^ q) (β ^ q) _ eva_108, ← int_102.Sub.map_le_iff_le_comap_2, affine_matrix_eq_coeff_matrix, coefficient_matrix_eq_mul_left,
      map_map_truncated_matrix _ _ _ fun i hi =>
        degree_coordinate_operator_lt hr (degree_x_pow_lt hi) fun j hj => (lt_div_iff_mul_add_lt hr e j).2 hj]
    have pri_108 : LinearMap.mulLeft K (C (α ^ q) * X + C (β ^ q)) ∘ₗ coordinate_linear_operator_1 K q r =
        (coordinate_linear_operator_1 K q r ∘ₗ LinearMap.mulLeft K ((C α * X + C β) ^ (q - 1))) ∘ₗ
          LinearMap.mulLeft K (C α * X + C β) := by
      refine LinearMap.ext fun f => ?_
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
      rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel tan_101, hq.2, coordinate_operator_expand_mul tan_101]
    rw [pri_108, ← map_map_truncated_matrix _ _ _ coefficient_linear_map_3, ← coefficient_matrix_eq_mul_left, ← affine_matrix_eq_coeff_matrix]
    refine le_trans (int_102.Sub.map_monomial_1 _ (int_102.Sub.map_le_iff_le_comap_2.2 le_rfl))
      (polynomial_matrix_degree_bound_1 tan_101 hm _ hr ((natDegree_pow_le_of_le _ natDegree_linear_le).trans_eq
        (Nat.mul_one _)) ?_)
    rw [show e + 1 + (q - 1) + q - 1 - r = (e + q - 1 - r) + q by omega, Nat.add_div_right _ tan_101]
  · rw [← int_102.Sub.map_le_iff_le_comap_2, affine_matrix_eq_coeff_matrix]
    exact map_pull_le_pull tan_101 hm (by have := natDegree_linear_le (a := α) (b := β); omega)

private theorem initial_term_expansion (hq : 0 < q) (p : K × K) (e : ℕ) :
    binary_monomial_row p e = ∑ r : Fin q, (p.1 ^ (r : ℕ) * p.2 ^ (e - 1 - r - q * ((e + q - 1 - r) / q - 1))) •
      (binary_monomial_row (p.1 ^ q, p.2 ^ q) ((e + q - 1 - r) / q) * exists_independent_subfamily_span_eq K q r e) := by
  funext u i
  have hr : (i : ℕ) % q < q := Nat.mod_lt _ hq
  rw [Matrix.sum_apply, Finset.sum_eq_single ⟨(i : ℕ) % q, hr⟩]
  · have hd := Nat.div_add_mod (i : ℕ) q
    have hi := i.isLt
    have hj : (i : ℕ) / q < (e + q - 1 - (i : ℕ) % q) / q := (lt_div_iff_mul_add_lt hr e _).2 (by omega)
    have hn := (lt_div_iff_mul_add_lt hr e ((e + q - 1 - (i : ℕ) % q) / q - 1)).1
      (Nat.sub_lt (Nat.zero_lt_of_lt hj) Nat.one_pos)
    have hle := Nat.mul_le_mul_left q (Nat.le_sub_one_of_lt hj)
    have decode_assignment : (i : ℕ) % q + q * ((i : ℕ) / q) = i := by omega
    have E2 : e - 1 - (i : ℕ) % q - q * ((e + q - 1 - (i : ℕ) % q) / q - 1) +
        q * ((e + q - 1 - (i : ℕ) % q) / q - 1 - (i : ℕ) / q) = e - 1 - i := by
      rw [mul_tsub q ((e + q - 1 - (i : ℕ) % q) / q - 1) ((i : ℕ) / q)]
      omega
    rw [Matrix.smul_apply, Matrix.mul_apply, Finset.sum_eq_single ⟨(i : ℕ) / q, hj⟩]
    · simp only [binary_monomial_row, exists_independent_subfamily_span_eq, smul_eq_mul]
      rw [ite_eq_left (by omega), mul_one, ← pow_mul, ← pow_mul, mul_mul_mul_comm, ← pow_add,
        ← pow_add, decode_assignment, E2]
    · refine fun j _ hj' => ?_
      simp only [exists_independent_subfamily_span_eq]
      rw [ite_eq_right fun h' => hj' (Fin.ext ((eq_mul_add_iff_mod_div hr _ _).1 h').2), mul_zero]
    · simp
  · refine fun r _ hr' => ?_
    rw [Matrix.smul_apply, Matrix.mul_apply, Finset.sum_eq_zero fun j _ => ?_, smul_zero]
    simp only [exists_independent_subfamily_span_eq]
    rw [ite_eq_right fun h' => hr' (Fin.ext ((eq_mul_add_iff_mod_div r.2 _ _).1 h').1.symm), mul_zero]
  · simp

theorem map_pull_monomial_le_1 (hq : 0 < q) {a : Inv_100 M} (p : K × K) (e : ℕ) {S : M.Sub Unit}
    (h : ∀ n, (a n).map (binary_monomial_row (p.1 ^ q, p.2 ^ q) n) ≤ S) : (a.pull q e).map (binary_monomial_row p e) ≤ S := by
  refine int_102.Sub.le_iff_pointwise.2 fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := int_102.Sub.variable_pow_eq_sum_iff_map.1 hy
  rw [initial_term_expansion hq, arithmetic_action_sum]
  refine Submodule.sum_mem _ fun r _ => ?_
  rw [matrix_action_smul, matrix_mul_action_eq_comp_apply]
  exact Submodule.smul_mem _ _ (int_102.Sub.le_iff_pointwise.1 (h _) (int_102.Sub.variable_pow_eq_sum_iff_map.2 ⟨_, mem_pull_iff.1 hx r, rfl⟩))

theorem reindexed_degree_bound (hq : 0 < q) {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (hg' : g'.det ≠ 0) (hl : matrix_row_polynomial g' 0 ^ q = expand K q (matrix_row_polynomial g 0)) {A : ℕ → M.Sub Unit}
    (hA : Monotone A) (e : ℕ) :
    exists_unimodular_of_eval_independent g' (fun j => A (j / q)) e = Inv_100.pull q (exists_unimodular_of_eval_independent g A) e := by
  refine le_antisymm (le_pull_of_coordinate_bounds fun r hr => ?_) ?_
  · refine polynomial_matrix_degree_bound_3 g' hg _ (fun i => i / q) (fun i s h => hA h) fun i hi => ?_
    have hd := Nat.div_add_mod i q
    refine ⟨coordinate_linear_operator_1 K q r (matrix_row_polynomial g' 0 ^ (i % q) * matrix_row_polynomial g' 1 ^ (e - 1 - i)), ?_, ?_⟩
    · refine degree_coordinate_operator_lt hr (e := e - q * (i / q))
        (degree_mul_lt (nat_degree_row_pow_le g' 0 _) (row_polynomial_pow_degree_lt g' hi) ?_) fun j hj => ?_
      · omega
      · have := (lt_div_iff_mul_add_lt hr e (j + i / q)).2 (by rw [Nat.mul_add]; omega)
        omega
    · rw [← coordinate_operator_expand_mul hq, map_pow, ← hl, ← pow_mul, ← mul_assoc, ← pow_add, hd, is_transcendence_basis_sum_elim]
  · refine int_102.Sub.le_iff_pointwise.2 fun x hx => ?_
    suffices arithmeticAction_1 M.W (truncated_polynomial_matrix LinearMap.id e e) x ∈ (exists_unimodular_of_eval_independent g' (fun j => A (j / q)) e).1 by
      rwa [truncated_matrix_id (K := K), one_matrix_action] at this
    rw [coefficient_matrix_composition hq, arithmetic_action_sum]
    refine Submodule.sum_mem _ fun r _ => ?_
    rw [matrix_mul_action_eq_comp_apply, LinearMap.id_comp]
    refine int_102.Sub.le_iff_pointwise.1 (polynomial_matrix_degree_bound_3 g hg' _ (fun j => q * j) (fun j s h => hA ?_)
      fun j hj => ?_) (int_102.Sub.variable_pow_eq_sum_iff_map.2 ⟨_, mem_pull_iff.1 hx r, rfl⟩)
    · exact (Nat.le_div_iff_mul_le hq).2 (by rw [Nat.mul_comm]; exact h)
    · have hn := (lt_div_iff_mul_add_lt r.2 e ((e + q - 1 - r) / q - 1)).1
        (Nat.sub_lt (Nat.zero_lt_of_lt hj) Nat.one_pos)
      have hle := Nat.mul_le_mul_left q (Nat.le_sub_one_of_lt hj)
      have exists_weighted_homogeneous_monic_relation := Nat.mul_le_mul_right q (nat_degree_row_pow_le g 1 ((e + q - 1 - r) / q - 1 - j))
      refine ⟨X ^ (r : ℕ) * expand K q (matrix_row_polynomial g 1 ^ ((e + q - 1 - r) / q - 1 - j)), ?_, ?_⟩
      · refine degree_mul_lt (natDegree_X_pow_le _) (e := q * ((e + q - 1 - r) / q - 1 - j) + 1)
          (degree_lt_of_nat_degree_lt_1 ?_) ?_
        · rw [natDegree_expand, Nat.mul_comm q]
          omega
        · rw [mul_tsub]
          omega
      · rw [shifted_expand_eq_pow_mul_expand, is_transcendence_basis_sum_elim, map_mul, map_pow (expand K q) (matrix_row_polynomial g 0), ← hl, ← pow_mul]
        ring

end NumberFieldGenerationBounds
end weighted_atlas_transform
end Ari_102
