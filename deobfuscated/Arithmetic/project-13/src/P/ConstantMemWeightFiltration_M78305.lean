import P.WeightEqHeadAddSum_M93338
import P.SemilinearDegreeTransfer_M10167

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm w_arith.AllDegreesForm_1
open w_arith.ridout_form_condition (witt_family_submodule lifting_degree_bound scaled_arithmetic_degree_difference number_field_size_bound_1 arithmetic_growth_bound polynomial_index_count theta_table_size arithmetic_degree_bound_4 geometric_stage_bound
  witt_weight_submodule_1 polynomial_atlas_condition)
open w_arith.ridout_form_condition.NaturalScalarFamilyCondition (witt_atlas_condition polynomial_relation_hypothesis_3 polynomial_expansion_condition polynomial_substitution_condition relation_term_weight_2 polynomial_complexity_bound_1
  eval_polynomial_on_witt_lifts semilinear_degree_transfer
  polynomial_expansion_condition_holds_1 polynomial_substitution_law)
open Ari_102.Pri_101.PrimeSupport_2 (ex exp_div_mem_ball)

namespace multivariate_degree_bound_3
open PolynomialSubstitution_16 polynomial_relation_condition_2

section Free
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

variable (p K r m) in
def relation_witt_subring (u : RelationTerm (block_index r m)) : Subring (WittVector p (Pol_101 K (block_index r m))) :=
  (WittVector.map (supported K {v : RelationTerm (block_index r m) | v ≠ u}).val.toRingHom).range

theorem mem_witt_subring_iff_1 {u : RelationTerm (block_index r m)} {x : WittVector p (Pol_101 K (block_index r m))} :
    x ∈ relation_witt_subring p K r m u ↔ ∀ j, x.coeff j ∈ supported K {v : RelationTerm (block_index r m) | v ≠ u} := by
  constructor
  · rintro ⟨x', rfl⟩ j
    rw [WittVector.map_coeff]
    exact (x'.coeff j).2
  · intro h
    refine ⟨WittVector.mk p fun j => ⟨x.coeff j, h j⟩, ?_⟩
    ext j
    simp [WittVector.map_coeff]

theorem not_mem_vars_of_relation_subring {u : RelationTerm (block_index r m)} {x : WittVector p (Pol_101 K (block_index r m))}
    (hx : x ∈ relation_witt_subring p K r m u) (j : ℕ) : u ∉ (x.coeff j).vars := fun h => by
  have := mem_supported.1 (mem_witt_subring_iff_1.1 hx j) (Finset.mem_coe.2 h)
  exact this rfl

theorem constant_mem_relation_subring (u : RelationTerm (block_index r m)) (c : WittVector p K) :
    WittVector.map (C : K →+* Pol_101 K (block_index r m)) c ∈ relation_witt_subring p K r m u :=
  mem_witt_subring_iff_1.2 fun j => by
    rw [WittVector.map_coeff]
    exact Subalgebra.algebraMap_mem _ _

theorem universal_polynomial_mem_witt_subring {u : RelationTerm (block_index r m)} {l : SevenIndexConstraint r} (hl : l ≠ u.1.1) :
    exists_universal_support_polynomial p (block_index r m) K l ∈ relation_witt_subring p K r m u :=
  mem_witt_subring_iff_1.2 fun j => by
    simp only [exists_universal_support_polynomial, WittVector.coeff_mk]
    split_ifs with h
    · exact (X_mem_supported (R := K)).2 fun he => hl (by rw [← he])
    · exact zero_mem _

theorem teichmuller_mem_relation_subring {u : RelationTerm (block_index r m)} {c : Pol_101 K (block_index r m)}
    (hc : c ∈ supported K {v : RelationTerm (block_index r m) | v ≠ u}) :
        WittVector.teichmuller p c ∈ relation_witt_subring p K r m u :=
  ⟨WittVector.teichmuller p ⟨c, hc⟩, by rw [WittVector.map_teichmuller]; rfl⟩

theorem exists_witt_truncated_factor [CharP K p] (hInv : witt_atlas_condition) (y : WittVector p (Pol_101 K (block_index r m))) :
    ∃ w : WittVector p (Pol_101 K (block_index r m)),
      WittVector.truncate (m + 1) (y * w) =
        WittVector.truncate (m + 1) (WittVector.teichmuller p (y.coeff 0 ^ (m + 1))) ∧
      (∀ lam : ℝ, 0 ≤ lam → witt_weight_bound p K r m 1 lam y → witt_weight_bound p K r m 1 (m * lam) w) ∧
      ∀ u, y ∈ relation_witt_subring p K r m u → w ∈ relation_witt_subring p K r m u := by
  classical
  obtain ⟨w, h1, h2, h3⟩ := hInv p K (block_index r m) m y
  refine ⟨WittVector.mk p fun j => if j ≤ m then w.coeff j else 0, ?_, ?_, ?_⟩
  · have ht : WittVector.truncate (m + 1)
        (WittVector.mk p fun j => if j ≤ m then w.coeff j else 0) =
        WittVector.truncate (m + 1) w := by
      ext i
      simp [WittVector.coeff_truncate, Nat.lt_succ_iff.mp i.2]
    rw [map_mul, ht, ← map_mul, h1]
  · intro lam homogeneous_pred hy j hj
    simp only [WittVector.coeff_mk, hj, ↓reduceIte]
    exact h2 1 lam homogeneous_pred (fun _ => zero_le_one) hy j hj
  · intro u hy
    refine mem_witt_subring_iff_1.2 fun j => ?_
    simp only [WittVector.coeff_mk]
    split_ifs with hj
    · refine mem_supported.2 fun v wed_100 => ?_
      intro he
      exact h3 u (fun i _ => not_mem_vars_of_relation_subring hy i) j hj (he ▸ wed_100)
    · exact zero_mem _

end Free

section Algebra
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem constant_mem_weight_filtration (c : K) : (C c : Pol_101 K (block_index r m)) ∈ weight_filtration_1 p (block_index r m) K 1 0 := by
  classical
  refine mem_iff_support_weight_le.2 fun a ha => ?_
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · rw [← h]
    exact (map_zero (Finsupp.weight fun v : RelationTerm (block_index r m) =>
        (1 : SevenIndexConstraint r → ℝ) v.1.1 * exists_monic_division_degree_bound p v)).le
  · exact absurd rfl ha

theorem witt_eval_factored_polynomial {q : ℕ} (K' : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K) :
    witt_lift_of_constraints p K r m (witt_constraint_polynomials_1 p K r K' g₀ θ s₀ n₀ M) 1 =
      WittVector.map C n₀ * eval_witt_bivariate p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) -
        (∏ j, exists_universal_support_polynomial p (block_index r m) K (SevenIndexConstraint.weighted_sum_on_count_fibre j) ^ ex r j) * exists_universal_support_polynomial p
            (block_index r m) K SevenIndexConstraint.com_108 := by
  rw [witt_denominator_relation]
  simp [witt_lift_of_constraints, witt_constraint_polynomials_1, witt_lift_of_bivariate_polynomial, eval₂_prod]

omit [Fact p.Prime] in
theorem seven_polynomial_norm_pow (G : ℕ) :
    disjoint_average_norm_dist_bounds p (block_index r m) K (seven_index_polynomial K r) ^ G = ∏ j,
            idempotent_block_polynomial p K r m (SevenIndexConstraint.weighted_sum_on_count_fibre j) ^ ((ex r j - 1) * G) := by
  rw [seven_index_polynomial, map_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_pow, ← pow_mul]
  rfl

theorem norm_semilinear_map [CharP K p] {q : ℕ} (K' : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K) :
    disjoint_average_norm_dist_bounds p (block_index r m) K (map (semilinear_degree_transfer p K m) (witt_constraint_polynomials_1 p K r K' g₀ θ s₀ n₀ M 4)) =
      idempotent_block_polynomial p K r m SevenIndexConstraint.left_index_constraint * idempotent_block_polynomial p K r m SevenIndexConstraint.auxiliary_variable_polynomial_transform +
        idempotent_block_polynomial p K r m SevenIndexConstraint.right_index_constraint * idempotent_block_polynomial p K r m SevenIndexConstraint.exists_common_polynomial_denominator - C (semilinear_degree_transfer p K m M) := by
  simp [witt_constraint_polynomials_1, witt_lift_of_bivariate_polynomial, idempotent_block_polynomial, MvPolynomial.algebraMap_eq]

theorem norm_auxiliary_substitution {h : MvPolynomial (Fin 2) K} {n : ℕ} (hh : h.IsHomogeneous n) :
    disjoint_average_norm_dist_bounds p (block_index r m) K (aeval ![X SevenIndexConstraint.auxiliary_variable_polynomial_transform, X SevenIndexConstraint.exists_common_polynomial_denominator] h) ∈ weight_filtration_1 p
            (block_index r m) K 1 n := by
  rw [h.as_sum, map_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hw : d 0 + d 1 = n := by
    have := hh (mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
  rw [aeval_monomial, map_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two,
    AlgHom.commutes, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_pow]
  refine mem_weight_filtration_mono_2 (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 (generator_mem_weight_filtration_1 1 SevenIndexConstraint.auxiliary_variable_polynomial_transform) (d 0))
    (pow_mem_weight_filtration_4 (generator_mem_weight_filtration_1 1 SevenIndexConstraint.exists_common_polynomial_denominator) (d 1))) ?_
  rw [← hw]
  simp

theorem weight_filtration_polynomial_bound {n : ℕ} (y : Fin n → SevenIndexConstraint r) (N : Fin n → ℕ) (S : Finset (Fin n))
    {γ : ℝ} :
    ∀ {Q R : Pol_101 K (block_index r m)}, Q ∈ weight_filtration_1 p (block_index r m) K 1 γ →
      Q = (∏ j ∈ S, idempotent_block_polynomial p K r m (y j) ^ N j) * R → R ∈ weight_filtration_1 p (block_index r m) K 1 γ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro Q R hQ h
    rw [Finset.prod_empty, one_mul] at h
    rwa [← h]
  | insert a S ha ih =>
    intro Q R hQ h
    rw [Finset.prod_insert ha, mul_assoc] at h
    have h' := polynomial_coordinate_condition_holds p K r m (y a) (N a) Q _ 1 γ h hQ
    refine ih (mem_weight_filtration_mono_2 h' ?_) rfl
    simp only [Pi.one_apply, mul_one]
    linarith [(Nat.cast_nonneg (N a) : (0 : ℝ) ≤ N a)]

end Algebra

theorem number_field_size_le {s l m e : ℕ} (he : 2 ≤ e) (hl : 5 * s + 2 ≤ l) :
    (((e - 1) * number_field_size_bound_1 s l m : ℕ) : ℝ) ≤
      ((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (((e : ℝ) - 1) * l - s * e) - (e + m + 1) := by
  obtain ⟨e, rfl⟩ : ∃ e', e = e' + 2 := ⟨e - 2, by omega⟩
  unfold number_field_size_bound_1 cross_ratios_in_subfield
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 2 * s + 1 ≤ l), show e + 2 - 1 =
      e + 1 by omega]
  push_cast
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith [mul_nonneg (mul_nonneg hs he0) (sq_nonneg ((m : ℝ) + 1)),
      mul_nonneg he0 (sq_nonneg (m : ℝ)),
    mul_nonneg he0 hm, sq_nonneg (m : ℝ)]

theorem norm_sq_estimate {q r s l m κ : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r) :
    2 * lifting_degree_bound q s l m + (8 * q + 2 * r ^ 4 + 2 * r ^ 2 + 2) * arithmetic_degree_bound_4 s l m ≤
        polynomial_complexity_bound_1 q r s l m κ := by
  unfold polynomial_complexity_bound_1
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  unfold theta_table_size
  have h_lt_382 : 16 ≤ r ^ 4 := by
    have := Nat.pow_le_pow_left hr 4
    simpa using this
  have rea_104 : r ^ 2 ≤ r ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hq4 : q * 16 ≤ q * r ^ 4 := Nat.mul_le_mul_left q h_lt_382
  have h_loc_20398 : r ^ 4 ≤ q * r ^ 4 := Nat.le_mul_of_pos_left _ hq
  have hA : 32 ≤ 100 * q * r ^ 4 := by nlinarith
  have hB : 16 * (8 * q + 2 * r ^ 4 + 2 * r ^ 2 + 2) ≤ 100 * q * r ^ 4 := by nlinarith
  have hle : arithmetic_degree_bound_4 s l m + lifting_degree_bound q s l m ≤
      arithmetic_growth_bound q m + arithmetic_degree_bound_4 s l m + lifting_degree_bound q s l m + geometric_stage_bound 1 q s l m κ (1 + 1) := by omega
  calc (2 * lifting_degree_bound q s l m + (8 * q + 2 * r ^ 4 + 2 * r ^ 2 + 2) * arithmetic_degree_bound_4 s l m) * 16
      = 32 * lifting_degree_bound q s l m + 16 * (8 * q + 2 * r ^ 4 + 2 * r ^ 2 + 2) * arithmetic_degree_bound_4 s l m := by ring
    _ ≤ 100 * q * r ^ 4 * lifting_degree_bound q s l m + 100 * q * r ^ 4 * arithmetic_degree_bound_4 s l m :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hA) (Nat.mul_le_mul_right _ hB)
    _ = 100 * q * r ^ 4 * (arithmetic_degree_bound_4 s l m + lifting_degree_bound q s l m) := by ring
    _ ≤ 100 * q * r ^ 4 * (arithmetic_growth_bound q m + arithmetic_degree_bound_4 s l m + lifting_degree_bound q s l m + geometric_stage_bound 1 q s l m κ
        (1 + 1)) :=
        Nat.mul_le_mul_left _ hle
    _ = 100 * 1 * q * r ^ 4 * (arithmetic_growth_bound q m + arithmetic_degree_bound_4 s l m + lifting_degree_bound q s l m + geometric_stage_bound 1 q s l m κ
        (1 + 1)) := by
        ring

def weight_factor (q r m : ℕ) : ℝ := (m + 1) * q + q + ((r : ℝ) ^ 2 + 1) * r ^ 2 + 1 + m * q

end multivariate_degree_bound_3

open multivariate_degree_bound_3 polynomial_relation_condition_2 PolynomialSubstitution_16 in
theorem multivariate_degree_bound_holds_1 : multivariate_degree_bound_3 := by
  intro hInv hW hRoot h_le_2504 h_loc_15176 h_loc_22416 q s l m κ r k hq hr hl hk p _ K _ _ g₀ θ s₀ n₀ M hg₀ hθ hs₀
      hn₀ hM P N₀
    hP hhom
  classical
  by_cases hP0 : P = 0
  · simp [hP0]
  have hω : ∀ l : SevenIndexConstraint r, (0 : ℝ) ≤ (1 : SevenIndexConstraint r → ℝ) l := fun _ => zero_le_one
  have hU : ∀ l : SevenIndexConstraint r, witt_weight_bound p K r m 1 1 (exists_universal_support_polynomial p (block_index r m) K l) :=
      fun l => witt_weight_bound.exists_universal_support_polynomial hW hω l
  have hPdeg : P ∈ weight_filtration_1 p _ K 1 ((polynomial_index_count s l m : ℕ) : ℝ) := by
    have h := (Submodule.mem_inf.1 hP).1
    have he : (2 * (((8 * (m + 1) ^ 2 : ℕ) : ℝ) * ((l : ℝ) + s))) = ((polynomial_index_count s l m : ℕ) : ℝ) := by
      unfold polynomial_index_count cross_ratios_in_subfield
      push_cast
      ring
    rwa [he] at h
  have hframe : ∀ v (e : ℕ), 1 ≤ e → e ≤ r ^ 2 →
      P ∈ witt_weight_submodule_1 p K m (θ v) e (((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (((e : ℝ) - 1) * l - s * e)) := by
    intro v e h1 h2
    have h := (Submodule.mem_inf.1 hP).2
    simp only [Submodule.mem_iInf] at h
    exact h v e h1 h2
  have hN : N₀ ≤ p ^ m * polynomial_index_count s l m := (exists_minimal_filtration_degree hhom).2 _ hP0 hPdeg
  have h_loc_20213 := index_count_le_of_table_size hq hr hk
  have h_loc_18474 : (polynomial_index_count s l m : ℝ) ≤ k := by exact_mod_cast h_loc_20213
  have hD1 : 1 ≤ polynomial_index_count s l m := by
    unfold polynomial_index_count cross_ratios_in_subfield
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by positivity)) (by omega)
  have val_151 : 1 ≤ k := hD1.trans h_loc_20213
  have tan_101 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hD0 : (0 : ℝ) ≤ polynomial_index_count s l m := Nat.cast_nonneg _
  have hS0 : (0 : ℝ) ≤ ((r : ℝ) ^ 2 + 1) * r ^ 2 := by positivity
  have h_le_3902 : 0 ≤ weight_factor q r m := by unfold weight_factor; positivity
  obtain ⟨c', hc'⟩ : ∃ c' : WittVector p K, c' * n₀ = 1 := ⟨↑hn₀.unit⁻¹, IsUnit.val_inv_mul hn₀⟩
  obtain ⟨subset_polynomial, hPp⟩ : ∃ subset_polynomial : WittVector p (Pol_101 K (block_index r m)),
      subset_polynomial = ∏ j, exists_universal_support_polynomial p (block_index r m) K (SevenIndexConstraint.weighted_sum_on_count_fibre j) ^ ex r j := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : WittVector p (Pol_101 K (block_index r m)),
      Y = WittVector.map C c' * subset_polynomial * exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.com_108 := ⟨_, rfl⟩
  have hsplit : eval_witt_bivariate p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
      WittVector.map C c' * witt_lift_of_constraints p K r m
          (witt_constraint_polynomials_1 p K r (arithmetic_growth_bound q m) g₀ θ s₀ n₀ M) 1 + Y := by
    have h1 : WittVector.map (C : K →+* Pol_101 K (block_index r m)) c' * WittVector.map C n₀ = 1 := by
      rw [← map_mul, hc', map_one]
    rw [witt_eval_factored_polynomial, hY, hPp]
    linear_combination (-eval_witt_bivariate p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0))) * h1
  have coefficient_linear_map_3 : ∀ t : WittVector p K, witt_weight_bound p K r m 1 1
      (exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.exists_common_polynomial_denominator - WittVector.map C t * exists_universal_support_polynomial p
          (block_index r m) K SevenIndexConstraint.auxiliary_variable_polynomial_transform) := fun t => by
    have h := (hU SevenIndexConstraint.exists_common_polynomial_denominator).fg_adjoin_and_is_transcendence_basis hW hω zero_le_one (by norm_num)
      ((witt_weight_bound.const hW hω t).mul hW hω le_rfl zero_le_one (hU SevenIndexConstraint.auxiliary_variable_polynomial_transform))
    exact h.mono (by norm_num)
  have hy : ∀ v, witt_weight_bound p K r m 1 q (witt_block_coordinate p K r m g₀ θ v) := fun v => by
    have h := (witt_weight_bound.const (r := r) (m := m) hW hω g₀).mul hW hω le_rfl
      (mul_nonneg (Nat.cast_nonneg _) zero_le_one)
      (witt_weight_bound.witt_filtration_finset_prod hW hω zero_le_one (Finset.univ.erase v)
          (fun w => exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.exists_common_polynomial_denominator -
        WittVector.map C (θ w) * exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.auxiliary_variable_polynomial_transform) fun w _ => coefficient_linear_map_3 (θ w))
    unfold witt_block_coordinate
    refine h.mono ?_
    rw [zero_add, mul_one, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
        Fintype.card_fin]
    exact_mod_cast Nat.sub_le q 1
  have h_mem_1994 : witt_weight_bound p K r m 1 q (eval_witt_bivariate p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0))) := by
    rw [witt_denominator_relation]
    refine ((witt_weight_bound.const hW hω g₀).mul hW hω le_rfl (mul_nonneg (Nat.cast_nonneg _) zero_le_one)
      (witt_weight_bound.witt_filtration_finset_prod hW hω zero_le_one Finset.univ (fun u => exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.exists_common_polynomial_denominator -
        WittVector.map C (θ u) * exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.auxiliary_variable_polynomial_transform) fun u _ =>
            coefficient_linear_map_3 (θ u))).mono (le_of_eq ?_)
    simp
  have h_loc_6951 : witt_weight_bound p K r m 1 (((r : ℝ) ^ 2 + 1) * r ^ 2) subset_polynomial := by
    rw [hPp]
    have h := witt_weight_bound.witt_filtration_finset_prod (p := p) (K := K) (r := r) (m := m) hW hω
        (by positivity : (0 : ℝ) ≤ (r : ℝ) ^ 2)
      Finset.univ (fun j => exists_universal_support_polynomial p (block_index r m) K (SevenIndexConstraint.weighted_sum_on_count_fibre j) ^ ex r j) fun j _ =>
        ((hU _).pow hW hω zero_le_one (ex r j)).mono (by
          rw [mul_one]
          exact_mod_cast (exp_div_mem_ball (by omega) j).2)
    refine h.mono (le_of_eq ?_)
    simp
  have h_exists_169 : witt_weight_bound p K r m 1 (((r : ℝ) ^ 2 + 1) * r ^ 2 + 1) Y := by
    rw [hY]
    refine (((witt_weight_bound.const hW hω c').mul hW hω le_rfl hS0 h_loc_6951).mul hW hω
        (by positivity) zero_le_one
      (hU SevenIndexConstraint.com_108)).mono (le_of_eq ?_)
    ring
  have hrel : witt_weight_bound p K r m 1 (q + ((r : ℝ) ^ 2 + 1) * r ^ 2 + 1)
      (witt_lift_of_constraints p K r m (witt_constraint_polynomials_1 p K r (arithmetic_growth_bound q m) g₀ θ s₀ n₀ M) 1) := by
    rw [witt_eval_factored_polynomial, ← hPp]
    refine (((witt_weight_bound.const hW hω n₀).mul hW hω le_rfl tan_101 h_mem_1994).fg_adjoin_and_is_transcendence_basis hW hω (by positivity)
        (by positivity)
      (h_loc_6951.mul hW hω hS0 zero_le_one (hU SevenIndexConstraint.com_108))).mono ?_
    exact max_le (by linarith) (by linarith)
  choose w hw1 exists_norm_reduction h_le_4175 using fun v => exists_witt_truncated_factor (r := r) (m := m) hInv
      (witt_block_coordinate p K r m g₀ θ v)
  have h_mem_978 : ∀ v j, witt_block_coordinate p K r m g₀ θ v ∈ relation_witt_subring p K r m
      (mv_polynomial_coordinate_condition.constant_arity_term r m (SevenIndexConstraint.weighted_sum_on_count_fibre j)) :=
    fun v j => Subring.mul_mem _ (constant_mem_relation_subring _ g₀)
        (Subring.prod_mem _ fun u _ => Subring.sub_mem _
      (universal_polynomial_mem_witt_subring (by intro h; cases h))
          (Subring.mul_mem _ (constant_mem_relation_subring _ _) (universal_polynomial_mem_witt_subring (by intro h; cases h))))
  have scaled_root_bound : ∀ v, ∃ R, R ∈ weight_filtration_1 p (block_index r m) K 1
      ((((m : ℝ) + 1) * q + weight_factor q r m) * polynomial_index_count s l m) ∧
      (witt_block_coordinate p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * polynomial_index_count s l m)) * ev K _
          (binary_witt_lift_1 p K r m) P -
          disjoint_average_norm_dist_bounds p (block_index r m) K (seven_index_polynomial K r) ^ number_field_size_bound_1 s l m * R ∈
        witt_relation_span p K r m k (witt_constraint_polynomials_1 p K r (arithmetic_growth_bound q m) g₀ θ s₀ n₀ M) *
          weight_filtration_1 p (block_index r m) K 1 ((weight_factor q r m + m * q + (m + 1) * q) * polynomial_index_count s l m) := by
    intro v
    have h_le_6593 : (0 : ℝ) ≤ ((m : ℝ) + 1) * q := by positivity
    have hc : (witt_block_coordinate p K r m g₀ θ v).coeff 0 ^ (m + 1) ∈
        weight_filtration_1 p (block_index r m) K 1 (((m : ℝ) + 1) * q / p ^ m) := by
      have := pow_mem_weight_filtration_4 (hy v).coeff_zero_mem_weight_filtration (m + 1)
      rw [mul_div_assoc]
      push_cast at this
      exact this
    have hL := ((witt_weight_bound.witt_weight_bound_teichmuller hW hω h_le_6593 hc).mul hW hω h_le_6593 zero_le_one (hU SevenIndexConstraint.auxiliary_variable_polynomial_transform)).mono
      (show ((m : ℝ) + 1) * q + 1 ≤ weight_factor q r m by unfold weight_factor; nlinarith)
    have hwc : witt_weight_bound p K r m 1 (m * q) (w v) := exists_norm_reduction v q tan_101 (hy v)
    have h_le_5722 := h_exists_169.mul hW hω (by positivity) (by positivity) hwc
    have hX2 := (((witt_weight_bound.const hW hω (θ v)).mul hW hω le_rfl h_le_3902 hL).add hW hω (by linarith)
        (by positivity)
      h_le_5722).mono (max_le (by linarith) (by unfold weight_factor; nlinarith))
    have double_block_equiv_1 := (((witt_weight_bound.const hW hω c').mul hW hω le_rfl (by positivity) hrel).mul hW hω
        (by positivity)
      (by positivity) hwc).mono (show 0 + (q + ((r : ℝ) ^ 2 + 1) * r ^ 2 + 1) + m * q ≤
          weight_factor q r m by
        unfold weight_factor; nlinarith)
    have h1 := hRoot p K r m k q g₀ θ v (witt_constraint_polynomials_1 p K r (arithmetic_growth_bound q m) g₀ θ s₀ n₀ M) 1 c' Y
        (w v) P N₀
      (polynomial_index_count s l m) (weight_factor q r m) (m * q) (hw1 v) hsplit hhom hN h_loc_18474 h_le_3902
          (by positivity) hL hX2 hwc
    have hcF : ∀ j, (witt_block_coordinate p K r m g₀ θ v).coeff 0 ^ (m + 1) ∈
        supported K {x : RelationTerm (block_index r m) | x ≠ mv_polynomial_coordinate_condition.constant_arity_term r m (SevenIndexConstraint.weighted_sum_on_count_fibre j)} := fun j =>
      Subalgebra.pow_mem _ (mem_witt_subring_iff_1.1 (h_mem_978 v j) 0) _
    have h_le_8086 : ∀ j, WittVector.teichmuller p ((witt_block_coordinate p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
        exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.auxiliary_variable_polynomial_transform ∈ relation_witt_subring p K r m
                (mv_polynomial_coordinate_condition.constant_arity_term r m (SevenIndexConstraint.weighted_sum_on_count_fibre j)) := fun j =>
      Subring.mul_mem _ (teichmuller_mem_relation_subring (hcF j)) (universal_polynomial_mem_witt_subring (by intro h; cases h))
    generalize WittVector.teichmuller p ((witt_block_coordinate p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
      exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.auxiliary_variable_polynomial_transform = L at h1 hL hX2 h_le_8086
    generalize WittVector.map C c' * witt_lift_of_constraints p K r m
        (witt_constraint_polynomials_1 p K r (arithmetic_growth_bound q m) g₀ θ s₀ n₀ M) 1 *
      w v = E at h1 double_block_equiv_1
    have hei_109 := polynomial_expansion_condition_holds_1 p K (block_index r m) m 1 P
        ![L, WittVector.map C (θ v) * L + Y * w v] ![0, E]
      (weight_factor q r m) (polynomial_index_count s l m) h_le_3902 hω (fun i j hj => by
        fin_cases i
        · exact ⟨hL j hj, by simp⟩
        · exact ⟨hX2 j hj, double_block_equiv_1 j hj⟩) hPdeg
    have height_ratio_le : ∀ j, ∃ R, eval_polynomial_on_witt_lifts p K m P ![L, WittVector.map C (θ v) * L + Y * w v] ![0, E] =
        idempotent_block_polynomial p K r m (SevenIndexConstraint.weighted_sum_on_count_fibre j) ^ ((ex r j - 1) * number_field_size_bound_1 s l m) * R := by
      intro j
      by_cases he : ex r j ≤ 1
      · exact ⟨_, by rw [Nat.sub_eq_zero_of_le he, zero_mul, pow_zero, one_mul]⟩
      replace he : 2 ≤ ex r j := by omega
      have h_loc_19236 : Y * w v = exists_universal_support_polynomial p (block_index r m) K (SevenIndexConstraint.weighted_sum_on_count_fibre j) ^ ex r j *
          (WittVector.map C c' * (∏ j' ∈ Finset.univ.erase j,
              exists_universal_support_polynomial p (block_index r m) K (SevenIndexConstraint.weighted_sum_on_count_fibre j') ^ ex r j') *
            exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.com_108 * w v) := by
        rw [hY, hPp, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        ring
      rw [h_loc_19236]
      have h_loc_18499 : WittVector.map C c' * (∏ j' ∈ Finset.univ.erase j,
          exists_universal_support_polynomial p (block_index r m) K (SevenIndexConstraint.weighted_sum_on_count_fibre j') ^ ex r j') *
          exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.com_108 * w v ∈ relation_witt_subring p K r m
                  (mv_polynomial_coordinate_condition.constant_arity_term r m (SevenIndexConstraint.weighted_sum_on_count_fibre j)) :=
        Subring.mul_mem _ (Subring.mul_mem _ (Subring.mul_mem _ (constant_mem_relation_subring _ c')
        (Subring.prod_mem _ fun j' hj' => Subring.pow_mem _ (universal_polynomial_mem_witt_subring (by
          intro h
          exact Finset.ne_of_mem_erase hj' (Sum.inr_injective h))) _))
        (universal_polynomial_mem_witt_subring (by intro h; cases h))) (h_le_4175 v _ (h_mem_978 v j))
      exact h_le_2504 p K r m (θ v) (ex r j) _ P (SevenIndexConstraint.weighted_sum_on_count_fibre j) _ _ _ _
        (hframe v (ex r j) (exp_div_mem_ball (by omega) j).1 (exp_div_mem_ball (by omega) j).2) (number_field_size_le he hl)
        fun i _ => ⟨not_mem_vars_of_relation_subring (h_le_8086 j) i, not_mem_vars_of_relation_subring h_loc_18499 i⟩
    generalize eval_polynomial_on_witt_lifts p K m P ![L, WittVector.map C (θ v) * L + Y * w v] ![0, E] = Q at h1 hei_109 height_ratio_le
    obtain ⟨R', hR'⟩ := h_loc_15176 p K r m (r ^ 2 + 1) (fun j => SevenIndexConstraint.weighted_sum_on_count_fibre j)
        (fun j => (ex r j - 1) * number_field_size_bound_1 s l m)
      Q (fun a b h => Sum.inr_injective h) height_ratio_le
    have h_loc_12151 := weight_filtration_polynomial_bound _ _ Finset.univ hei_109 hR'
    refine ⟨((witt_block_coordinate p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * polynomial_index_count s l m - N₀) * R',
      mem_weight_filtration_mono_2 (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 hc _) h_loc_12151) ?_, ?_⟩
    · have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
      have hE : ((p ^ m * polynomial_index_count s l m - N₀ : ℕ) : ℝ) ≤ (p : ℝ) ^ m * polynomial_index_count s l m := by
        exact_mod_cast Nat.sub_le _ _
      have h2 : ((p ^ m * polynomial_index_count s l m - N₀ : ℕ) : ℝ) * (((m : ℝ) + 1) * q / p ^ m) ≤
          ((m : ℝ) + 1) * q * polynomial_index_count s l m :=
        calc _ ≤ ((p : ℝ) ^ m * polynomial_index_count s l m) * (((m : ℝ) + 1) * q / p ^ m) :=
              mul_le_mul_of_nonneg_right hE (by positivity)
          _ = ((m : ℝ) + 1) * q * polynomial_index_count s l m := by field_simp
      nlinarith
    · rw [show disjoint_average_norm_dist_bounds p (block_index r m) K (seven_index_polynomial K r) ^ number_field_size_bound_1 s l m *
          (((witt_block_coordinate p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * polynomial_index_count s l m - N₀) * R') =
          ((witt_block_coordinate p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * polynomial_index_count s l m - N₀) * Q by
        rw [hR', seven_polynomial_norm_pow]
        ring]
      exact h1
  choose R h_loc_23105 h_mem_1190 using scaled_root_bound
  have hg' : semilinear_degree_transfer p K m g₀ ≠ 0 := (hg₀.map (semilinear_degree_transfer p K m)).ne_zero
  have h_loc_10794 : Function.Injective fun v => semilinear_degree_transfer p K m (θ v) :=
      fun a b h => hθ (iterateFrobenius_inj K p m h)
  have h_loc_3159 : 2 * (lifting_degree_bound q s l m : ℝ) + 2 * (weight_factor q r m + (m + 1) * q) * polynomial_index_count s l m ≤
      polynomial_complexity_bound_1 q r s l m κ := by
    have h : ((2 * lifting_degree_bound q s l m + (8 * q + 2 * r ^ 4 + 2 * r ^ 2 + 2) * arithmetic_degree_bound_4 s l m : ℕ) : ℝ) ≤
        polynomial_complexity_bound_1 q r s l m κ := by exact_mod_cast norm_sq_estimate (s := s) (l := l) (m := m) (κ := κ) hq hr
    have hC : (arithmetic_degree_bound_4 s l m : ℝ) = (m + 1) * polynomial_index_count s l m := by
      unfold arithmetic_degree_bound_4
      push_cast
      ring
    push_cast at h
    rw [hC] at h
    unfold weight_factor
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    nlinarith [mul_nonneg (mul_nonneg tan_101 (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)) hD0,
      mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (r : ℝ) ^ 4 + 2 * r ^ 2 + 2) hm0) hD0]
  have h_le_4055 : 1 ≤ weight_factor q r m := by
    unfold weight_factor
    nlinarith [mul_nonneg hm0 tan_101]
  have hK0 : (0 : ℝ) ≤ lifting_degree_bound q s l m := Nat.cast_nonneg _
  set Z := (Submodule.span K {disjoint_average_norm_dist_bounds p (block_index r m) K (seven_index_polynomial K r) ^ number_field_size_bound_1 s l m} ⊔
    witt_relation_span p K r m k (witt_constraint_polynomials_1 p K r (arithmetic_growth_bound q m) g₀ θ s₀ n₀ M)) *
      weight_filtration_1 p (block_index r m) K 1 (polynomial_complexity_bound_1 q r s l m κ : ℝ) with int_109
  have h_loc_2342 : ∀ {x : Pol_101 K (block_index r m)} {γ : ℝ}, γ ≤ polynomial_complexity_bound_1 q r s l m κ →
      x ∈ witt_relation_span p K r m k (witt_constraint_polynomials_1 p K r (arithmetic_growth_bound q m) g₀ θ s₀ n₀ M) * weight_filtration_1 p
          (block_index r m) K 1 γ →
        x ∈ Z := fun hγ hx =>
    SetLike.le_def.1 (mul_le_mul' le_sup_right fun y hy => mem_weight_filtration_mono_2 hy hγ) hx
  have h_loc_14229 : ∀ {x : Pol_101 K (block_index r m)} {γ : ℝ}, γ ≤ polynomial_complexity_bound_1 q r s l m κ →
      x ∈ weight_filtration_1 p (block_index r m) K 1 γ →
      disjoint_average_norm_dist_bounds p (block_index r m) K (seven_index_polynomial K r) ^ number_field_size_bound_1 s l m * x ∈ Z := fun hγ hx =>
    Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
        (mem_weight_filtration_mono_2 hx hγ)
  have h_loc_22438 : ev K _ (binary_witt_lift_1 p K r m) P ∈ weight_filtration_1 p (block_index r m) K 1 (polynomial_index_count s l m) := by
    have h := polynomial_substitution_law p K (block_index r m) m 1 2 (binary_witt_lift_1 p K r m) 1
        (polynomial_index_count s l m) P zero_le_one hω
      (fun i j hj => by
        fin_cases i
        · simpa [binary_witt_lift_1] using hU SevenIndexConstraint.auxiliary_variable_polynomial_transform j hj
        · simpa [binary_witt_lift_1] using hU SevenIndexConstraint.exists_common_polynomial_denominator j hj) hPdeg
    rwa [one_mul] at h
  have hmono : ∀ i ≤ lifting_degree_bound q s l m, (idempotent_block_polynomial p K r m SevenIndexConstraint.left_index_constraint ^ i *
      idempotent_block_polynomial p K r m SevenIndexConstraint.right_index_constraint ^ (lifting_degree_bound q s l m - i)) *
        (idempotent_block_polynomial p K r m SevenIndexConstraint.auxiliary_variable_polynomial_transform ^ i * idempotent_block_polynomial p K r m SevenIndexConstraint.exists_common_polynomial_denominator ^ (lifting_degree_bound q s l m - i)) *
          ev K _ (binary_witt_lift_1 p K r m) P ∈ Z := by
    intro i hi
    obtain ⟨hh, h_loc_12741, hsum⟩ := h_loc_22416 K q (arithmetic_degree_bound_4 s l m) (lifting_degree_bound q s l m) (semilinear_degree_transfer p K m g₀)
      (fun v => semilinear_degree_transfer p K m (θ v)) hq hg' h_loc_10794 (mul_degree_le_lifting_degree hl)
          (X 0 ^ i * X 1 ^ (lifting_degree_bound q s l m - i)) (by
        have := (isHomogeneous_X_pow (R := K) (0 : Fin 2) i).mul
            (isHomogeneous_X_pow (1 : Fin 2) (lifting_degree_bound q s l m - i))
        rwa [Nat.add_sub_cancel' hi] at this)
    have h_loc_16210 : idempotent_block_polynomial p K r m SevenIndexConstraint.auxiliary_variable_polynomial_transform ^ i * idempotent_block_polynomial p K r m SevenIndexConstraint.exists_common_polynomial_denominator ^ (lifting_degree_bound q s l m - i) =
        ∑ v, disjoint_average_norm_dist_bounds p (block_index r m) K (aeval ![X SevenIndexConstraint.auxiliary_variable_polynomial_transform, X SevenIndexConstraint.exists_common_polynomial_denominator] (hh v)) *
          (witt_block_coordinate p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * polynomial_index_count s l m)) := by
      have h := congrArg (fun f => disjoint_average_norm_dist_bounds p (block_index r m) K
          (aeval ![X SevenIndexConstraint.auxiliary_variable_polynomial_transform, X SevenIndexConstraint.exists_common_polynomial_denominator] f)) hsum
      simp only [map_pow, map_sum, map_mul, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
          witt_semilinear_transfer] at h
      rw [idempotent_block_polynomial, idempotent_block_polynomial, h]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← pow_mul, arithmetic_degree_bound_4]
    have hμ : idempotent_block_polynomial p K r m SevenIndexConstraint.left_index_constraint ^ i * idempotent_block_polynomial p K r m
        SevenIndexConstraint.right_index_constraint ^ (lifting_degree_bound q s l m - i) ∈
        weight_filtration_1 p (block_index r m) K 1 (lifting_degree_bound q s l m) := by
      refine mem_weight_filtration_mono_2 (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 (generator_mem_weight_filtration_1 1 SevenIndexConstraint.left_index_constraint) i)
        (pow_mem_weight_filtration_4 (generator_mem_weight_filtration_1 1 SevenIndexConstraint.right_index_constraint) _)) (le_of_eq ?_)
      simp [Nat.cast_sub hi]
    rw [h_loc_16210, Finset.mul_sum, Finset.sum_mul]
    refine Z.sum_mem fun v _ => ?_
    have h_loc_13423 := norm_auxiliary_substitution (p := p) (r := r) (m := m) (h_loc_12741 v)
    have h_mem_2197 : disjoint_average_norm_dist_bounds p (block_index r m) K (aeval ![X SevenIndexConstraint.auxiliary_variable_polynomial_transform, X SevenIndexConstraint.exists_common_polynomial_denominator] (hh v)) ∈
        weight_filtration_1 p (block_index r m) K 1 (lifting_degree_bound q s l m) :=
      mem_weight_filtration_mono_2 h_loc_13423 (by exact_mod_cast Nat.sub_le _ _)
    rw [show (idempotent_block_polynomial p K r m SevenIndexConstraint.left_index_constraint ^ i * idempotent_block_polynomial p K r m
        SevenIndexConstraint.right_index_constraint ^ (lifting_degree_bound q s l m - i)) *
        (disjoint_average_norm_dist_bounds p (block_index r m) K (aeval ![X SevenIndexConstraint.auxiliary_variable_polynomial_transform, X SevenIndexConstraint.exists_common_polynomial_denominator] (hh v)) *
          (witt_block_coordinate p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * polynomial_index_count s l m))) *
            ev K _ (binary_witt_lift_1 p K r m) P =
        disjoint_average_norm_dist_bounds p (block_index r m) K (seven_index_polynomial K r) ^ number_field_size_bound_1 s l m *
          ((idempotent_block_polynomial p K r m SevenIndexConstraint.left_index_constraint ^ i * idempotent_block_polynomial p K r m
              SevenIndexConstraint.right_index_constraint ^ (lifting_degree_bound q s l m - i)) *
            disjoint_average_norm_dist_bounds p (block_index r m) K (aeval ![X SevenIndexConstraint.auxiliary_variable_polynomial_transform, X SevenIndexConstraint.exists_common_polynomial_denominator] (hh v)) * R v) +
        (disjoint_average_norm_dist_bounds p (block_index r m) K (aeval ![X SevenIndexConstraint.auxiliary_variable_polynomial_transform, X SevenIndexConstraint.exists_common_polynomial_denominator] (hh v)) *
          (idempotent_block_polynomial p K r m SevenIndexConstraint.left_index_constraint ^ i * idempotent_block_polynomial p K r m
              SevenIndexConstraint.right_index_constraint ^ (lifting_degree_bound q s l m - i))) *
          ((witt_block_coordinate p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * polynomial_index_count s l m)) *
              ev K _ (binary_witt_lift_1 p K r m) P -
            disjoint_average_norm_dist_bounds p (block_index r m) K (seven_index_polynomial K r) ^ number_field_size_bound_1 s l m * R v) by ring]
    refine Z.add_mem (h_loc_14229 ?_ (mul_mem_weight_filtration_add_2 (mul_mem_weight_filtration_add_2 hμ h_mem_2197) (h_loc_23105 v)))
        (h_loc_2342 ?_ (mul_mem_weight_filtration_add_1 (h_mem_1190 v) (mul_mem_weight_filtration_add_2 h_mem_2197 hμ)))
    · nlinarith [mul_nonneg (add_nonneg h_le_3902 (by positivity : (0 : ℝ) ≤ ((m : ℝ) + 1) * q)) hD0]
    · nlinarith [mul_nonneg (add_nonneg h_le_3902 (by positivity : (0 : ℝ) ≤ ((m : ℝ) + 1) * q)) hD0,
        mul_nonneg (by unfold weight_factor; nlinarith : (0 : ℝ) ≤
                         weight_factor q r m + q - m * q + (m + 1) * q) hD0]
  obtain ⟨ArithmeticCompatibility, h_ne_zero_1086⟩ : ∃ ArithmeticCompatibility : Pol_101 K (block_index r m), ArithmeticCompatibility =
      idempotent_block_polynomial p K r m SevenIndexConstraint.left_index_constraint * idempotent_block_polynomial p K r m SevenIndexConstraint.auxiliary_variable_polynomial_transform +
      idempotent_block_polynomial p K r m SevenIndexConstraint.right_index_constraint * idempotent_block_polynomial p K r m SevenIndexConstraint.exists_common_polynomial_denominator := ⟨_, rfl⟩
  have hLK : ArithmeticCompatibility ^ lifting_degree_bound q s l m * ev K _ (binary_witt_lift_1 p K r m) P ∈ Z := by
    rw [h_ne_zero_1086, add_pow, Finset.sum_mul]
    refine Z.sum_mem fun i hi => ?_
    have hi' : i ≤ lifting_degree_bound q s l m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [show (idempotent_block_polynomial p K r m SevenIndexConstraint.left_index_constraint * idempotent_block_polynomial p K r m SevenIndexConstraint.auxiliary_variable_polynomial_transform) ^ i *
        (idempotent_block_polynomial p K r m SevenIndexConstraint.right_index_constraint * idempotent_block_polynomial p K r m SevenIndexConstraint.exists_common_polynomial_denominator) ^ (lifting_degree_bound q s l m - i) *
          ((lifting_degree_bound q s l m).choose i : Pol_101 K (block_index r m)) * ev K _ (binary_witt_lift_1 p K r m) P =
        (lifting_degree_bound q s l m).choose i • ((idempotent_block_polynomial p K r m SevenIndexConstraint.left_index_constraint ^ i *
          idempotent_block_polynomial p K r m SevenIndexConstraint.right_index_constraint ^ (lifting_degree_bound q s l m - i)) *
            (idempotent_block_polynomial p K r m SevenIndexConstraint.auxiliary_variable_polynomial_transform ^ i * idempotent_block_polynomial p K r m SevenIndexConstraint.exists_common_polynomial_denominator ^ (lifting_degree_bound q s l m - i)) *
              ev K _ (binary_witt_lift_1 p K r m) P) by rw [nsmul_eq_mul]; ring]
    exact nsmul_mem (hmono i hi') _
  have h4 : ArithmeticCompatibility - C (semilinear_degree_transfer p K m M) ∈ witt_relation_span p K r m k
      (witt_constraint_polynomials_1 p K r (arithmetic_growth_bound q m) g₀ θ s₀ n₀ M) := by
    rw [h_ne_zero_1086, ← norm_semilinear_map]
    exact polynomial_coordinate_theorem p K r m k _ 4 val_151
  have h_mem_1232 : ArithmeticCompatibility ∈ weight_filtration_1 p (block_index r m) K 1 2 := by
    rw [h_ne_zero_1086]
    refine add_mem (mem_weight_filtration_mono_2 (mul_mem_weight_filtration_add_2 (generator_mem_weight_filtration_1 1 _) (generator_mem_weight_filtration_1 1 _)) ?_)
      (mem_weight_filtration_mono_2 (mul_mem_weight_filtration_add_2 (generator_mem_weight_filtration_1 1 _) (generator_mem_weight_filtration_1 1 _)) ?_) <;> norm_num
  have h_loc_24468 : (∑ i ∈ Finset.range (lifting_degree_bound q s l m),
      ArithmeticCompatibility ^ i * C (semilinear_degree_transfer p K m M) ^ (lifting_degree_bound q s l m - 1 - i)) ∈
      weight_filtration_1 p (block_index r m) K 1 (2 * lifting_degree_bound q s l m) := by
    refine Submodule.sum_mem _ fun i hi =>
        mem_weight_filtration_mono_2 (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 h_mem_1232 i) (pow_mem_weight_filtration_4 (constant_mem_weight_filtration _) _)) ?_
    have : (i : ℝ) ≤ lifting_degree_bound q s l m := by exact_mod_cast (Finset.mem_range.1 hi).le
    rw [mul_zero, add_zero]
    linarith
  have h_le_350 : C (semilinear_degree_transfer p K m M) ^ lifting_degree_bound q s l m * ev K _ (binary_witt_lift_1 p K r m) P ∈ Z := by
    rw [show C (semilinear_degree_transfer p K m M) ^ lifting_degree_bound q s l m * ev K _ (binary_witt_lift_1 p K r m) P =
        ArithmeticCompatibility ^ lifting_degree_bound q s l m * ev K _ (binary_witt_lift_1 p K r m) P - (ArithmeticCompatibility - C (semilinear_degree_transfer p K m M)) *
          ((∑ i ∈ Finset.range (lifting_degree_bound q s l m),
              ArithmeticCompatibility ^ i * C (semilinear_degree_transfer p K m M) ^ (lifting_degree_bound q s l m - 1 - i)) *
            ev K _ (binary_witt_lift_1 p K r m) P) by
      linear_combination (ev K _ (binary_witt_lift_1 p K r m) P) *
          (geom_sum₂_mul ArithmeticCompatibility (C (semilinear_degree_transfer p K m M)) (lifting_degree_bound q s l m))]
    refine Z.sub_mem hLK (h_loc_2342 ?_ (Submodule.mul_mem_mul h4 (mul_mem_weight_filtration_add_2 h_loc_24468 h_loc_22438)))
    nlinarith [mul_le_mul_of_nonneg_right
        (show (1 : ℝ) ≤ 2 * (weight_factor q r m + (m + 1) * q) by nlinarith) hD0]
  have h_le_2318 : semilinear_degree_transfer p K m M ^ lifting_degree_bound q s l m ≠ 0 := pow_ne_zero _ (hM.map (semilinear_degree_transfer p K m)).ne_zero
  rw [show ev K _ (binary_witt_lift_1 p K r m) P = (semilinear_degree_transfer p K m M ^ lifting_degree_bound q s l m)⁻¹ •
      (C (semilinear_degree_transfer p K m M) ^ lifting_degree_bound q s l m * ev K _ (binary_witt_lift_1 p K r m) P) by
    rw [← C_pow, C_mul', inv_smul_smul₀ h_le_2318]]
  exact Z.smul_mem _ h_le_350

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition
