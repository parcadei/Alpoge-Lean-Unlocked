import P.ComapTrivialOrDiscrete_M85428

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm w_arith.AllDegreesForm_1
open w_arith.ridout_form_condition (bivariate_coordinate_polynomial)
open w_arith.ridout_form_condition.NaturalScalarFamilyCondition (witt_atlas_condition polynomial_relation_hypothesis_3 polynomial_expansion_condition eval_polynomial_on_witt_lifts semilinear_degree_transfer)

namespace PolynomialSubstitution_16

section Degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

variable (p K r m) in
def witt_weight_bound (ω : SevenIndexConstraint r → ℝ) (lam : ℝ) (x : WittVector p (Pol_101 K (block_index r m))) : Prop :=
  ∀ j ≤ m, x.coeff j ∈ weight_filtration_1 p (block_index r m) K ω (lam * p ^ j / p ^ m)

theorem mem_weight_filtration_mono_2 {ω : SevenIndexConstraint r → ℝ} {γ γ' : ℝ} {Q : Pol_101 K (block_index r m)}
    (h : Q ∈ weight_filtration_1 p (block_index r m) K ω γ)
    (hγ : γ ≤ γ') : Q ∈ weight_filtration_1 p (block_index r m) K ω γ' :=
  mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 h a ha).trans hγ

theorem witt_weight_bound.mono {ω : SevenIndexConstraint r → ℝ} {lam h_loc_24045 : ℝ} {x : WittVector p (Pol_101 K (block_index r m))}
    (h : witt_weight_bound p K r m ω lam x) (hle : lam ≤ h_loc_24045) : witt_weight_bound p K r m ω h_loc_24045 x := fun j hj =>
  mem_weight_filtration_mono_2 (h j hj) (by gcongr)

variable {ω : SevenIndexConstraint r → ℝ}

theorem witt_weight_bound.mul (hW : polynomial_relation_hypothesis_3) (hω : ∀ l, 0 ≤ ω l) {lam mu : ℝ}
    {x y : WittVector p (Pol_101 K (block_index r m))}
    (homogeneous_pred : 0 ≤ lam) (h_loc_24055 : 0 ≤ mu) (hx : witt_weight_bound p K r m ω lam x) (hy : witt_weight_bound p K r m ω mu y) :
    witt_weight_bound p K r m ω (lam + mu) (x * y) := fun j hj =>
  ((hW p K (block_index r m) m ω hω).1 x y lam mu homogeneous_pred h_loc_24055 hx hy j hj).1

theorem witt_weight_bound.add (hW : polynomial_relation_hypothesis_3) (hω : ∀ l, 0 ≤ ω l) {lam mu : ℝ}
    {x y : WittVector p (Pol_101 K (block_index r m))}
    (homogeneous_pred : 0 ≤ lam) (h_loc_24055 : 0 ≤ mu) (hx : witt_weight_bound p K r m ω lam x) (hy : witt_weight_bound p K r m ω mu y) :
    witt_weight_bound p K r m ω (max lam mu) (x + y) := fun j hj =>
  ((hW p K (block_index r m) m ω hω).1 x y lam mu homogeneous_pred h_loc_24055 hx hy j hj).2.1

theorem witt_weight_bound.fg_adjoin_and_is_transcendence_basis (hW : polynomial_relation_hypothesis_3) (hω : ∀ l, 0 ≤ ω l) {lam mu : ℝ}
    {x y : WittVector p (Pol_101 K (block_index r m))}
    (homogeneous_pred : 0 ≤ lam) (h_loc_24055 : 0 ≤ mu) (hx : witt_weight_bound p K r m ω lam x) (hy : witt_weight_bound p K r m ω mu y) :
    witt_weight_bound p K r m ω (max lam mu) (x - y) := fun j hj =>
  ((hW p K (block_index r m) m ω hω).1 x y lam mu homogeneous_pred h_loc_24055 hx hy j hj).2.2

theorem witt_weight_bound.const (hW : polynomial_relation_hypothesis_3) (hω : ∀ l, 0 ≤ ω l) (c : WittVector p K) :
    witt_weight_bound p K r m ω 0 (WittVector.map C c) := fun j _ => by
  simpa using (hW p K (block_index r m) m ω hω).2.2.1 c j

theorem witt_weight_bound.exists_universal_support_polynomial (hW : polynomial_relation_hypothesis_3) (hω : ∀ l, 0 ≤ ω l) (l : SevenIndexConstraint r) :
    witt_weight_bound p K r m ω (ω l) (exists_universal_support_polynomial p (block_index r m) K l) :=
  (hW p K (block_index r m) m ω hω).2.2.2 l rfl

theorem witt_weight_bound.witt_weight_bound_teichmuller (hW : polynomial_relation_hypothesis_3) (hω : ∀ l, 0 ≤ ω l) {lam : ℝ} (homogeneous_pred : 0 ≤ lam)
    {c : Pol_101 K (block_index r m)}
    (hc : c ∈ weight_filtration_1 p (block_index r m) K ω (lam / p ^ m)) :
        witt_weight_bound p K r m ω lam (WittVector.teichmuller p c) :=
  (hW p K (block_index r m) m ω hω).2.1 c lam homogeneous_pred hc

omit [Fact p.Prime] in
theorem witt_weight_bound.coeff_zero_mem_weight_filtration {lam : ℝ} {x : WittVector p (Pol_101 K (block_index r m))}
    (h : witt_weight_bound p K r m ω lam x) :
    x.coeff 0 ∈ weight_filtration_1 p (block_index r m) K ω (lam / p ^ m) := by
  simpa using h 0 (Nat.zero_le m)

theorem witt_weight_bound.pow (hW : polynomial_relation_hypothesis_3) (hω : ∀ l, 0 ≤ ω l) {lam : ℝ} (homogeneous_pred : 0 ≤ lam)
    {x : WittVector p (Pol_101 K (block_index r m))} (hx : witt_weight_bound p K r m ω lam x) (n : ℕ) :
    witt_weight_bound p K r m ω (n * lam) (x ^ n) := by
  induction n with
  | zero =>
    have h1 := witt_weight_bound.const (r := r) (m := m) hW hω (1 : WittVector p K)
    simpa using h1
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_one_mul]
    exact ih.mul hW hω (by positivity) homogeneous_pred hx

theorem witt_weight_bound.witt_filtration_finset_prod (hW : polynomial_relation_hypothesis_3) (hω : ∀ l, 0 ≤ ω l) {lam : ℝ} (homogeneous_pred : 0 ≤ lam) {ι : Type}
    (s : Finset ι) (f : ι → WittVector p (Pol_101 K (block_index r m)))
    (hf : ∀ i ∈ s, witt_weight_bound p K r m ω lam (f i)) :
    witt_weight_bound p K r m ω (s.card * lam) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 := witt_weight_bound.const (r := r) (m := m) hW hω (1 : WittVector p K)
    simpa using h1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ, add_one_mul,
        add_comm]
    exact (hf a (Finset.mem_insert_self a s)).mul hW hω homogeneous_pred (by positivity)
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

end Degrees

section Free
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

variable (r m) in
abbrev block_relation_term_2 : RelationTerm (block_index r m) := ⟨(SevenIndexConstraint.beta, 0), Nat.succ_pos m⟩

variable (p K r m) in
def block_witt_subring : Subring (WittVector p (Pol_101 K (block_index r m))) :=
  (WittVector.map (supported K {v : RelationTerm (block_index r m) | v ≠ block_relation_term_2 r m}).val.toRingHom).range

theorem mem_block_witt_subring_iff {x : WittVector p (Pol_101 K (block_index r m))} :
    x ∈ block_witt_subring p K r m ↔ ∀ j, x.coeff j ∈ supported K
        {v : RelationTerm (block_index r m) | v ≠ block_relation_term_2 r m} := by
  constructor
  · rintro ⟨x', rfl⟩ j
    rw [WittVector.map_coeff]
    exact (x'.coeff j).2
  · intro h
    refine ⟨WittVector.mk p fun j => ⟨x.coeff j, h j⟩, ?_⟩
    ext j
    simp [WittVector.map_coeff]

theorem distinguished_index_not_mem_vars {x : WittVector p (Pol_101 K (block_index r m))} (hx : x ∈ block_witt_subring p K r m)
    (j : ℕ) :
    block_relation_term_2 r m ∉ (x.coeff j).vars := fun h => by
  have := mem_supported.1 (mem_block_witt_subring_iff.1 hx j) (Finset.mem_coe.2 h)
  exact this rfl

theorem map_constant_mem_block_witt_subring (c : WittVector p K) :
    WittVector.map (C : K →+* Pol_101 K (block_index r m)) c ∈ block_witt_subring p K r m :=
  mem_block_witt_subring_iff.2 fun j => by
    rw [WittVector.map_coeff]
    exact Subalgebra.algebraMap_mem _ _

theorem support_polynomial_mem_block_subring {l : SevenIndexConstraint r} (hl : l ≠ SevenIndexConstraint.beta) :
    exists_universal_support_polynomial p (block_index r m) K l ∈ block_witt_subring p K r m :=
  mem_block_witt_subring_iff.2 fun j => by
    simp only [exists_universal_support_polynomial, WittVector.coeff_mk]
    split_ifs with h
    · exact (X_mem_supported (R := K)).2 fun he =>
          hl (congrArg (fun v : RelationTerm (block_index r m) => v.1.1) he)
    · exact zero_mem _

theorem teichmuller_mem_block_witt_subring {c : Pol_101 K (block_index r m)}
    (hc : c ∈ supported K {v : RelationTerm (block_index r m) | v ≠ block_relation_term_2 r m}) :
    WittVector.teichmuller p c ∈ block_witt_subring p K r m :=
  ⟨WittVector.teichmuller p ⟨c, hc⟩, by rw [WittVector.map_teichmuller]; rfl⟩

end Free

section Algebra
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem exists_scaled_log_approximation [CharP K p] (hInv : witt_atlas_condition) (y : WittVector p (Pol_101 K (block_index r m))) :
    ∃ w : WittVector p (Pol_101 K (block_index r m)),
      WittVector.truncate (m + 1) (y * w) =
        WittVector.truncate (m + 1) (WittVector.teichmuller p (y.coeff 0 ^ (m + 1))) ∧
      (∀ (ω : SevenIndexConstraint r → ℝ) (lam : ℝ), 0 ≤ lam → (∀ l, 0 ≤ ω l) → witt_weight_bound p K r m ω lam y →
        witt_weight_bound p K r m ω (m * lam) w) ∧
      (y ∈ block_witt_subring p K r m → w ∈ block_witt_subring p K r m) := by
  classical
  obtain ⟨w, h1, h2, h3⟩ := hInv p K (block_index r m) m y
  refine ⟨WittVector.mk p fun j => if j ≤ m then w.coeff j else 0, ?_, ?_, ?_⟩
  · have ht : WittVector.truncate (m + 1)
        (WittVector.mk p fun j => if j ≤ m then w.coeff j else 0) =
        WittVector.truncate (m + 1) w := by
      ext i
      simp [WittVector.coeff_truncate, Nat.lt_succ_iff.mp i.2]
    rw [map_mul, ht, ← map_mul, h1]
  · intro ω lam homogeneous_pred hω hy j hj
    simp only [WittVector.coeff_mk, hj, ↓reduceIte]
    exact h2 ω lam homogeneous_pred hω hy j hj
  · intro hy
    refine mem_block_witt_subring_iff.2 fun j => ?_
    simp only [WittVector.coeff_mk]
    split_ifs with hj
    · refine mem_supported.2 fun v wed_100 => ?_
      rintro rfl
      exact h3 (block_relation_term_2 r m) (fun i _ => distinguished_index_not_mem_vars hy i) j hj wed_100
    · exact zero_mem _

theorem witt_denominator_relation {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K) :
    eval_witt_bivariate p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
      WittVector.map C g₀ * ∏ u, (exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.exists_common_polynomial_denominator -
        WittVector.map C (θ u) * exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.auxiliary_variable_polynomial_transform) := by
  simp [eval_witt_bivariate, binary_witt_lift_1, eval₂_prod]

theorem witt_bivariate_product_formula {q : ℕ} (K' : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K) :
    witt_lift_of_constraints p K r m (witt_constraint_polynomials_1 p K r K' g₀ θ s₀ n₀ M) 0 =
      WittVector.map C s₀ ^ r * eval_witt_bivariate p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) -
        exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.beta ^ r * exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.exists_quartic_duplication_matrix := by
  rw [witt_denominator_relation]
  simp [witt_lift_of_constraints, witt_constraint_polynomials_1, witt_lift_of_bivariate_polynomial, eval₂_prod]

theorem witt_semilinear_transfer [CharP K p] {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (v : Fin q) :
    disjoint_average_norm_dist_bounds p (block_index r m) K (aeval ![X SevenIndexConstraint.auxiliary_variable_polynomial_transform, X SevenIndexConstraint.exists_common_polynomial_denominator]
            (bivariate_coordinate_polynomial (semilinear_degree_transfer p K m g₀) (fun w => semilinear_degree_transfer p K m (θ w)) v)) =
      (witt_block_coordinate p K r m g₀ θ v).coeff 0 ^ p ^ m := by
  have key : ∀ x : WittVector p (Pol_101 K (block_index r m)), x.coeff 0 ^ p ^ m =
      ((iterateFrobenius (Pol_101 K (block_index r m)) p m).comp WittVector.constantCoeff) x := fun x => by
    simp [iterateFrobenius_def]
  rw [key, witt_block_coordinate, map_mul, map_prod]
  simp [bivariate_coordinate_polynomial, semilinear_degree_transfer, iterateFrobenius_def, disjoint_average_norm_dist_bounds, map_prod]
  left
  refine Finset.prod_congr rfl fun x _ => ?_
  have hsub : ∀ a b : WittVector p (Pol_101 K (block_index r m)), (a - b).coeff 0 = a.coeff 0 - b.coeff 0 :=
    fun a b => map_sub WittVector.constantCoeff a b
  rw [hsub, WittVector.mul_coeff_zero, sub_pow_char_pow, mul_pow]
  simp [WittVector.map_coeff]

end Algebra

section Bounds
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m q : ℕ} {τ : SevenIndexConstraint r → ℝ}

theorem weight_bound_nonneg (hτ : ∀ l, 0 ≤ τ l) : 0 ≤ family_evaluation q r τ :=
  (hτ _).trans (le_max_left _ _)

theorem auxiliary_value_le_family_evaluation : τ SevenIndexConstraint.auxiliary_variable_polynomial_transform ≤ family_evaluation q r τ := le_max_left _ _

theorem denominator_le_family_evaluation : τ SevenIndexConstraint.exists_common_polynomial_denominator ≤ family_evaluation q r τ :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem index_sum_le_family_evaluation (hq : 1 ≤ q) :
    r * τ SevenIndexConstraint.beta + τ SevenIndexConstraint.exists_quartic_duplication_matrix ≤ q * family_evaluation q r τ := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h : (r * τ SevenIndexConstraint.beta + τ SevenIndexConstraint.exists_quartic_duplication_matrix) / q ≤ family_evaluation q r τ :=
    (le_max_right _ _).trans (le_max_right _ _)
  rw [div_le_iff₀ hq'] at h
  linarith

theorem universal_support_constraint (hW : polynomial_relation_hypothesis_3) (hτ : ∀ l, 0 ≤ τ l) (θ : WittVector p K) :
    witt_weight_bound p K r m τ (family_evaluation q r τ) (exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.exists_common_polynomial_denominator -
      WittVector.map C θ * exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.auxiliary_variable_polynomial_transform) := by
  have h := (witt_weight_bound.exists_universal_support_polynomial (p := p) (K := K) (m := m) hW hτ SevenIndexConstraint.exists_common_polynomial_denominator).fg_adjoin_and_is_transcendence_basis hW hτ (hτ _)
    (by simpa using hτ SevenIndexConstraint.auxiliary_variable_polynomial_transform) ((witt_weight_bound.const hW hτ θ).mul hW hτ le_rfl (hτ _)
        (witt_weight_bound.exists_universal_support_polynomial hW hτ SevenIndexConstraint.auxiliary_variable_polynomial_transform))
  refine h.mono (max_le denominator_le_family_evaluation ?_)
  simpa using auxiliary_value_le_family_evaluation

theorem witt_block_coordinate_weight (hW : polynomial_relation_hypothesis_3) (hτ : ∀ l, 0 ≤ τ l) (hq : 1 ≤ q)
    (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K) (v : Fin q) :
    witt_weight_bound p K r m τ (((q : ℝ) - 1) * family_evaluation q r τ) (witt_block_coordinate p K r m g₀ θ v) := by
  have hχ := weight_bound_nonneg (q := q) hτ
  have h := (witt_weight_bound.const (r := r) (m := m) hW hτ g₀).mul hW hτ le_rfl (by positivity)
    (witt_weight_bound.witt_filtration_finset_prod hW hτ hχ (Finset.univ.erase v) _ fun u _ => universal_support_constraint hW hτ (θ u))
  rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin,
    Nat.cast_sub hq, Nat.cast_one, zero_add] at h
  exact h

theorem eval_witt_bivariate_factorization (hW : polynomial_relation_hypothesis_3) (hτ : ∀ l, 0 ≤ τ l) (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K) :
    witt_weight_bound p K r m τ (q * family_evaluation q r τ)
        (eval_witt_bivariate p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0))) := by
  have hχ := weight_bound_nonneg (q := q) hτ
  have h := (witt_weight_bound.const (r := r) (m := m) hW hτ g₀).mul hW hτ le_rfl (by positivity)
    (witt_weight_bound.witt_filtration_finset_prod hW hτ hχ Finset.univ _ fun u _ => universal_support_constraint hW hτ (θ u))
  rw [Finset.card_univ, Fintype.card_fin, zero_add] at h
  rw [witt_denominator_relation]
  exact h

theorem block_polynomial_weight_bound (hW : polynomial_relation_hypothesis_3) (hτ : ∀ l, 0 ≤ τ l) (hq : 1 ≤ q) (c : WittVector p K) :
    witt_weight_bound p K r m τ (q * family_evaluation q r τ)
      (WittVector.map C c * exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.beta ^ r * exists_universal_support_polynomial p
          (block_index r m) K SevenIndexConstraint.exists_quartic_duplication_matrix) := by
  have hb : 0 ≤ (r : ℝ) * τ SevenIndexConstraint.beta := mul_nonneg (Nat.cast_nonneg _) (hτ _)
  have h := ((witt_weight_bound.const (r := r) (m := m) hW hτ c).mul hW hτ le_rfl hb
    ((witt_weight_bound.exists_universal_support_polynomial hW hτ SevenIndexConstraint.beta).pow hW hτ (hτ _) r)).mul hW hτ (by linarith) (hτ _)
      (witt_weight_bound.exists_universal_support_polynomial hW hτ SevenIndexConstraint.exists_quartic_duplication_matrix)
  exact h.mono (by linarith [index_sum_le_family_evaluation (τ := τ) hq])

theorem witt_scalar_mul_weight (hW : polynomial_relation_hypothesis_3) (hτ : ∀ l, 0 ≤ τ l) (hq : 1 ≤ q) (K' : ℕ)
    (c : WittVector p K)
    (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (s₀ n₀ M : WittVector p K) :
    witt_weight_bound p K r m τ (q * family_evaluation q r τ)
      (WittVector.map C c * witt_lift_of_constraints p K r m (witt_constraint_polynomials_1 p K r K' g₀ θ s₀ n₀ M) 0) := by
  have hχ : 0 ≤ (q : ℝ) * family_evaluation q r τ :=
      mul_nonneg (Nat.cast_nonneg _) (weight_bound_nonneg hτ)
  have hb : 0 ≤ (r : ℝ) * τ SevenIndexConstraint.beta := mul_nonneg (Nat.cast_nonneg _) (hτ _)
  rw [witt_bivariate_product_formula, ← map_pow]
  have h1 := (witt_weight_bound.const (r := r) (m := m) hW hτ (s₀ ^ r)).mul hW hτ le_rfl hχ
    (eval_witt_bivariate_factorization hW hτ g₀ θ)
  have h2 := ((witt_weight_bound.exists_universal_support_polynomial (p := p) (K := K) (m := m) hW hτ SevenIndexConstraint.beta).pow hW hτ
      (hτ _) r).mul hW hτ
    hb (hτ _) (witt_weight_bound.exists_universal_support_polynomial hW hτ SevenIndexConstraint.exists_quartic_duplication_matrix)
  have h3 := h1.fg_adjoin_and_is_transcendence_basis hW hτ (by linarith) (by linarith [hτ SevenIndexConstraint.exists_quartic_duplication_matrix]) h2
  have h4 := (witt_weight_bound.const (r := r) (m := m) hW hτ c).mul hW hτ le_rfl
      (le_max_of_le_left (by linarith)) h3
  refine h4.mono ?_
  rw [zero_add, zero_add]
  exact max_le le_rfl (index_sum_le_family_evaluation hq)

end Bounds

section Root
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m q : ℕ} {τ : SevenIndexConstraint r → ℝ}

theorem witt_product_weight_bound (hW : polynomial_relation_hypothesis_3) (hτ : ∀ l, 0 ≤ τ l) (hq : 1 ≤ q)
    {y w Y Z : WittVector p (Pol_101 K (block_index r m))} (θ : WittVector p K)
    (hy : witt_weight_bound p K r m τ (((q : ℝ) - 1) * family_evaluation q r τ) y)
    (hw : witt_weight_bound p K r m τ (m * (((q : ℝ) - 1) * family_evaluation q r τ)) w)
    (hY : witt_weight_bound p K r m τ (q * family_evaluation q r τ) Y)
    (int_109 : witt_weight_bound p K r m τ (q * family_evaluation q r τ) Z) :
    y.coeff 0 ^ (m + 1) ∈ weight_filtration_1 p (block_index r m) K τ
        ((m + 1) * (((q : ℝ) - 1) * family_evaluation q r τ) / p ^ m) ∧
    witt_weight_bound p K r m τ (((m + 1) * ((q : ℝ) - 1) + 1) * family_evaluation q r τ)
      (WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.auxiliary_variable_polynomial_transform) ∧
    witt_weight_bound p K r m τ (((m + 1) * ((q : ℝ) - 1) + 1) * family_evaluation q r τ)
      (WittVector.map C θ * (WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * exists_universal_support_polynomial p
          (block_index r m) K SevenIndexConstraint.auxiliary_variable_polynomial_transform) +
        Y * w) ∧
    witt_weight_bound p K r m τ (((m + 1) * ((q : ℝ) - 1) + 1) * family_evaluation q r τ) (Z * w) := by
  have hχ : 0 ≤ family_evaluation q r τ := weight_bound_nonneg hτ
  have tangent_size_one_of_height_axioms : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have h0 : 0 ≤ ((q : ℝ) - 1) * family_evaluation q r τ := mul_nonneg tangent_size_one_of_height_axioms hχ
  have h1 : 0 ≤ (m + 1 : ℝ) * (((q : ℝ) - 1) * family_evaluation q r τ) := mul_nonneg (by positivity) h0
  have h2 : 0 ≤ (m : ℝ) * (((q : ℝ) - 1) * family_evaluation q r τ) := mul_nonneg (by positivity) h0
  have h3 : 0 ≤ (q : ℝ) * family_evaluation q r τ := mul_nonneg (Nat.cast_nonneg _) hχ
  have hΛ : 0 ≤ ((m + 1) * ((q : ℝ) - 1) + 1) * family_evaluation q r τ :=
    mul_nonneg (by nlinarith) hχ
  have hc : y.coeff 0 ^ (m + 1) ∈ weight_filtration_1 p (block_index r m) K τ
      ((m + 1) * (((q : ℝ) - 1) * family_evaluation q r τ) / p ^ m) := by
    have := pow_mem_weight_filtration_4 hy.coeff_zero_mem_weight_filtration (m + 1)
    rw [mul_div_assoc]
    push_cast at this
    exact this
  have hL := (witt_weight_bound.witt_weight_bound_teichmuller hW hτ h1 hc).mul hW hτ h1 (hτ _) (witt_weight_bound.exists_universal_support_polynomial hW hτ SevenIndexConstraint.auxiliary_variable_polynomial_transform)
  have hL' : witt_weight_bound p K r m τ (((m + 1) * ((q : ℝ) - 1) + 1) * family_evaluation q r τ)
      (WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.auxiliary_variable_polynomial_transform) :=
    hL.mono (by nlinarith [auxiliary_value_le_family_evaluation (q := q) (τ := τ)])
  have h_le_5722 := hY.mul hW hτ h3 h2 hw
  have h_loc_4923 := int_109.mul hW hτ h3 h2 hw
  have h_mem_679 := (witt_weight_bound.const (r := r) (m := m) hW hτ θ).mul hW hτ le_rfl hΛ hL'
  refine ⟨hc, hL', ?_, h_loc_4923.mono (le_of_eq (by ring))⟩
  refine (h_mem_679.add hW hτ (by linarith) (by linarith) h_le_5722).mono ?_
  rw [zero_add]
  exact max_le le_rfl (le_of_eq (by ring))

theorem witt_weight_estimate (hW : polynomial_relation_hypothesis_3) (h_arg_2804 : polynomial_expansion_condition) (hτ : ∀ l, 0 ≤ τ l) (hq : 1 ≤ q)
    {y w Y Z : WittVector p (Pol_101 K (block_index r m))} (θ : WittVector p K)
    (hy : witt_weight_bound p K r m τ (((q : ℝ) - 1) * family_evaluation q r τ) y)
    (hw : witt_weight_bound p K r m τ (m * (((q : ℝ) - 1) * family_evaluation q r τ)) w)
    (hY : witt_weight_bound p K r m τ (q * family_evaluation q r τ) Y)
    (int_109 : witt_weight_bound p K r m τ (q * family_evaluation q r τ) Z)
    (P : Pol_101 K (exponent_vector 2 (m + 1))) (N₀ D : ℕ) (hP : P ∈ weight_filtration_1 p _ K 1 ((N₀ : ℝ) / p ^ m))
    (hN : N₀ ≤ p ^ m * D) :
    (y.coeff 0 ^ (m + 1)) ^ (p ^ m * D - N₀) *
        eval_polynomial_on_witt_lifts p K m P
          ![WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.auxiliary_variable_polynomial_transform,
            WittVector.map C θ * (WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * exists_universal_support_polynomial p
                (block_index r m) K SevenIndexConstraint.auxiliary_variable_polynomial_transform) +
              Y * w]
          ![0, Z * w] ∈
      weight_filtration_1 p (block_index r m) K τ ((((q : ℝ) - 1) * ((m + 1) * D) + D) * family_evaluation q r τ) := by
  obtain ⟨hc, hL, hx1, h_loc_4923⟩ := witt_product_weight_bound hW hτ hq θ hy hw hY int_109
  have hχ : 0 ≤ family_evaluation q r τ := weight_bound_nonneg hτ
  have tangent_size_one_of_height_axioms : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hΛ : 0 ≤ ((m + 1) * ((q : ℝ) - 1) + 1) * family_evaluation q r τ := mul_nonneg (by nlinarith) hχ
  have hei_109 := h_arg_2804 p K (block_index r m) m τ P
    ![WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.auxiliary_variable_polynomial_transform,
      WittVector.map C θ * (WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * exists_universal_support_polynomial p
          (block_index r m) K SevenIndexConstraint.auxiliary_variable_polynomial_transform) +
        Y * w] ![0, Z * w] _ _ hΛ hτ ?_ hP
  · refine mem_weight_filtration_mono_2 (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 hc (p ^ m * D - N₀)) hei_109) ?_
    have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    have key : (N₀ : ℝ) ≤ (p : ℝ) ^ m * D := by exact_mod_cast hN
    rw [Nat.cast_sub hN, ← sub_nonneg]
    push_cast
    have : (((q : ℝ) - 1) * ((m + 1) * D) + D) * family_evaluation q r τ -
        (((p : ℝ) ^ m * D - N₀) * ((m + 1) * (((q : ℝ) - 1) * family_evaluation q r τ) / p ^ m) +
          ((m + 1) * ((q : ℝ) - 1) + 1) * family_evaluation q r τ * (N₀ / p ^ m)) =
        family_evaluation q r τ * ((p : ℝ) ^ m * D - N₀) / p ^ m := by
      field_simp
      ring
    rw [this]
    exact div_nonneg (mul_nonneg hχ (sub_nonneg.2 key)) hp0.le
  · intro i j hj
    fin_cases i
    · refine ⟨hL j hj, ?_⟩
      simp
    · exact ⟨hx1 j hj, h_loc_4923 j hj⟩

end Root

end PolynomialSubstitution_16
end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition
