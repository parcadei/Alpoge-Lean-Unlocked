import P.ExistsGluedResidueData_M97681
import P.IdealEstimateLinearIndependence_M77753

noncomputable section
namespace w_arith.AllDegreesForm_1
open NumberField Module MvPolynomial

section NormalizedMomentBounds
variable {R : Type} [CommRing R] {r : ℕ}

private lemma polynomial_add_coefficient (p q : MvPolynomial (Fin r) R) (μ : Fin r →₀ ℕ) :
    (p + q).coeff μ = p.coeff μ + q.coeff μ := by
  simp

private lemma coeff_zero_1 (μ : Fin r →₀ ℕ) : (0 : MvPolynomial (Fin r) R).coeff μ = 0 := by
  simp

private lemma aeval_congruent_zero {m : ℕ} (f : Fin r → MvPolynomial (Fin r) R)
    (hf : ∀ j, (f j).IsHomogeneous 1) {p : MvPolynomial (Fin r) R} (hp : polynomial_congruence m p 0) :
    polynomial_congruence m (aeval f p) 0 := by
  intro ν hν
  simp only [coeff_zero_1]
  conv_lhs => rw [p.as_sum]
  rw [map_sum, coeff_sum]
  refine Finset.sum_eq_zero fun μ hμ => ?_
  have exists_weighted_homogeneous_monic_relation : m ≤ μ.degree := by
    by_contra h
    have := hp μ (not_le.mp h)
    simp only [coeff_zero_1] at this
    exact (mem_support_iff.mp hμ) this
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun j => pow_zero _)]
  have hhom : (∏ j, f j ^ μ j).IsHomogeneous μ.degree := by
    have := IsHomogeneous.prod Finset.univ (fun j => f j ^ μ j) (fun j => 1 * μ j)
      (fun j _ => (hf j).pow (μ j))
    simpa [Finsupp.degree_eq_sum] using this
  rw [algebraMap_eq, coeff_C_mul, hhom.coeff_eq_zero (by omega), mul_zero]

private lemma homogeneous_variable_sub_multiple (i₁ : Fin r) (a : Fin r → R) (j : Fin r) :
    (X j - C (a j) * X i₁ : MvPolynomial (Fin r) R).IsHomogeneous 1 :=
  (isHomogeneous_X R j).sub (by simpa using (isHomogeneous_C _ (a j)).mul (isHomogeneous_X R i₁))

private lemma homogeneous_variable_add_multiple (i₁ : Fin r) (a : Fin r → R) (j : Fin r) :
    (X j + C (a j) * X i₁ : MvPolynomial (Fin r) R).IsHomogeneous 1 :=
  (isHomogeneous_X R j).add (by simpa using (isHomogeneous_C _ (a j)).mul (isHomogeneous_X R i₁))

private lemma shear_substitution_inverse (i₁ : Fin r) (a : Fin r → R) (ha : a i₁ = 0)
    (p : MvPolynomial (Fin r) R) :
    aeval (fun j => X j - C (a j) * X i₁) (aeval (fun j => X j + C (a j) * X i₁) p) = p := by
  rw [← AlgHom.comp_apply, comp_aeval]
  conv_rhs => rw [← aeval_X_left_apply p]
  refine congrArg (fun f => aeval f p) (funext fun j => ?_)
  simp [ha]

private def transform_coefficients (g : MvPolynomial (Fin r) R) (m : ℕ) (f : R → R) : MvPolynomial (Fin r) R :=
  ∑ μ ∈ g.support.filter (fun μ => μ.degree < m), monomial μ (f (g.coeff μ))

private lemma coeff_map_truncated_polynomial (g : MvPolynomial (Fin r) R) (m : ℕ) (f : R → R) (ν : Fin r →₀ ℕ) :
    (transform_coefficients g m f).coeff ν = if ν ∈ g.support.filter (fun μ => μ.degree < m) then f (g.coeff ν)
      else 0 := by
  rw [transform_coefficients, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']

private lemma transformed_total_degree_lt (g : MvPolynomial (Fin r) R) {m : ℕ} (hm : 0 < m)
    (f : R → R) : (transform_coefficients g m f).totalDegree < m := by
  refine lt_of_le_of_lt (totalDegree_finsetSum _ _) ?_
  refine (Finset.sup_lt_iff hm).mpr fun μ hμ => ?_
  exact lt_of_le_of_lt (totalDegree_monomial_le _ _) (Finset.mem_filter.mp hμ).2

end NormalizedMomentBounds

section MarkedSubalgebraFamily
variable {F : Type} [Field F] [NumberField F]
open mixedEmbedding

private lemma degree_exponential_bound_pos_1 : 0 < degree_exponential_bound F := by
  unfold degree_exponential_bound
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  positivity

private lemma infinite_place_apply_le_house_1 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x, house, ← canonicalEmbedding.apply_at]
  exact norm_le_pi_norm (canonicalEmbedding F x) w.embedding

private lemma house_le_of_forall_le (x : F) {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have hB : 0 ≤ B := (apply_nonneg w x).trans (h w)
  rw [house, pi_norm_le_iff_of_nonneg hB]
  intro φ
  rw [canonicalEmbedding.apply_at]
  exact h (InfinitePlace.mk φ)

private lemma integral_polynomial_extension_lemma (γ : 𝓞 F) (hγ : γ ≠ 0) (c : 𝓞 F) (x : mixedSpace F) :
    ∃ t : 𝓞 F, ∀ w : InfinitePlace F,
      normAtPlace w (x - mixedEmbedding F ((c + γ * t : 𝓞 F) : F)) ≤ degree_exponential_bound F * w (γ : F) := by
  have hγ' : (γ : F) ≠ 0 := by exact_mod_cast hγ
  set I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F :=
    FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (γ : F) with hI
  have hI0 : I ≠ 0 := by rw [hI, Ne, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hγ'
  have hN : ∀ w : InfinitePlace F, 0 < w (γ : F) := fun w => w.pos_iff.mpr hγ'
  have hnorm :
      ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w : InfinitePlace F, w (γ : F) ^ w.mult := by
    rw [hI, FractionalIdeal.absNorm_span_singleton, InfinitePlace.prod_eq_abs_norm]
  obtain ⟨v, wed_100, h_loc_8553⟩ :=
    number_field_independence_condition_holds F I (fun w => w (γ : F)) hI0 hN hnorm (x - mixedEmbedding F (c : F))
  obtain ⟨t, rfl⟩ := (FractionalIdeal.mem_spanSingleton (nonZeroDivisors (𝓞 F))).mp wed_100
  refine ⟨t, fun w => ?_⟩
  have he : x - mixedEmbedding F (c : F) - mixedEmbedding F (t • (γ : F)) =
      x - mixedEmbedding F ((c + γ * t : 𝓞 F) : F) := by
    rw [sub_sub, ← map_add]
    congr 2
    simp [Algebra.smul_def, mul_comm]
  have h := h_loc_8553 w
  rwa [he] at h

private lemma prime_matrix_derivation_condition {γ : 𝓞 F} {β : ℝ} (hβ : degree_exponential_bound F * house (γ : F) ≤ Real.exp β)
    (w : InfinitePlace F) : degree_exponential_bound F * w (γ : F) ≤ Real.exp β :=
  (mul_le_mul_of_nonneg_left (infinite_place_apply_le_house_1 w _) degree_exponential_bound_pos_1.le).trans hβ

private lemma polynomial_identity_of_degree_bounds (γ : 𝓞 F) (hγ : γ ≠ 0) {β : ℝ}
    (hβ : degree_exponential_bound F * house (γ : F) ≤ Real.exp β) (c : 𝓞 F) :
    ∃ t : 𝓞 F, house ((c + γ * t : 𝓞 F) : F) ≤ Real.exp β := by
  obtain ⟨t, ht⟩ := integral_polynomial_extension_lemma γ hγ c 0
  refine ⟨t, house_le_of_forall_le _ fun w => ?_⟩
  have h := ht w
  rw [zero_sub, normAtPlace_neg, normAtPlace_apply] at h
  exact h.trans (prime_matrix_derivation_condition hβ w)

private lemma exists_bounded_principal_multiple (γ : 𝓞 F) (hγ : γ ≠ 0) {β A : ℝ}
    (hβ : degree_exponential_bound F * house (γ : F) ≤ Real.exp β) (h_le_3501 : β ≤ A) (c : 𝓞 F) :
    ∃ t : 𝓞 F, ∀ w : InfinitePlace F, Real.exp A ≤ w ((c + γ * t : 𝓞 F) : F) ∧
      w ((c + γ * t : 𝓞 F) : F) ≤ 3 * Real.exp A := by
  set y := mixedSpaceOfRealSpace (fun _ : InfinitePlace F => 2 * Real.exp A) with hy
  obtain ⟨t, ht⟩ := integral_polynomial_extension_lemma γ hγ c y
  refine ⟨t, fun w => ?_⟩
  set z := ((c + γ * t : 𝓞 F) : F) with hz
  have hyw : normAtPlace w y = 2 * Real.exp A :=
    normAtPlace_mixedSpaceOfRealSpace (by positivity)
  have hzw : normAtPlace w (mixedEmbedding F z) = w z := normAtPlace_apply w z
  have h_loc_8553 : normAtPlace w (y - mixedEmbedding F z) ≤ Real.exp A :=
    (ht w).trans ((prime_matrix_derivation_condition hβ w).trans (Real.exp_le_exp.mpr h_le_3501))
  have h1 := normAtPlace_add_le w (y - mixedEmbedding F z) (mixedEmbedding F z)
  have h2 := normAtPlace_add_le w y (-(y - mixedEmbedding F z))
  rw [sub_add_cancel, hyw, hzw] at h1
  rw [← sub_eq_add_neg, sub_sub_cancel, hyw, normAtPlace_neg, hzw] at h2
  constructor <;> linarith

end MarkedSubalgebraFamily

theorem nonempty_bounded_integral_polynomial_data : nonempty_bounded_integral_polynomial_data_1 := by
  intro F _ _ r m s i₁ i₂ γ β A hm eva_108 hγ h_loc_14253 coefficient_linear_map_3 hβ h_le_3501
  choose a₀ P₀ hP₀ using coefficient_linear_map_3
  choose τ hτ using polynomial_identity_of_degree_bounds γ hγ hβ
  obtain ⟨t₂, ht₂⟩ := exists_bounded_principal_multiple γ hγ hβ h_le_3501 (a₀ i₂)
  let t : Fin r → 𝓞 F := fun i => if i = i₂ then t₂ else τ (a₀ i)
  let a : Fin r → 𝓞 F := fun i => if i = i₁ then 0 else a₀ i + γ * t i
  have ha₁ : a i₁ = 0 := by simp [a]
  have hai : ∀ i, i ≠ i₁ → a i = a₀ i + γ * t i := fun i hi => by simp [a, hi]
  let L : Fin r → MvPolynomial (Fin r) (𝓞 F) := fun j => X j - C (a j) * X i₁
  let L' : Fin r → MvPolynomial (Fin r) (𝓞 F) := fun j => X j + C (a j) * X i₁
  let q : Fin r → MvPolynomial (Fin r) (𝓞 F) := fun i =>
    taylor_hom_subst s (P₀ i) - (X i - C (a₀ i) * X i₁)
  let g : Fin r → MvPolynomial (Fin r) (𝓞 F) := fun i => aeval L' (q i)
  let h : Fin r → MvPolynomial (Fin r) (𝓞 F) := fun i =>
    if i = i₁ then 0 else transform_coefficients (g i) m (fun c => c + γ * τ c)
  let U : Fin r → MvPolynomial (Fin r) (𝓞 F) := fun i => transform_coefficients (g i) m (fun c => -τ c)
  have rat_norm_inv_two_le_one : ∀ i, polynomial_congruence 2 (q i) 0 := fun i μ hμ => by
    simp only [q, coeff_sub, hP₀ i μ hμ, sub_self, coeff_zero_1]
  have hg2 : ∀ i, polynomial_congruence 2 (g i) 0 := fun i => aeval_congruent_zero L' (homogeneous_variable_add_multiple i₁ a) (rat_norm_inv_two_le_one i)
  have h_loc_21703 : ∀ i, aeval L (g i) = q i := fun i => shear_substitution_inverse i₁ a ha₁ (q i)
  have hD : ∀ i, i ≠ i₁ → polynomial_congruence m (g i - h i - C γ * U i) 0 := by
    intro i hi ν hν
    simp only [h, hi, ite_false, U, coeff_sub, coeff_C_mul, coeff_map_truncated_polynomial,
      coeff_zero_1]
    by_cases hν' : ν ∈ (g i).support.filter fun μ => μ.degree < m
    · simp only [hν', ite_true]; ring
    · simp only [hν', ite_false]
      have hc : (g i).coeff ν = 0 := by
        by_contra hc
        exact hν' (Finset.mem_filter.mpr ⟨mem_support_iff.mpr hc, hν⟩)
      simp [hc]
  have h_loc_15793 : a i₁ = 0 ∧ h i₁ = 0 := ⟨ha₁, by simp [h]⟩
  refine ⟨{ a := a
            h := h
            first := h_loc_15793
            truncated_coefficient_le := ?_
            infinite_place_bounds := ?_
            polynomial_degree_condition_85 := ?_
            h_le := ?_
            rel := ?_ }⟩
  · intro i norm_inv_two_mul_i_le_one
    by_cases hi1 : i = i₁
    · subst hi1
      rw [ha₁]
      simp [house, (Real.exp_pos β).le]
    · rw [hai i hi1]
      simp only [t, norm_inv_two_mul_i_le_one, ite_false]
      exact hτ (a₀ i)
  · intro w
    rw [hai i₂ eva_108.symm]
    simpa [t] using ht₂ w
  · intro i
    by_cases hi : i = i₁
    · simp only [h, hi, ite_true]
      refine ⟨fun ν _ => rfl, ?_⟩
      simp only [totalDegree_zero]
      omega
    · simp only [h, hi, ite_false]
      refine ⟨fun ν hν => ?_, transformed_total_degree_lt _ (by omega) _⟩
      rw [coeff_map_truncated_polynomial]
      split_ifs with hmem
      · exact ((mem_support_iff.mp (Finset.mem_filter.mp hmem).1) (by simpa using hg2 i ν hν)).elim
      · rfl
  · intro i μ
    by_cases hi : i = i₁
    · simp [h, hi, house, (Real.exp_pos β).le]
    · simp only [h, hi, ite_false, coeff_map_truncated_polynomial]
      split_ifs
      · exact hτ _
      · simp [house, (Real.exp_pos β).le]
  · intro i hi
    obtain ⟨P', hP'⟩ := h_loc_14253 (-(C (t i) * X i₁) - aeval L (U i))
    refine ⟨P₀ i + P', ?_⟩
    have hDL := aeval_congruent_zero L (homogeneous_variable_sub_multiple i₁ a) (hD i hi)
    have hlo_102 : pivot_coordinate_polynomial i₁ a h i = taylor_hom_subst s (P₀ i) + C γ * (-(C (t i) * X i₁) - aeval L (U i)) -
        aeval L (g i - h i - C γ * U i) := by
      have e1 : pivot_coordinate_polynomial i₁ a h i = L i + aeval L (h i) := by
        simp [pivot_coordinate_polynomial, L]
      rw [e1, map_sub, map_sub, h_loc_21703, map_mul, aeval_C, algebraMap_eq]
      simp only [L, q, hai i hi, map_add, map_mul]
      ring
    have e2 : taylor_hom_subst s (P₀ i + P') = taylor_hom_subst s (P₀ i) + taylor_hom_subst s P' := by
      simp [taylor_hom_subst, map_add]
    intro ν hν
    have h0 := hDL ν hν
    simp only [coeff_zero_1] at h0
    rw [e2, hlo_102, coeff_sub, polynomial_add_coefficient, polynomial_add_coefficient, hP' ν hν, h0, sub_zero]

theorem bounded_integral_polynomial_data_exists : nonempty_bounded_integral_polynomial_data_1 := nonempty_bounded_integral_polynomial_data

end w_arith.AllDegreesForm_1

end

noncomputable section
namespace w_arith.AllDegreesForm_1
open MvPolynomial

variable {R : Type} [CommRing R] {r : ℕ}

private def affine_ratio_relations (R : Type) [CommRing R] (r k : ℕ) : Ideal (MvPolynomial (Fin r) R) where
  carrier := {p | ∀ μ : Fin r →₀ ℕ, μ.degree < k → p.coeff μ = 0}
  add_mem' := by
    intro p q hp hq μ hμ
    simp [hp μ hμ, hq μ hμ]
  zero_mem' := by intro μ _; simp
  smul_mem' := by
    intro c p hp μ hμ
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have h2 : x.1.degree + x.2.degree = μ.degree := by rw [← map_add, hx]
    rw [hp x.2 (by omega), mul_zero]

private lemma mem_filtration_iff_coeff_eq_zero {k : ℕ} {p : MvPolynomial (Fin r) R} :
    p ∈ affine_ratio_relations R r k ↔ ∀ μ : Fin r →₀ ℕ, μ.degree < k → p.coeff μ = 0 := Iff.rfl

private lemma polynomial_congruence_iff_sub_mem {m : ℕ} {p q : MvPolynomial (Fin r) R} :
    polynomial_congruence m p q ↔ p - q ∈ affine_ratio_relations R r m := by
  simp only [polynomial_congruence, mem_filtration_iff_coeff_eq_zero, coeff_sub, sub_eq_zero]

private lemma affine_relations_antitone {k l : ℕ} (exists_compatible_local_transform : k ≤ l) : affine_ratio_relations R r l ≤ affine_ratio_relations R r k :=
  fun _ hp μ hμ => hp μ (lt_of_lt_of_le hμ exists_compatible_local_transform)

private lemma mem_affine_ratio_relations_zero (p : MvPolynomial (Fin r) R) : p ∈ affine_ratio_relations R r 0 :=
  fun _ hμ => absurd hμ (Nat.not_lt_zero _)

private lemma mul_mem_affine_ratio_relations {k l : ℕ} {p q : MvPolynomial (Fin r) R}
    (hp : p ∈ affine_ratio_relations R r k) (hq : q ∈ affine_ratio_relations R r l) : p * q ∈ affine_ratio_relations R r (k + l) := by
  intro μ hμ
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have h2 : x.1.degree + x.2.degree = μ.degree := by rw [← map_add, hx]
  rcases lt_or_ge x.1.degree k with h | h
  · rw [hp _ h, zero_mul]
  · rw [hq _ (by omega), mul_zero]

private lemma variable_mem_affine_ratio_relations (i : Fin r) : (X i : MvPolynomial (Fin r) R) ∈ affine_ratio_relations R r 1 := by
  intro μ hμ
  have : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  subst this
  exact coeff_zero_X i

private lemma constant_coeff_eq_zero_of_mem_ideal {p : MvPolynomial (Fin r) R} (hp : p ∈ affine_ratio_relations R r 1) :
    constantCoeff p = 0 :=
  hp 0 (by simp)

private lemma pow_mem_affine_relations {k : ℕ} {p : MvPolynomial (Fin r) R} (hp : p ∈ affine_ratio_relations R r k)
    (n : ℕ) : p ^ n ∈ affine_ratio_relations R r (n * k) := by
  induction n with
  | zero => simpa using mem_affine_ratio_relations_zero (1 : MvPolynomial (Fin r) R)
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact mul_mem_affine_ratio_relations ih hp

private lemma prod_pow_mem_filtration_3 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ affine_ratio_relations R r 1) (s : Finset (Fin r)) (d : Fin r →₀ ℕ) :
    ∏ j ∈ s, A j ^ d j ∈ affine_ratio_relations R r (∑ j ∈ s, d j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mem_affine_ratio_relations_zero (1 : MvPolynomial (Fin r) R)
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have h := pow_mem_affine_relations (hA j) (d j)
    rw [mul_one] at h
    exact mul_mem_affine_ratio_relations h ih

private lemma bind_mem_affine_relations {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ affine_ratio_relations R r 1) {k : ℕ} {p : MvPolynomial (Fin r) R}
    (hp : p ∈ affine_ratio_relations R r k) : bind₁ A p ∈ affine_ratio_relations R r k := by
  rw [as_sum p, map_sum]
  refine Ideal.sum_mem _ fun μ hμ => ?_
  rw [bind₁_monomial]
  refine Ideal.mul_mem_left _ _ (affine_relations_antitone ?_ (prod_pow_mem_filtration_3 hA μ.support μ))
  by_contra h
  exact (mem_support_iff.1 hμ) (hp μ (by rw [Finsupp.degree_apply]; omega))

private lemma pow_sub_pow_mem_succ {a x : MvPolynomial (Fin r) R}
    (ha : a ∈ affine_ratio_relations R r 1) (hx : x ∈ affine_ratio_relations R r 1) (hax : a - x ∈ affine_ratio_relations R r 2)
    (n : ℕ) : a ^ n - x ^ n ∈ affine_ratio_relations R r (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : a ^ (n + 1) - x ^ (n + 1) = (a - x) * a ^ n + x * (a ^ n - x ^ n) := by ring
    rw [e]
    refine Ideal.add_mem _ (affine_relations_antitone ?_ (mul_mem_affine_ratio_relations hax (pow_mem_affine_relations ha n)))
      (affine_relations_antitone ?_ (mul_mem_affine_ratio_relations hx ih)) <;> omega

private lemma prod_pow_sub_mem_succ {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ affine_ratio_relations R r 1) (h_le_5470 : ∀ j, A j - X j ∈ affine_ratio_relations R r 2)
    (s : Finset (Fin r)) (d : Fin r →₀ ℕ) :
    ∏ j ∈ s, A j ^ d j - ∏ j ∈ s, X j ^ d j ∈ affine_ratio_relations R r (∑ j ∈ s, d j + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have e : A j ^ d j * ∏ i ∈ s, A i ^ d i - X j ^ d j * ∏ i ∈ s, X i ^ d i =
        (A j ^ d j - X j ^ d j) * ∏ i ∈ s, A i ^ d i +
          X j ^ d j * (∏ i ∈ s, A i ^ d i - ∏ i ∈ s, X i ^ d i) := by ring
    rw [e]
    have h1 := pow_sub_pow_mem_succ (hA j) (variable_mem_affine_ratio_relations j) (h_le_5470 j) (d j)
    have h2 := pow_mem_affine_relations (variable_mem_affine_ratio_relations (R := R) j) (d j)
    rw [mul_one] at h2
    refine Ideal.add_mem _ (affine_relations_antitone ?_ (mul_mem_affine_ratio_relations h1 (prod_pow_mem_filtration_3 hA s d)))
      (affine_relations_antitone ?_ (mul_mem_affine_ratio_relations h2 ih)) <;> omega

private lemma bind_sub_mem_succ {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ affine_ratio_relations R r 1) (h_le_5470 : ∀ j, A j - X j ∈ affine_ratio_relations R r 2) {k : ℕ}
    {p : MvPolynomial (Fin r) R} (hp : p ∈ affine_ratio_relations R r k) :
    bind₁ A p - p ∈ affine_ratio_relations R r (k + 1) := by
  rw [as_sum p, map_sum, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun μ hμ => ?_
  rw [bind₁_monomial, monomial_eq, Finsupp.prod, ← mul_sub]
  refine Ideal.mul_mem_left _ _ (affine_relations_antitone ?_ (prod_pow_sub_mem_succ hA h_le_5470 _ μ))
  by_contra h
  exact (mem_support_iff.1 hμ) (hp μ (by rw [Finsupp.degree_apply]; omega))

private lemma bind_sub_bind_mem_ideal {I : Ideal (MvPolynomial (Fin r) R)}
    {A B : Fin r → MvPolynomial (Fin r) R} (hAB : ∀ i, A i - B i ∈ I)
    (p : MvPolynomial (Fin r) R) : bind₁ A p - bind₁ B p ∈ I := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, add_sub_add_comm]; exact I.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, map_mul, bind₁_X_right, bind₁_X_right,
      show bind₁ A p * A i - bind₁ B p * B i =
        (bind₁ A p - bind₁ B p) * A i + bind₁ B p * (A i - B i) by ring]
    exact I.add_mem (I.mul_mem_right _ hp) (I.mul_mem_left _ (hAB i))

private def local_derivation_defect (A : Fin r → MvPolynomial (Fin r) R) : Module.End R (MvPolynomial (Fin r) R) :=
  1 - (bind₁ A).toLinearMap

private lemma local_difference_eq (A : Fin r → MvPolynomial (Fin r) R) (p : MvPolynomial (Fin r) R) :
    local_derivation_defect A p = p - bind₁ A p := rfl

private lemma defect_pow_mem_filtration {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ affine_ratio_relations R r 1) (h_le_5470 : ∀ j, A j - X j ∈ affine_ratio_relations R r 2) {k : ℕ}
    {p : MvPolynomial (Fin r) R} (hp : p ∈ affine_ratio_relations R r k) (n : ℕ) :
    (local_derivation_defect A ^ n) p ∈ affine_ratio_relations R r (k + n) := by
  induction n with
  | zero => simpa using hp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, local_difference_eq, ← neg_sub, ← add_assoc]
    exact neg_mem (bind_sub_mem_succ hA h_le_5470 ih)

private def weighted_polynomial_atlas (A : Fin r → MvPolynomial (Fin r) R) (m : ℕ) (i : Fin r) :
    MvPolynomial (Fin r) R :=
  (∑ n ∈ Finset.range m, local_derivation_defect A ^ n) (X i)

private lemma inverse_approx_mem_filtration {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ affine_ratio_relations R r 1) (h_le_5470 : ∀ j, A j - X j ∈ affine_ratio_relations R r 2) (m : ℕ)
    (i : Fin r) : weighted_polynomial_atlas A m i ∈ affine_ratio_relations R r 1 := by
  rw [weighted_polynomial_atlas, LinearMap.sum_apply]
  exact Ideal.sum_mem _ fun n _ =>
    affine_relations_antitone (by omega) (defect_pow_mem_filtration hA h_le_5470 (variable_mem_affine_ratio_relations i) n)

private lemma bind_inverse_approx_sub_mem {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ affine_ratio_relations R r 1) (h_le_5470 : ∀ j, A j - X j ∈ affine_ratio_relations R r 2) (m : ℕ)
    (i : Fin r) : bind₁ A (weighted_polynomial_atlas A m i) - X i ∈ affine_ratio_relations R r m := by
  have key := mul_neg_geom_sum (local_derivation_defect A) m
  rw [show (1 : Module.End R (MvPolynomial (Fin r) R)) - local_derivation_defect A = (bind₁ A).toLinearMap from
    sub_sub_cancel _ _] at key
  have h := LinearMap.congr_fun key (X i)
  simp only [Module.End.mul_apply, AlgHom.toLinearMap_apply, LinearMap.sub_apply,
    Module.End.one_apply] at h
  rw [weighted_polynomial_atlas, h, sub_sub_cancel_left]
  simpa using neg_mem (defect_pow_mem_filtration hA h_le_5470 (mem_affine_ratio_relations_zero (X i)) m)

private lemma bind_approx_inverse_sub_mem {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ affine_ratio_relations R r 1) (h_le_5470 : ∀ j, A j - X j ∈ affine_ratio_relations R r 2) (m : ℕ)
    (y : MvPolynomial (Fin r) R) : bind₁ A (bind₁ (weighted_polynomial_atlas A m) y) - y ∈ affine_ratio_relations R r m := by
  have h := bind_sub_bind_mem_ideal (A := fun i => bind₁ A (weighted_polynomial_atlas A m i)) (B := X)
    (bind_inverse_approx_sub_mem hA h_le_5470 m) y
  rwa [bind₁_X_left, AlgHom.id_apply, ← bind₁_bind₁] at h

private lemma mem_of_bind_mem {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ affine_ratio_relations R r 1) (h_le_5470 : ∀ j, A j - X j ∈ affine_ratio_relations R r 2) {m : ℕ}
    {x : MvPolynomial (Fin r) R} (hx : bind₁ A x ∈ affine_ratio_relations R r m) : x ∈ affine_ratio_relations R r m := by
  suffices ∀ k ≤ m, x ∈ affine_ratio_relations R r k from this m le_rfl
  intro k
  induction k with
  | zero => exact fun _ => mem_affine_ratio_relations_zero x
  | succ k ih =>
    intro hk
    have e : x = bind₁ A x - (bind₁ A x - x) := by ring
    rw [e]
    exact Ideal.sub_mem _ (affine_relations_antitone hk hx)
      (bind_sub_mem_succ hA h_le_5470 (ih (by omega)))

private lemma inverse_approx_bind_sub_mem {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ affine_ratio_relations R r 1) (h_le_5470 : ∀ j, A j - X j ∈ affine_ratio_relations R r 2) (m : ℕ)
    (y : MvPolynomial (Fin r) R) : bind₁ (weighted_polynomial_atlas A m) (bind₁ A y) - y ∈ affine_ratio_relations R r m := by
  refine mem_of_bind_mem hA h_le_5470 ?_
  rw [map_sub]
  exact bind_approx_inverse_sub_mem hA h_le_5470 m (bind₁ A y)

private def finite_polynomial_system_estimate (i₁ : Fin r) (a : Fin r → R) (j : Fin r) : MvPolynomial (Fin r) R :=
  X j - C (a j) * X i₁

private lemma bind_neg_cancel {i₁ : Fin r} {a : Fin r → R} (ha : a i₁ = 0)
    (η : MvPolynomial (Fin r) R) : bind₁ (finite_polynomial_system_estimate i₁ a) (bind₁ (finite_polynomial_system_estimate i₁ (-a)) η) = η := by
  rw [bind₁_bind₁]
  have e : (fun i => bind₁ (finite_polynomial_system_estimate i₁ a) (finite_polynomial_system_estimate i₁ (-a) i)) = X := by
    funext i
    simp only [finite_polynomial_system_estimate, map_sub, map_mul, bind₁_X_right, bind₁_C_right, Pi.neg_apply, ha,
      map_zero, zero_mul, sub_zero, map_neg]
    ring
  rw [e, bind₁_X_left, AlgHom.id_apply]

private lemma coordinate_mem_affine_relations (i₁ : Fin r) (a : Fin r → R) (j : Fin r) :
    finite_polynomial_system_estimate i₁ a j ∈ affine_ratio_relations R r 1 :=
  Ideal.sub_mem _ (variable_mem_affine_ratio_relations j) (Ideal.mul_mem_left _ _ (variable_mem_affine_ratio_relations i₁))

private lemma aeval_pivot_eq_bind (i₁ : Fin r) (a : Fin r → R) (h : Fin r → MvPolynomial (Fin r) R)
    (η : MvPolynomial (Fin r) R) :
    aeval (pivot_coordinate_polynomial i₁ a h) η = bind₁ (finite_polynomial_system_estimate i₁ a) (bind₁ (fun i => X i + h i) η) := by
  rw [aeval_eq_bind₁, bind₁_bind₁]
  rfl

theorem exists_polynomial_inverse_for_pivot : arithmetic_polynomial_descent := by
  intro R _ r m i₁ a h ha hh
  set F : Fin r → MvPolynomial (Fin r) R := fun i => X i + h i with hF
  have h2 : ∀ i, h i ∈ affine_ratio_relations R r 2 := fun i => by simpa using polynomial_congruence_iff_sub_mem.1 (hh i)
  have h_mem_1992 : ∀ i, F i - X i ∈ affine_ratio_relations R r 2 := fun i => by simpa [hF] using h2 i
  have dimension_eq : ∀ i, F i ∈ affine_ratio_relations R r 1 := fun i =>
    Ideal.add_mem _ (variable_mem_affine_ratio_relations i) (affine_relations_antitone (by omega) (h2 i))
  have hΨ := inverse_approx_mem_filtration dimension_eq h_mem_1992 m
  refine ⟨fun i => bind₁ (weighted_polynomial_atlas F m) (finite_polynomial_system_estimate i₁ (-a) i), ⟨fun i => ⟨?_, ?_⟩, fun η => ⟨?_, ?_⟩⟩⟩
  · exact constant_coeff_eq_zero_of_mem_ideal (bind_mem_affine_relations hΨ (coordinate_mem_affine_relations i₁ (-a) i))
  · exact constant_coeff_eq_zero_of_mem_ideal (bind_mem_affine_relations (coordinate_mem_affine_relations i₁ a) (dimension_eq i))
  · have e := bind_neg_cancel (i₁ := i₁) (a := -a) (by simp [ha]) (bind₁ F η)
    rw [neg_neg] at e
    rw [polynomial_congruence_iff_sub_mem, aeval_pivot_eq_bind, aeval_eq_bind₁, ← bind₁_bind₁, ← hF, e]
    exact inverse_approx_bind_sub_mem dimension_eq h_mem_1992 m η
  · have key := bind_mem_affine_relations (coordinate_mem_affine_relations i₁ a)
      (bind_approx_inverse_sub_mem dimension_eq h_mem_1992 m (bind₁ (finite_polynomial_system_estimate i₁ (-a)) η))
    rw [map_sub, bind_neg_cancel ha] at key
    rw [polynomial_congruence_iff_sub_mem, aeval_pivot_eq_bind, aeval_eq_bind₁, ← bind₁_bind₁, ← hF]
    exact key

end w_arith.AllDegreesForm_1

end
