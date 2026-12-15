import P.SemilinearDegreeTransfer_M10167
import P.ExistsHomogeneousPair_M42316

section

noncomputable section
namespace w_arith.ridout_form_condition.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm w_arith.ridout_form_condition
open Ari_102.Pri_101.PolynomialElimination_2.Alg_101 (exists_homogeneous_pair_1)

namespace polynomial_factorization_condition

variable {K : Type} [Field K] {d r : ℕ}

theorem total_degree_le_of_homogeneous {σ : Type} {φ : MvPolynomial σ K} {n : ℕ}
    (hφ : φ.IsHomogeneous n) : φ.totalDegree ≤ n := by
  by_cases h0 : φ = 0
  · simp [h0]
  · exact (hφ.totalDegree h0).le

theorem total_degree_sum_le_1 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ K) (n : ℕ)
    (hf : ∀ j ∈ s, (f j).totalDegree ≤ n) : (∑ j ∈ s, f j).totalDegree ≤ n :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le hf)

theorem total_degree_nat_cast {σ : Type} (n : ℕ) : ((n : MvPolynomial σ K)).totalDegree = 0 := by
  rw [← map_natCast (C : K →+* MvPolynomial σ K) n]
  exact totalDegree_C _

def integral_presentation_values (r : ℕ) (i : Fin d) : Fin 2 → SevenIndexConstraint r × Fin d :=
  ![(SevenIndexConstraint.exists_common_polynomial_denominator, i), (SevenIndexConstraint.auxiliary_variable_polynomial_transform, i)]

def bivariate_polynomial_transform_4 (h : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  rename (Equiv.swap (0 : Fin 2) 1) h

theorem binary_lift_ne_zero {h : MvPolynomial (Fin 2) K} (h0 : h ≠ 0) : bivariate_polynomial_transform_4 h ≠ 0 := by
  intro e
  apply h0
  exact rename_injective _ (Equiv.swap (0 : Fin 2) 1).injective (by rw [map_zero]; exact e)

theorem homogeneous_binary_lift {h : MvPolynomial (Fin 2) K} {δ : ℕ} (hh : h.IsHomogeneous δ) :
    (bivariate_polynomial_transform_4 h).IsHomogeneous δ :=
  hh.rename_isHomogeneous

theorem rename_binary_lift (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) :
    rename (integral_presentation_values r i) (bivariate_polynomial_transform_4 (h i)) = enlarged_index_coordinate_polynomial K d r h i := by
  have e : (rename (integral_presentation_values r i) : MvPolynomial (Fin 2) K →ₐ[K] _).comp
      (rename (Equiv.swap (0 : Fin 2) 1)) = aeval ![X (SevenIndexConstraint.auxiliary_variable_polynomial_transform, i), X (SevenIndexConstraint.exists_common_polynomial_denominator, i)] :=
    algHom_ext fun j => by fin_cases j <;> simp [integral_presentation_values]
  exact DFunLike.congr_fun e (h i)

def auxiliary_graph_polynomial (r : ℕ) (i : Fin d) : MvPolynomial (SevenIndexConstraint r × Fin d) K :=
  X (SevenIndexConstraint.left_index_constraint, i) * X (SevenIndexConstraint.auxiliary_variable_polynomial_transform, i) + X (SevenIndexConstraint.right_index_constraint, i) * X (SevenIndexConstraint.exists_common_polynomial_denominator, i)

def indexed_constraint_polynomial (r : ℕ) (i : Fin d) (G k : ℕ) : MvPolynomial (SevenIndexConstraint r × Fin d) K :=
  X (SevenIndexConstraint.left_index_constraint, i) ^ k * X (SevenIndexConstraint.right_index_constraint, i) ^ (G - k) *
      (G.choose k : MvPolynomial (SevenIndexConstraint r × Fin d) K)

def constraint_polynomial (r : ℕ) (i : Fin d) (c : K) (G : ℕ) : MvPolynomial (SevenIndexConstraint r × Fin d) K :=
  ∑ j ∈ Finset.range G, auxiliary_graph_polynomial r i ^ j * C c ^ (G - 1 - j)

theorem auxiliary_graph_polynomial_identity (i : Fin d) :
    (auxiliary_graph_polynomial (K := K) r i).totalDegree ≤ 2 := by
  unfold auxiliary_graph_polynomial
  refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;>
    refine (totalDegree_mul _ _).trans ?_ <;> simp

theorem degree_bound_of_le (i : Fin d) {G k : ℕ} (hk : k ≤ G) :
    (indexed_constraint_polynomial (K := K) r i G k).totalDegree ≤ G := by
  unfold indexed_constraint_polynomial
  have h1 := totalDegree_mul (X (SevenIndexConstraint.left_index_constraint, i) ^ k * X (SevenIndexConstraint.right_index_constraint, i) ^ (G - k) :
    MvPolynomial (SevenIndexConstraint r × Fin d) K) (G.choose k : MvPolynomial (SevenIndexConstraint r × Fin d) K)
  have h2 := totalDegree_mul (X (SevenIndexConstraint.left_index_constraint, i) ^ k : MvPolynomial (SevenIndexConstraint r × Fin d) K)
    (X (SevenIndexConstraint.right_index_constraint, i) ^ (G - k))
  rw [total_degree_nat_cast] at h1
  simp only [totalDegree_X_pow] at h2
  omega

theorem graph_term_total_degree_le (i : Fin d) (c : K) (G : ℕ) :
    (constraint_polynomial r i c G).totalDegree ≤ 2 * G := by
  refine total_degree_sum_le_1 _ _ _ fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  have h1 := totalDegree_mul (auxiliary_graph_polynomial (K := K) r i ^ j) (C c ^ (G - 1 - j))
  have h2 := totalDegree_pow (auxiliary_graph_polynomial (K := K) r i) j
  have h3 := Nat.mul_le_mul_left j (auxiliary_graph_polynomial_identity (K := K) (r := r) i)
  have h4 : (C c ^ (G - 1 - j) : MvPolynomial (SevenIndexConstraint r × Fin d) K).totalDegree = 0 := by
    rw [← map_pow, totalDegree_C]
  omega

theorem exists_graph_polynomials_degree_bound (h : Fin d → MvPolynomial (Fin 2) K) (δ G : ℕ) (i : Fin d)
    (h0 : h i ≠ 0)
    (hh : (h i).IsHomogeneous δ) :
    ∃ Q₁ Q₂ : MvPolynomial (SevenIndexConstraint r × Fin d) K, Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧
      enlarged_index_coordinate_polynomial K d r h i * Q₁ + X (SevenIndexConstraint.auxiliary_variable_polynomial_transform, i) ^ G * Q₂ =
        X (SevenIndexConstraint.auxiliary_variable_polynomial_transform, i) ^ δ * auxiliary_graph_polynomial r i ^ G := by
  have key : ∀ k : ℕ, ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous G ∧ q₂.IsHomogeneous δ ∧
      (k ≤ G → X 1 ^ δ * (X 1 ^ k * X 0 ^ (G - k)) = bivariate_polynomial_transform_4 (h i) * q₁ + X 1 ^ G * q₂) := by
    intro k
    by_cases hk : k ≤ G
    · have hF : (X 1 ^ k * X 0 ^ (G - k) : MvPolynomial (Fin 2) K).IsHomogeneous G := by
        have := (isHomogeneous_X_pow (R := K) (1 : Fin 2) k).mul
            (isHomogeneous_X_pow (R := K) (0 : Fin 2) (G - k))
        convert this using 1
        omega
      obtain ⟨q₁, q₂, h₁, h₂, e⟩ := exists_homogeneous_pair_1 (binary_lift_ne_zero h0) (homogeneous_binary_lift hh) hF
          (G := G) le_rfl
      exact ⟨q₁, q₂, h₁, by convert h₂ using 1; omega, fun _ => e⟩
    · exact ⟨0, 0, isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, fun h' => absurd h' hk⟩
  choose q₁ q₂ h₁ h₂ e using key
  refine ⟨∑ k ∈ Finset.range (G + 1), indexed_constraint_polynomial r i G k * rename (integral_presentation_values r i) (q₁ k),
    ∑ k ∈ Finset.range (G + 1), indexed_constraint_polynomial r i G k * rename (integral_presentation_values r i) (q₂ k), ?_, ?_, ?_⟩
  · refine total_degree_sum_le_1 _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (degree_bound_of_le i hk')
      ((totalDegree_rename_le _ _).trans (total_degree_le_of_homogeneous (h₁ k)))).trans
          (by omega))
  · refine total_degree_sum_le_1 _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (degree_bound_of_le i hk')
      ((totalDegree_rename_le _ _).trans (total_degree_le_of_homogeneous (h₂ k)))).trans
          (by omega))
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, auxiliary_graph_polynomial, add_pow,
        Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have prime_bound_of_valuation_reduction := congrArg (rename (integral_presentation_values r i)) (e k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    have pair_eq_code_of_equality : integral_presentation_values r i 0 = (SevenIndexConstraint.exists_common_polynomial_denominator, i) := rfl
    have f1 : integral_presentation_values r i 1 = (SevenIndexConstraint.auxiliary_variable_polynomial_transform, i) := rfl
    simp only [map_mul, map_add, map_pow, rename_X, rename_binary_lift, pair_eq_code_of_equality, f1] at prime_bound_of_valuation_reduction
    unfold indexed_constraint_polynomial
    simp only [mul_pow]
    linear_combination (-(X (SevenIndexConstraint.left_index_constraint, i) ^ k * X (SevenIndexConstraint.right_index_constraint, i) ^ (G - k) *
      (G.choose k : MvPolynomial (SevenIndexConstraint r × Fin d) K))) * prime_bound_of_valuation_reduction

end polynomial_factorization_condition

open polynomial_factorization_condition in
theorem polynomial_factorization : polynomial_factorization_condition := by
  intro K _ d r h δ G c i h0 hh _
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hsum⟩ := exists_graph_polynomials_degree_bound (r := r) h (δ i) G i h0 hh
  refine ⟨Q₁, Q₂, -(X (SevenIndexConstraint.auxiliary_variable_polynomial_transform, i) ^ δ i * constraint_polynomial r i c G), hQ₁, hQ₂, ?_, ?_⟩
  · rw [totalDegree_neg]
    have := totalDegree_mul (X (SevenIndexConstraint.auxiliary_variable_polynomial_transform, i) ^ δ i : MvPolynomial (SevenIndexConstraint r × Fin d) K)
      (constraint_polynomial r i c G)
    have := graph_term_total_degree_le (r := r) i c G
    simp only [totalDegree_X_pow] at *
    omega
  · have hg : constraint_polynomial r i c G * (auxiliary_graph_polynomial r i - C c) = auxiliary_graph_polynomial r i ^ G - C c ^ G :=
      geom_sum₂_mul _ _ _
    have hb : scalar_coordinate_polynomial K d r c i = auxiliary_graph_polynomial r i - C c := rfl
    rw [hb]
    linear_combination (-1 : MvPolynomial (SevenIndexConstraint r × Fin d) K) * hsum + X
        (SevenIndexConstraint.auxiliary_variable_polynomial_transform, i) ^ δ i * hg

end w_arith.ridout_form_condition.NaturalScalarFamilyCondition

end

end

section

noncomputable section
namespace w_arith.ridout_form_condition.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm w_arith.ridout_form_condition

namespace polynomial_system_vanishing_condition

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

variable (p m) in
private def masked_power_weight (v : RelationTerm (exponent_vector 3 (m + 1))) : ℤ := if v.1.1 = 1 then 0 else (p : ℤ) ^ v.1.2

omit [Fact p.Prime] in
private theorem witt_coefficient_condition_of_variables (σ : ℤ) (t : Fin 3) :
    MultivariatePolynomial_2.witt_coefficient_condition (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K fun v => σ * masked_power_weight p m v) (if t = 1 then 0 else σ) m
        (exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K t) := by
  intro j hj
  have hj' : j < exponent_vector 3 (m + 1) t := Nat.lt_succ_of_le hj
  let w : RelationTerm (exponent_vector 3 (m + 1)) := ⟨(t, j), hj'⟩
  have hc : (exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K t).coeff j = X w := by
    rw [exists_universal_support_polynomial, WittVector.coeff_mk, dite_eq_left hj']
  have hw : (if t = 1 then 0 else σ) * (p : ℤ) ^ j = σ * masked_power_weight p m w := by
    by_cases ht : t = 1 <;> simp [masked_power_weight, w, ht]
  rw [hc, hw]
  exact MultivariatePolynomial_2.variable_mem_weighted_polynomial_filtration (R := K) (fun v => σ * masked_power_weight p m v) w

private theorem witt_map_constant_bound (σ : ℤ) (θ : WittVector p K) :
    MultivariatePolynomial_2.witt_coefficient_condition (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K fun v => σ * masked_power_weight p m v) 0 m
        (WittVector.map (C : K →+* Pol_101 K (exponent_vector 3 (m + 1))) θ) := by
  intro j _
  rw [WittVector.map_coeff, zero_mul]
  exact MultivariatePolynomial_2.constant_mem_weight_zero_2 _ _

private theorem witt_lift_weight_bound (σ : ℤ) (θ : WittVector p K) (e : ℕ) (i : Fin 2) :
    MultivariatePolynomial_2.witt_coefficient_condition (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K fun v => σ * masked_power_weight p m v) σ m (witt_coordinate_lift_of_vector_1 p K m θ e i) := by
  have h0 := witt_coefficient_condition_of_variables (p := p) (K := K) (m := m) σ 0
  have h1 := witt_coefficient_condition_of_variables (p := p) (K := K) (m := m) σ 1
  have h2 := witt_coefficient_condition_of_variables (p := p) (K := K) (m := m) σ 2
  rw [ite_eq_right (by decide)] at h0 h2
  rw [ite_eq_left rfl] at h1
  have hθ := ((witt_map_constant_bound σ θ).mul h0).ideal_morphism_transport (zero_add σ)
  have hl := ((h1.pow e).mul h2).ideal_morphism_transport (δ := σ) (by ring)
  fin_cases i
  · exact h0
  · exact hθ.add hl

private theorem relation_weight_eq_sum {θ : WittVector p K} {e : ℕ} {a : Mat_100 (exponent_vector 2 (m + 1))} {c : K}
    {b : Mat_100 (exponent_vector 3 (m + 1))} (hb : b ∈ (ev K _ (witt_coordinate_lift_of_vector_1 p K m θ e) (monomial a c)).support) :
    Finsupp.weight (masked_power_weight p m) b = ∑ i, (exists_ring_maps_with_nilpotent_images p a i : ℤ) := by
  have key : ∀ σ : ℤ, σ * Finsupp.weight (masked_power_weight p m) b ≤ σ * ∑ i, (exists_ring_maps_with_nilpotent_images p a i : ℤ) := by
    intro σ
    have exi_115 : ev K _ (witt_coordinate_lift_of_vector_1 p K m θ e) (monomial a c) ∈
        (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K fun v => σ * masked_power_weight p m v).F (σ * ∑ i, (exists_ring_maps_with_nilpotent_images p a i : ℤ)) := by
      refine witt_eval_mem_filtration (K := K) (dep := exponent_vector 2 (m + 1)) (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K fun v => σ * masked_power_weight p m v)
          (MultivariatePolynomial_2.monotone_weight_filtration _)
        (fun c => ?_) (z := witt_coordinate_lift_of_vector_1 p K m θ e) (g := fun _ => σ)
            (fun i j hj => ?_) fun a' ha' => ?_
      · rw [algebraMap_eq]; exact MultivariatePolynomial_2.constant_mem_weight_zero_2 _ c
      · exact witt_lift_weight_bound σ θ e i j (Nat.le_of_lt_succ hj)
      · rw [Finset.mem_singleton.1 (support_monomial_subset ha'), Finset.mul_sum]
    have hle := MultivariatePolynomial_2.mem_weight_filtration_iff_1.1 exi_115 b hb
    have hσ : Finsupp.weight (fun v => σ * masked_power_weight p m v) b = σ * Finsupp.weight (masked_power_weight p m) b := by
      simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_smul_comm]
    rwa [hσ] at hle
  have h1 := key 1
  have h2 := key (-1)
  linarith

omit [Fact p.Prime] in
private theorem multi_index_weight_eq_sum (a : Mat_100 (exponent_vector 2 (m + 1))) :
    Finsupp.weight (relation_term_weight_2 p (exponent_vector 2 (m + 1))) a = ∑ i, exists_ring_maps_with_nilpotent_images p a i := by
  induction a using Finsupp.induction_linear with
  | zero => simp [exists_ring_maps_with_nilpotent_images]
  | add a b ha hb =>
    rw [map_add, ha, hb, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp [exists_ring_maps_with_nilpotent_images]
  | single v k =>
    rw [Finsupp.weight_single, Finset.sum_eq_single v.1.1]
    · simp [exists_ring_maps_with_nilpotent_images, relation_term_weight_2, Finsupp.weight_single]
    · intro i _ hi
      simp [exists_ring_maps_with_nilpotent_images, Finsupp.weight_single, Ne.symm hi]
    · simp

private theorem exists_support_of_evaluated_derivative {θ : WittVector p K} {e : ℕ} {I : Mat_100 (exponent_vector 2 (m + 1))}
    {P : Pol_101 K (exponent_vector 2 (m + 1))} {b : Mat_100 (exponent_vector 3 (m + 1))}
    (hb : b ∈ (ev K _ (witt_coordinate_lift_of_vector_1 p K m θ e) (D p K I P)).support) :
    ∃ a ∈ P.support, (Finsupp.weight (relation_term_weight_2 p (exponent_vector 2 (m + 1))) a : ℤ) =
      Finsupp.weight (masked_power_weight p m) b + Finsupp.weight (relation_term_weight_2 p (exponent_vector 2 (m + 1))) I := by
  classical
  rw [(D p K I P).as_sum, map_sum] at hb
  obtain ⟨a', ha', hb'⟩ := Finset.mem_biUnion.1 (support_sum hb)
  obtain ⟨a, ha, hlo_166⟩ := exists_support_of_derivative_support ha'
  refine ⟨a, ha, ?_⟩
  rw [relation_weight_eq_sum hb', multi_index_weight_eq_sum, multi_index_weight_eq_sum, hlo_166]
  simp [Finset.sum_add_distrib]

private theorem mem_witt_weight_of_support {θ : WittVector p K} {e : ℕ} {g : ℝ}
    {P P' : Pol_101 K (exponent_vector 2 (m + 1))} {N : ℕ}
    (h : P + P' ∈ witt_weight_submodule_1 p K m θ e g)
    (hP : ∀ a ∈ P.support, Finsupp.weight (relation_term_weight_2 p (exponent_vector 2 (m + 1))) a = N)
    (hP' : ∀ a ∈ P'.support, Finsupp.weight (relation_term_weight_2 p (exponent_vector 2 (m + 1))) a ≠ N) :
    P ∈ witt_weight_submodule_1 p K m θ e g := by
  simp only [witt_weight_submodule_1, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.coe_comp,
      Function.comp_apply,
    AlgHom.toLinearMap_apply] at h ⊢
  intro I
  have hI : ∀ b ∈ (ev K _ (witt_coordinate_lift_of_vector_1 p K m θ e) (D p K I (P + P'))).support,
      g - ((e : ℝ) + m + 1) * finrank_adjoin_le_card_of_galois_labels p 1 I ≤ (b (relation_term_value m) : ℝ) / (p : ℝ) ^ m := h I
  show ∀ b ∈ (ev K _ (witt_coordinate_lift_of_vector_1 p K m θ e) (D p K I P)).support,
    g - ((e : ℝ) + m + 1) * finrank_adjoin_le_card_of_galois_labels p 1 I ≤ (b (relation_term_value m) : ℝ) / (p : ℝ) ^ m
  intro b hb
  refine hI b ?_
  have hb' : b ∉ (ev K _ (witt_coordinate_lift_of_vector_1 p K m θ e) (D p K I P')).support := fun hb' => by
    obtain ⟨a, ha, hd⟩ := exists_support_of_evaluated_derivative hb
    obtain ⟨a', ha', hd'⟩ := exists_support_of_evaluated_derivative hb'
    refine hP' a' ha' ?_
    have := hP a ha
    omega
  rw [map_add, map_add, mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    notMem_support_iff.1 hb', add_zero]
  exact mem_support_iff.1 hb

end polynomial_system_vanishing_condition

open polynomial_system_vanishing_condition in
theorem polynomial_vanishing_condition_holds_1 : polynomial_system_vanishing_condition := by
  intro p _ K _ m q θ R l T s P N h
  classical
  set P₁ := weightedHomogeneousComponent (relation_term_weight_2 p (exponent_vector 2 (m + 1))) N P
  have hc : ∀ a, P₁.coeff a =
      if Finsupp.weight (relation_term_weight_2 p (exponent_vector 2 (m + 1))) a = N then P.coeff a else 0 := fun a =>
    coeff_weightedHomogeneousComponent _ _ _
  have hsupp : ∀ a ∈ P₁.support, Finsupp.weight (relation_term_weight_2 p (exponent_vector 2 (m + 1))) a = N ∧
      a ∈ P.support :=
    fun a ha => by
      rw [mem_support_iff, hc] at ha
      simpa using ha
  have h_mem_588 : ∀ a ∈ (P - P₁).support, Finsupp.weight (relation_term_weight_2 p (exponent_vector 2 (m + 1))) a ≠ N :=
      fun a ha hw => by
    rw [mem_support_iff, coeff_sub, hc, ite_eq_left hw, sub_self] at ha
    exact ha rfl
  simp only [witt_family_submodule, Submodule.mem_inf, Submodule.mem_iInf] at h ⊢
  refine ⟨mem_iff_support_weight_le.2 fun a ha => mem_iff_support_weight_le.1 h.1 a (hsupp a ha).2, fun v e he torsion_points_modular_matrix_property => ?_⟩
  refine mem_witt_weight_of_support (P' := P - P₁) ?_ (fun a ha => (hsupp a ha).1) h_mem_588
  rw [add_sub_cancel]
  exact h.2 v e he torsion_points_modular_matrix_property

end w_arith.ridout_form_condition.NaturalScalarFamilyCondition

end

end
