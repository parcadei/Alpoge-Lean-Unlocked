import P.ExistsGeometricBoundOfGenerators_M29086
import P.EffectiveFormBoundMono_M51896

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial w_arith.V w_arith.V.CoprimeSumHypotheses PolynomialSubstitution_12

namespace polynomial_composition_condition_2

variable {s r : ℕ} {φ : Type}

theorem prod_pow_add_single_1 [Fintype φ] [DecidableEq φ] {R : Type} [CommMonoid R]
    (F : polynomial_variable_type_1 s r φ → R) (i₀ : polynomial_variable_type_1 s r φ) (n : ℕ) :
    ∏ i, F i ^ PolynomialSubstitution_12.parametrization_of_codim_one i₀ n i = F i₀ ^ n := by
  simp [PolynomialSubstitution_12.parametrization_of_codim_one, pow_ite]

theorem valuation_le_of_differential_comparison {ι : Type} [Fintype ι] (κ : ValuativeRankOneBounds ι) (D W : ℕ) :
    κ.coordinate_pow_mem_of_homogeneous_system D W ≤ D + W + 2 * ∑ l, (κ.e l).natAbs + 1 := by
  unfold ValuativeRankOneBounds.coordinate_pow_mem_of_homogeneous_system
  generalize κ.kind = k
  fin_cases k <;> simp
  omega

theorem sum_nat_abs_le_sq {κ : ValuativeRankOneBounds (Fin s ⊕ Fin r)} {W : ℕ} (h : κ.valuation_weight_bound W) :
    ∑ l, (κ.e l).natAbs ≤ (s + r) * W := by
  calc ∑ l, (κ.e l).natAbs ≤ ∑ _l : Fin s ⊕ Fin r, W := Finset.sum_le_sum fun l _ => h.1 l
    _ = (s + r) * W := by simp

theorem variable_exponent_le_place_degree [Fintype φ] [DecidableEq φ] {P : SplitIndexSystem s r φ} {D W T θ g : ℕ}
    (hP : P.RankLevelSizeBounds W T θ g) (hg : s + r + D + W ≤ g) (j : Fin (s + 1)) (f : φ)
    (i : polynomial_variable_type_1 s r φ) : variable_exponent P D W j f i ≤ place_degree_bound g := by
  obtain ⟨-, -, -, h_loc_1720, hG, -⟩ := hP
  have h1 := valuation_le_of_differential_comparison (P.shape f) D W
  have h2 := sum_nat_abs_le_sq (h_loc_1720 f)
  have h3 := (hG (j : ℕ)).1
  have h4 : (s + r) * W ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  have hs : ∀ (i₀ : polynomial_variable_type_1 s r φ) n, PolynomialSubstitution_12.parametrization_of_codim_one i₀ n i ≤ n := fun i₀ n => by
    unfold PolynomialSubstitution_12.parametrization_of_codim_one
    split_ifs <;> omega
  have hk : variable_exponent P D W j f i ≤ (P.shape f).coordinate_pow_mem_of_homogeneous_system D W + P.G j := by
    have h5 := hs (branch_index (P.shape f).real) ((P.shape f).coordinate_pow_mem_of_homogeneous_system D W)
    have abv_100 := hs distinguished_variable (P.G j)
    simp only [variable_exponent, Pi.add_apply]
    split_ifs
    · omega
    · simp only [Pi.zero_apply]
      omega
  unfold place_degree_bound
  nlinarith

theorem split_polynomial_evaluation_formula [Fintype φ] [DecidableEq φ] (P : SplitIndexSystem s r φ) (𝓛 : PointedFieldExtension (Fin s) r)
    (D W : ℕ) {R : Type} [CommRing R] (c : 𝓛.γ → R) (x : polynomial_index_family s r φ → R) (j : Fin (s + 1))
    (f : φ) : ∏ i, eval_nested_mv_polynomial c x (split_index_polynomial P 𝓛 i) ^ variable_exponent P D W j f i =
      eval_nested_mv_polynomial c x (eventually_norm_sub_fderiv_le_second_variable (P.shape f).real) ^ (P.shape f).coordinate_pow_mem_of_homogeneous_system D W *
        eval_nested_mv_polynomial c x (size (P.shape f).real) ^ P.G j := by
  simp only [variable_exponent, Pi.add_apply, pow_add, Finset.prod_mul_distrib, prod_pow_add_single_1]
  cases (P.shape f).real
  · simp [split_index_polynomial, branch_index, size]
  · simp only [↓reduceIte, prod_pow_add_single_1]
    simp [split_index_polynomial, branch_index, distinguished_variable, size]

end polynomial_composition_condition_2

open polynomial_composition_condition_2 in
theorem polynomial_composition_property : polynomial_composition_condition_2 := by
  intro hFE s r D W T θ e t g φ _ _ P 𝓛 h_loc_4613 R _ c x E hE z f j κ u v
  obtain ⟨hP, -, hg⟩ := h_loc_4613
  have hden : E * ∏ i, eval_nested_mv_polynomial c x (split_index_polynomial P 𝓛 i) ^ place_degree_bound g = 1 := by
    rw [mul_comm, ← hE]
    simp [exists_denominator_of_polynomial_relation, map_prod, map_pow]
  have key := hFE R (polynomial_variable_type_1 s r φ) (fun i => eval_nested_mv_polynomial c x (split_index_polynomial P 𝓛 i)) (place_degree_bound g)
    (variable_exponent P D W j f) E (eval_nested_mv_polynomial c x (coordinate_poly_1 P 𝓛 D T j f))
    (fun i => variable_exponent_le_place_degree hP (by omega) j f i) hden
  rw [split_polynomial_evaluation_formula] at key
  calc z.β (some j) f * u ^ κ.coordinate_pow_mem_of_homogeneous_system D W * v ^ P.G j
      = E * (eval_nested_mv_polynomial c x (coordinate_poly_1 P 𝓛 D T j f) * ∏ i, eval_nested_mv_polynomial c x (split_index_polynomial P 𝓛 i) ^
          (place_degree_bound g - variable_exponent P D W j f i)) * (eval_nested_mv_polynomial c x (eventually_norm_sub_fderiv_le_second_variable (P.shape f).real) ^
          (P.shape f).coordinate_pow_mem_of_homogeneous_system D W * eval_nested_mv_polynomial c x (size (P.shape f).real) ^ P.G j) := by
        simp only [z, κ, u, v, weighted_level_of_coordinates, option_coordinate_poly, exists_affine_germ_fraction, Option.elim, map_mul,
          map_prod, map_pow]
        ring
    _ = eval_nested_mv_polynomial c x (coordinate_poly_1 P 𝓛 D T j f) := key
    _ = _ := by simp [z, weighted_level_of_coordinates, coordinate_poly_1, map_prod, map_pow]

end w_arith.FixedDegree_1

end

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 PolynomialSubstitution_12
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)

namespace specialization_preserves_constraints

variable {s r : ℕ} {φ : Type} (P : SplitIndexSystem s r φ) (𝓛 : PointedFieldExtension (Fin s) r)

private theorem effective_form_bound_mono {σ : Type} {a b : ℕ} {p : MvPolynomial σ ℤ} (h : a ≤ b)
    (hp : Bounded_1 a p) : Bounded_1 b p :=
  (bombieri_lang_height_conjecture_holds_1 σ σ a b p 0).1 h hp

private theorem degree_coeff_bound_variable {σ : Type} (v : σ) : Bounded_1 1 (X v : MvPolynomial σ ℤ) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ 1 1 0 0).2.2.1 v

private theorem bounded_of_variable_or_constant {σ : Type} : Bounded_1 1 (1 : MvPolynomial σ ℤ) := by
  have h := (bombieri_lang_height_conjecture_holds_1 σ σ 1 1 0 0).2.2.2.1 1 (by norm_num)
  simpa using h

private theorem bounded_zero_1 {σ : Type} : Bounded_1 1 (0 : MvPolynomial σ ℤ) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ 1 1 0 0).2.1

private theorem bounded_coordinate_relations (j : ℕ) (l : Fin s ⊕ Fin r) (k : Fin (s + r)) :
    Bounded_1 1 (P.valuation_comparison_of_linear_forms (polynomial_level_representation (γ := 𝓛.γ)) j l k) := by
  unfold SplitIndexSystem.valuation_comparison_of_linear_forms
  split_ifs
  · exact degree_coeff_bound_variable _
  · exact bounded_of_variable_or_constant
  · exact bounded_zero_1

private theorem polynomial_component_bound (j : ℕ) :
    Bounded_1 ((s + r) * (1 + (s + r))) (split_index_polynomial_1 (γ := 𝓛.γ) P j) := by
  have h := (bombieri_lang_height_conjecture_holds_1 (𝓛.γ ⊕ polynomial_index_family s r φ) (Fin (s + r)) 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    ((P.valuation_comparison_of_linear_forms (polynomial_level_representation (γ := 𝓛.γ)) j).submatrix finSumFinEquiv.symm id)
    (fun i k => bounded_coordinate_relations P 𝓛 j _ _)
  simpa [split_index_polynomial_1, Fintype.card_fin] using h

private theorem etale_jacobian_bound {g : ℕ} (h_arg_14030 : 𝓛.Pol_100 g) :
    Bounded_1 (r * (2 * g + r)) (etale_jacobian_matrix (φ := φ) 𝓛) := by
  have hρ : ∀ i, Bounded_1 g (rename (Equiv.sumAssoc 𝓛.γ (Fin s) (Fin r)).symm (𝓛.ρ i)) := fun i =>
    (bombieri_lang_height_conjecture_holds_1 (𝓛.γ ⊕ (Fin s ⊕ Fin r)) ((𝓛.γ ⊕ Fin s) ⊕ Fin r) g g (𝓛.ρ i) 0).2.2.2.2.2.2.2.2.2.1
        (h_arg_14030.2.2 i) _
  have hd : ∀ i (k : Fin r), Bounded_1 (2 * g)
      (pderiv (.inr k) (rename (Equiv.sumAssoc 𝓛.γ (Fin s) (Fin r)).symm (𝓛.ρ i))) := fun i k =>
    (bombieri_lang_height_conjecture_holds_1 ((𝓛.γ ⊕ Fin s) ⊕ Fin r) Unit g g _ 0).2.2.2.2.2.2.2.2.1 (hρ i) _
  have dif_105 := (bombieri_lang_height_conjecture_holds_1 ((𝓛.γ ⊕ Fin s) ⊕ Fin r) (Fin r)
      (2 * g) 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (Matrix.of fun i k => pderiv (.inr k)
        (rename (Equiv.sumAssoc 𝓛.γ (Fin s) (Fin r)).symm (𝓛.ρ i)))
    (fun i k => hd i k)
  rw [Fintype.card_fin] at dif_105
  exact (bombieri_lang_height_conjecture_holds_1 ((𝓛.γ ⊕ Fin s) ⊕ Fin r)
      (𝓛.γ ⊕ polynomial_index_family s r φ) _ 1 _ 0).2.2.2.2.2.2.2.2.2.1 dif_105 _

private theorem split_index_polynomial_bound [Fintype φ] {D W T θ e t g : ℕ}
    (h_loc_4613 : split_system_bounds D W T θ e t g P 𝓛)
    (i : polynomial_variable_type_1 s r φ) : Bounded_1 ((g + 2) ^ 4) (split_index_polynomial P 𝓛 i) := by
  have hsr : s + r ≤ g := by have := h_loc_4613.2.2; omega
  have h4 : (g + 2) * (g + 2) ≤ (g + 2) ^ 4 := by
    rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : 1 ≤ (g + 2) ^ 4 := Nat.one_le_pow _ _ (by omega)
  rcases i with l | a | u | j | ⟨j, f, k⟩ | u
  · exact effective_form_bound_mono h1 (degree_coeff_bound_variable _)
  · exact effective_form_bound_mono h1 (degree_coeff_bound_variable _)
  · exact effective_form_bound_mono h1 (degree_coeff_bound_variable _)
  · refine effective_form_bound_mono ?_ (polynomial_component_bound P 𝓛 j)
    exact le_trans (Nat.mul_le_mul (by omega) (by omega)) h4
  · show Bounded_1 _ (matrix_entry_poly j f (k, k))
    simp only [matrix_entry_poly, le_refl, ↓reduceIte]
    exact effective_form_bound_mono h1 (degree_coeff_bound_variable _)
  · refine effective_form_bound_mono ?_ (etale_jacobian_bound 𝓛 h_loc_4613.2.1)
    have hr : r ≤ g := by omega
    have : r * (2 * g + r) ≤ (g + 2) * (3 * g + 2) := Nat.mul_le_mul (by omega) (by omega)
    have : (g + 2) * (3 * g + 2) ≤ (g + 2) * ((g + 2) * (g + 2)) :=
        Nat.mul_le_mul le_rfl (by nlinarith)
    have : (g + 2) * ((g + 2) * (g + 2)) ≤ (g + 2) ^ 4 := by
      have : (g + 2) ^ 3 ≤ (g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      calc (g + 2) * ((g + 2) * (g + 2)) = (g + 2) ^ 3 := by ring
        _ ≤ _ := this
    omega

variable [Fintype φ] {R : Type} [CommRing R] (c : 𝓛.γ → R) (x : polynomial_index_family s r φ → R)

private theorem eval_relation_eq_product (g : ℕ) :
    eval_nested_mv_polynomial c x (exists_denominator_of_polynomial_relation P 𝓛 g) = ∏ i, eval_nested_mv_polynomial c x (split_index_polynomial P 𝓛 i) ^ place_degree_bound g := by
  simp [exists_denominator_of_polynomial_relation, map_prod, map_pow]

private theorem split_index_degree_estimate (g : ℕ) (k : polynomial_variable_type_1 s r φ → ℕ) (a : Poly 𝓛.γ s r φ) :
    eval_nested_mv_polynomial c x (exists_affine_germ_fraction P 𝓛 g k a) =
      eval_nested_mv_polynomial c x a * ∏ i, eval_nested_mv_polynomial c x (split_index_polynomial P 𝓛 i) ^ (place_degree_bound g - k i) := by
  simp [exists_affine_germ_fraction, map_mul, map_prod, map_pow]

private theorem exists_bounded_nested_representation (hFE : multivariate_polynomial_condition_21) {g : ℕ}
    (h_loc_19293 : ∀ k a, Bounded_1 ((g + 2) ^ 4) a → Bounded_1 ((g + 2) ^ 20) (exists_affine_germ_fraction P 𝓛 g k a))
    (E : R) (hE : eval_nested_mv_polynomial c x (exists_denominator_of_polynomial_relation P 𝓛 g) * E = 1) (a : Poly 𝓛.γ s r φ)
    (ha : Bounded_1 ((g + 2) ^ 4) a) :
    ∃ A : MvPolynomial (𝓛.γ ⊕ polynomial_index_family s r φ) ℤ, A.totalDegree ≤ (g + 2) ^ 20 ∧
      eval_nested_mv_polynomial c x a = E * eval_nested_mv_polynomial c x A := by
  have hle_121 : E * ∏ i, eval_nested_mv_polynomial c x (split_index_polynomial P 𝓛 i) ^ place_degree_bound g = 1 := by
    rw [← eval_relation_eq_product, mul_comm]; exact hE
  have h := hFE R (polynomial_variable_type_1 s r φ) (fun i => eval_nested_mv_polynomial c x (split_index_polynomial P 𝓛 i)) (place_degree_bound g) 0 E
    (eval_nested_mv_polynomial c x a) (fun _ => Nat.zero_le _) hle_121
  simp only [Pi.zero_apply, Nat.sub_zero, pow_zero, Finset.prod_const_one, mul_one] at h
  refine ⟨exists_affine_germ_fraction P 𝓛 g 0 a, (h_loc_19293 0 a ha).1, ?_⟩
  rw [split_index_degree_estimate]
  simp only [Pi.zero_apply, Nat.sub_zero]
  exact h.symm

private theorem exists_nested_eval_lift [DecidableEq φ] (hFE : multivariate_polynomial_condition_21) {g : ℕ}
    (h_loc_19293 : ∀ k a, Bounded_1 ((g + 2) ^ 4) a → Bounded_1 ((g + 2) ^ 20) (exists_affine_germ_fraction P 𝓛 g k a))
    (E : R) (hE : eval_nested_mv_polynomial c x (exists_denominator_of_polynomial_relation P 𝓛 g) * E = 1) (i : polynomial_variable_type_1 s r φ) :
    ∃ a', eval_nested_mv_polynomial c x (split_index_polynomial P 𝓛 i) * a' = 1 ∧
      ∃ A : MvPolynomial (𝓛.γ ⊕ polynomial_index_family s r φ) ℤ, A.totalDegree ≤ (g + 2) ^ 20 ∧
        a' = E * eval_nested_mv_polynomial c x A := by
  have hle_121 : E * ∏ i, eval_nested_mv_polynomial c x (split_index_polynomial P 𝓛 i) ^ place_degree_bound g = 1 := by
    rw [← eval_relation_eq_product, mul_comm]; exact hE
  have hk : ∀ i', parametrization_of_codim_one i 1 i' ≤ place_degree_bound g := by
    intro i'
    have : 1 ≤ (g + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
    unfold parametrization_of_codim_one place_degree_bound
    split_ifs <;> omega
  have h := hFE R (polynomial_variable_type_1 s r φ) (fun i => eval_nested_mv_polynomial c x (split_index_polynomial P 𝓛 i)) (place_degree_bound g)
    (parametrization_of_codim_one i 1) E 1 hk hle_121
  have height_bound_prod : ∏ i', eval_nested_mv_polynomial c x (split_index_polynomial P 𝓛 i') ^ parametrization_of_codim_one i 1 i' =
      eval_nested_mv_polynomial c x (split_index_polynomial P 𝓛 i) := by
    rw [Finset.prod_eq_single i]
    · simp [parametrization_of_codim_one]
    · intro b _ hb; simp [parametrization_of_codim_one, hb]
    · simp
  rw [height_bound_prod] at h
  refine ⟨E * eval_nested_mv_polynomial c x (exists_affine_germ_fraction P 𝓛 g (parametrization_of_codim_one i 1) 1), ?_,
    exists_affine_germ_fraction P 𝓛 g (parametrization_of_codim_one i 1) 1, (h_loc_19293 _ 1
        (effective_form_bound_mono (Nat.one_le_pow _ _ (by omega)) bounded_of_variable_or_constant)).1, rfl⟩
  rw [split_index_degree_estimate, map_one]
  linear_combination h

end specialization_preserves_constraints

open specialization_preserves_constraints in
theorem specialization_preserves_constraints_proof : specialization_preserves_constraints := by
  intro hFE h_le_5518 blo_104 s r D W T θ e t g φ _ _ P 𝓛 h_loc_4613 h_loc_19293 R _ c x E hE q q' z
  have key : ∀ i, q' (eval_nested_mv_polynomial c x (split_index_polynomial P 𝓛 i)) := fun i =>
    ⟨exists_bounded_nested_representation P 𝓛 c x hFE h_loc_19293 E hE _ (split_index_polynomial_bound P 𝓛 h_loc_4613 i),
      exists_nested_eval_lift P 𝓛 c x hFE h_loc_19293 E hE i⟩
  have bounded_field_representation_one : q' 1 := by
    have h1 : Bounded_1 ((g + 2) ^ 4) (1 : Poly 𝓛.γ s r φ) :=
      effective_form_bound_mono (Nat.one_le_pow _ _ (by omega)) bounded_of_variable_or_constant
    obtain ⟨A, hA, hA'⟩ := exists_bounded_nested_representation P 𝓛 c x hFE h_loc_19293 E hE 1 h1
    rw [map_one] at hA'
    exact ⟨⟨A, hA, hA'⟩, 1, mul_one 1, A, hA, hA'⟩
  refine ⟨⟨fun l => key (.inl l), fun a => ⟨key (.inr (.inl a)), ?_⟩, fun j =>
    ⟨?_, fun f i => key (.inr (.inr (.inr (.inr (.inl (j, f, i))))))⟩⟩, ?_⟩
  · cases a
    · show q' (eval_nested_mv_polynomial c x (size false))
      simp only [size, Bool.false_eq_true, ↓reduceIte, map_one]
      exact bounded_field_representation_one
    · exact key (.inr (.inr (.inl ())))
  · rw [← (h_le_5518 s r φ 𝓛.γ R P c x z (fun _ _ => rfl)).2 j]
    exact key (.inr (.inr (.inr (.inl j))))
  · show q' (eval (fun l => eval_nested_mv_polynomial c x (exists_geometric_bound_of_generators l)) _)
    rw [blo_104 s r φ R 𝓛 c x]
    exact key (.inr (.inr (.inr (.inr (.inr ())))))

end w_arith.FixedDegree_1

end

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 PolynomialSubstitution_12

private lemma bounded_mv_polynomial_variable_of_one_le {σ : Type} {n : ℕ} (hn : 1 ≤ n) (v : σ) :
    Bounded_1 n (X v : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_X]; exact hn, ?_⟩
  rw [support_X]
  simpa using Nat.one_le_two_pow

private lemma bounded_one_3 {σ : Type} (n : ℕ) : Bounded_1 n (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [support_one]
  simpa using Nat.one_le_two_pow

private lemma boolean_coordinate_size_bound {γ : Type} {s r : ℕ} {φ : Type} {n : ℕ} (hn : 1 ≤ n) (a : Bool) :
    Bounded_1 n (size (γ := γ) (s := s) (r := r) (φ := φ) a) := by
  cases a
  · exact bounded_one_3 n
  · exact bounded_mv_polynomial_variable_of_one_le hn _

private lemma polynomial_relation_of_invertible_denominator (hF : multivariate_polynomial_condition_21) {s r : ℕ} {φ : Type} [Fintype φ]
    (P : SplitIndexSystem s r φ) (𝓛 : PointedFieldExtension (Fin s) r) (g : ℕ) {R : Type} [CommRing R] (c : 𝓛.γ → R)
    (x : polynomial_index_family s r φ → R) (E : R) (hE : eval_nested_mv_polynomial c x (exists_denominator_of_polynomial_relation P 𝓛 g) * E = 1)
    (a : Poly 𝓛.γ s r φ) : eval_nested_mv_polynomial c x a = E * eval_nested_mv_polynomial c x (exists_affine_germ_fraction P 𝓛 g 0 a) := by
  have hle_121 : E * ∏ i, eval_nested_mv_polynomial c x (split_index_polynomial P 𝓛 i) ^ place_degree_bound g = 1 := by
    rw [mul_comm]
    simpa [exists_denominator_of_polynomial_relation, map_prod, map_pow] using hE
  have h := hF R (polynomial_variable_type_1 s r φ) (fun i => eval_nested_mv_polynomial c x (split_index_polynomial P 𝓛 i)) (place_degree_bound g) 0 E
    (eval_nested_mv_polynomial c x a) (fun _ => Nat.zero_le _) hle_121
  simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one, Nat.sub_zero] at h
  simp only [exists_affine_germ_fraction, map_mul, map_prod, map_pow, Pi.zero_apply, Nat.sub_zero]
  exact h.symm

theorem exists_bounded_nested_eval_representation : weighted_level_bounded_degree_representation := by
  intro hF s r D W T θ e t g φ _ _ P 𝓛 _ hfr h_loc_576 R _ c x E hE q
  have hpos : 1 ≤ (g + 2) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have free : ∀ a, Bounded_1 ((g + 2) ^ 4) a → q (eval_nested_mv_polynomial c x a) := fun a ha =>
    ⟨_, (hfr 0 a ha).1, polynomial_relation_of_invertible_denominator hF P 𝓛 g c x E hE a⟩
  have exists_uniform_residue_bound : ∀ j f i, q (E * eval_nested_mv_polynomial c x (variable_substitution_1 P 𝓛 g j f i)) := fun j f i =>
    ⟨_, (h_loc_576 j f i).1, rfl⟩
  have exists_valuation_extension_adjoin : ∀ j f i a, variable_substitution_1 P 𝓛 g j f i = exists_affine_germ_fraction P 𝓛 g 0 a → q (eval_nested_mv_polynomial c x a) :=
    fun j f i a h => ⟨_, (h_loc_576 j f i).1, by rw [h]; exact polynomial_relation_of_invertible_denominator hF P 𝓛 g c x E hE a⟩
  refine ⟨fun l => ⟨free _ (bounded_mv_polynomial_variable_of_one_le hpos _), fun k => free _ (bounded_mv_polynomial_variable_of_one_le hpos _)⟩,
    fun a => ⟨free _ (bounded_mv_polynomial_variable_of_one_le hpos _), free _ (boolean_coordinate_size_bound hpos a)⟩, fun j f i => ?_⟩
  rcases i with (((_ | l) | l) | q') | (_ | q')
  · exact exists_valuation_extension_adjoin 0 f (.inl (.inl (.inl none))) _ rfl
  · exact exists_uniform_residue_bound 0 f _
  · exact exists_uniform_residue_bound 0 f _
  · exact exists_uniform_residue_bound _ f _
  · exact exists_valuation_extension_adjoin 0 f (.inr none) _ rfl
  · exact exists_valuation_extension_adjoin (j.getD 0) f (.inr (some q')) _ rfl

end w_arith.FixedDegree_1

end

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 PolynomialSubstitution_12

namespace scaled_coordinate_evaluation

variable {s r g : ℕ} {φ : Type} [Fintype φ] {R : Type} [CommRing R]

theorem eval_germ_fraction_mul (hF : multivariate_polynomial_condition_21) (P : SplitIndexSystem s r φ) (𝓛 : PointedFieldExtension (Fin s) r)
    (c : 𝓛.γ → R) (x : polynomial_index_family s r φ → R) (E : R)
    (hden : eval_nested_mv_polynomial c x (exists_denominator_of_polynomial_relation P 𝓛 g) * E = 1) (a : Poly 𝓛.γ s r φ) :
    E * eval_nested_mv_polynomial c x (exists_affine_germ_fraction P 𝓛 g 0 a) = eval_nested_mv_polynomial c x a := by
  have hE : E * ∏ i, eval_nested_mv_polynomial c x (split_index_polynomial P 𝓛 i) ^ place_degree_bound g = 1 := by
    rw [exists_denominator_of_polynomial_relation, map_prod] at hden
    simp only [map_pow] at hden
    rw [mul_comm]
    exact hden
  have h := hF R (polynomial_variable_type_1 s r φ) (fun i => eval_nested_mv_polynomial c x (split_index_polynomial P 𝓛 i)) (place_degree_bound g) 0 E
    (eval_nested_mv_polynomial c x a) (fun _ => Nat.zero_le _) hE
  simp only [Pi.zero_apply, Nat.sub_zero, pow_zero, Finset.prod_const_one, mul_one] at h
  rw [exists_affine_germ_fraction, map_mul, map_prod]
  simp only [Pi.zero_apply, Nat.sub_zero, map_pow]
  exact h

end scaled_coordinate_evaluation

open scaled_coordinate_evaluation in
theorem scaled_coordinate_evaluation_holds : scaled_coordinate_evaluation := by
  intro hF s r D W T θ e t g φ _ _ P 𝓛 _ R _ c x E hden z j f
  refine ⟨rfl, ?_⟩
  rintro ((((_ | l) | l) | q) | _ | q) <;>
    simp only [z, SplitIndexSystem.eval2_pderiv_sum_smul_map, weighted_level_of_coordinates, variable_substitution_1, Sum.elim_inl, Sum.elim_inr,
      Option.elim_none, Option.elim_some]
  all_goals exact (eval_germ_fraction_mul hF P 𝓛 c x E hden _).symm

end w_arith.FixedDegree_1

end

namespace w_arith.FixedDegree_1
open PolynomialSubstitution_12

theorem field_evaluation_condition : filtered_witt_construction_satisfies_predicate := by
  intro s r φ F _ P z q ⟨hx, hu, he⟩ l
  rcases l with l | ⟨l, k⟩ | a | _ | ⟨j, f, i, k⟩ | ⟨j, f, i⟩
  · exact (hx l).1
  · exact (hx l).2 k
  · exact (hu a).1
  · exact (hu true).2
  · exact he (some j) f (Sum.inr (some (i, k)))
  · exact he (some j) f (Sum.inl (Sum.inr (none, i)))

end w_arith.FixedDegree_1

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 PolynomialSubstitution_12
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)

namespace subst_eval_nonvanishing_condition

variable {s r : ℕ} {φ γ F : Type} [Field F]

theorem eval_nested_witt_coordinate (c : γ → F) (z : WeightedLevelRepresentation s r φ F) (l : Fin s ⊕ Fin r) :
    eval_nested_mv_polynomial c (filtered_witt_construction z) (exists_geometric_bound_of_generators (γ := γ) (φ := φ) l) = z.x l := by
  simp [eval_nested_mv_polynomial, exists_geometric_bound_of_generators, filtered_witt_construction]

theorem eval_distance_polynomial (c : γ → F) (z : WeightedLevelRepresentation s r φ F) (l : Fin s ⊕ Fin r) (k : Fin s) :
    eval_nested_mv_polynomial c (filtered_witt_construction z) (distance_sq_extrapolation_bound (γ := γ) (φ := φ) l k) = z.ν l k := by
  simp [eval_nested_mv_polynomial, distance_sq_extrapolation_bound, filtered_witt_construction]

theorem eval_gap_polynomial (c : γ → F) (z : WeightedLevelRepresentation s r φ F) (a : Bool) :
    eval_nested_mv_polynomial c (filtered_witt_construction z) (eventually_norm_sub_fderiv_le_second_variable (γ := γ) (s := s) (r := r) (φ := φ) a) = z.u a := by
  simp [eval_nested_mv_polynomial, eventually_norm_sub_fderiv_le_second_variable, filtered_witt_construction]

theorem eval_size_polynomial (c : γ → F) (z : WeightedLevelRepresentation s r φ F) :
    eval_nested_mv_polynomial c (filtered_witt_construction z) (size (γ := γ) (s := s) (r := r) (φ := φ) true) = z.v true := by
  simp [eval_nested_mv_polynomial, size, filtered_witt_construction]

theorem eval_matrix_entry_poly (c : γ → F) (z : WeightedLevelRepresentation s r φ F) (j : Fin (s + 1)) (f : φ) (i : Fin (s + r)) :
    eval_nested_mv_polynomial c (filtered_witt_construction z) (matrix_entry_poly (γ := γ) j f (i, i)) = z.b j f (i, i) := by
  simp [eval_nested_mv_polynomial, matrix_entry_poly, filtered_witt_construction]

end subst_eval_nonvanishing_condition

open subst_eval_nonvanishing_condition in
theorem subst_eval_ne_zero_of_conditions : subst_eval_nonvanishing_condition := by
  intro hF blo_104 s r D W T θ e t g φ _ _ P 𝓛 _ F _ c z hU h_loc_2086
  rw [exists_denominator_of_polynomial_relation, map_prod, Finset.prod_ne_zero_iff]
  intro i _
  rw [map_pow]
  apply pow_ne_zero
  rcases i with l | a | u | j | ⟨j, f, i⟩ | u
  · rw [show split_index_polynomial P 𝓛 (.inl l) = exists_geometric_bound_of_generators l from rfl, eval_nested_witt_coordinate]
    exact hU.1 l
  · rw [show split_index_polynomial P 𝓛 (.inr (.inl a)) = eventually_norm_sub_fderiv_le_second_variable a from rfl, eval_gap_polynomial]
    exact (hU.2.1 a).1
  · rw [show split_index_polynomial P 𝓛 (.inr (.inr (.inl u))) = size true from rfl, eval_size_polynomial]
    exact (hU.2.1 true).2
  · rw [show split_index_polynomial P 𝓛 (.inr (.inr (.inr (.inl j)))) = split_index_polynomial_1 P j from rfl,
      (hF s r φ 𝓛.γ F P c (filtered_witt_construction z) z fun l k => (eval_distance_polynomial c z l k).symm).2]
    exact (hU.2.2 j).1
  · rw [show split_index_polynomial P 𝓛 (.inr (.inr (.inr (.inr (.inl (j, f, i)))))) =
      matrix_entry_poly j f (i, i) from rfl, eval_matrix_entry_poly]
    exact (hU.2.2 j).2 f i
  · rw [show split_index_polynomial P 𝓛 (.inr (.inr (.inr (.inr (.inr u))))) = etale_jacobian_matrix 𝓛 from rfl,
      ← blo_104 s r φ F 𝓛 c (filtered_witt_construction z)]
    simpa only [eval_nested_witt_coordinate] using h_loc_2086

end w_arith.FixedDegree_1

end
