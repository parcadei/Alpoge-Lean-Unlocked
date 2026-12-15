import P.ExistsGeometricBoundOfGenerators_M29086

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 PolynomialSubstitution_12

namespace coordinate_poly_bound_of_split_system

variable {σ : Type}

theorem effective_form_bound_mono (hL : bombieri_lang_height_conjecture_1) {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded_1 g P) : Bounded_1 g' P :=
  (hL σ σ g g' P 0).1 h hP

theorem degree_coeff_bound_variable (hL : bombieri_lang_height_conjecture_1) (i : σ) : Bounded_1 1 (X i : MvPolynomial σ ℤ) :=
  (hL σ σ 0 0 0 0).2.2.1 i

theorem mv_polynomial_mul_bounded_add (hL : bombieri_lang_height_conjecture_1) {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded_1 g P)
    (hQ : Bounded_1 g' Q) : Bounded_1 (g + g') (P * Q) := by
  obtain ⟨-, -, -, -, -, -, hmul, -⟩ := hL σ σ g g' P Q
  exact hmul hP hQ

theorem bounded_pow_1 (hL : bombieri_lang_height_conjecture_1) {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (k : ℕ) :
    Bounded_1 (k * g) (P ^ k) := by
  obtain ⟨-, -, -, -, -, -, -, ten_101, -⟩ := hL σ σ g 0 P 0
  exact ten_101 hP k

theorem bounded_finset_prod {τ : Type} (hL : bombieri_lang_height_conjecture_1) (t : Finset τ) (F : τ → MvPolynomial σ ℤ)
    {n : ℕ} (ht : t.card ≤ n) (hF : ∀ i ∈ t, Bounded_1 1 (F i)) : Bounded_1 n (∏ i ∈ t, F i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, commuting_matrix_polynomial_relation, -⟩ := hL σ τ 1 1 0 0
  have h := (commuting_matrix_polynomial_relation t F hF).2
  rw [mul_one] at h
  exact effective_form_bound_mono hL ht h

theorem uni_113 {s r D T y g : ℕ} (h : s + r + D + T ≤ g) :
    D * (s + r) + (T - 2 * y - 1) * (s + r) ≤ (g + 2) ^ 4 := by
  have hT : T - 2 * y - 1 ≤ T := by omega
  calc D * (s + r) + (T - 2 * y - 1) * (s + r) ≤ D * (s + r) + T * (s + r) := by gcongr
    _ = (D + T) * (s + r) := by ring
    _ ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
    _ ≤ (g + 2) ^ 2 := by nlinarith
    _ ≤ (g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)

end coordinate_poly_bound_of_split_system

open coordinate_poly_bound_of_split_system in
theorem polynomial_elimination_condition_holds_12 : coordinate_poly_bound_of_split_system := by
  intro hL s r D W T θ e t g φ _ _ P 𝓛 hS j f
  obtain ⟨-, -, hg⟩ := hS
  have hc : Bounded_1 (s + r) (∏ l, exists_geometric_bound_of_generators (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) l) :=
    bounded_finset_prod hL Finset.univ _ (by simp) fun l _ => degree_coeff_bound_variable hL _
  have hd : Bounded_1 (s + r)
      (∏ i : Fin (s + r) with j.val ≤ i.val, matrix_entry_poly (γ := 𝓛.γ) (s := s) (r := r) j f (i, i)) :=
    bounded_finset_prod hL _ _ ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin _)) fun i _ => by
      simp only [matrix_entry_poly, le_refl, ↓reduceIte]
      exact degree_coeff_bound_variable hL _
  unfold coordinate_poly_1
  exact effective_form_bound_mono hL (uni_113 (s := s) (r := r) (D := D) (T := T) (y := P.y j) (by omega))
    (mv_polynomial_mul_bounded_add hL (bounded_pow_1 hL hc D) (bounded_pow_1 hL hd _))

end w_arith.FixedDegree_1

end

noncomputable section
namespace w_arith.FixedDegree_1
open w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 PolynomialSubstitution_12

theorem coordinate_substitution_bounds : substitution_and_option_coordinate_bounds := by
  intro s r D W T θ e t g φ _ _ P 𝓛 hF hu hs trace_bound_of_entry_bounds hra hl hi product_index_transfer hcol h_loc_4271
  refine ⟨fun j f i => ?_, fun o f => ?_⟩
  · rcases i with ((((_ | l) | l) | ⟨_ | l, i⟩) | _ | q)
    · exact hF _ _ (hu _)
    · exact hF _ _ (hl f l)
    · exact hF _ _ (hi f l)
    · exact hF _ _ (hra j f i)
    · exact hF _ _ (hcol j f l i)
    · exact hF _ _ (hs _)
    · exact hF _ _ (trace_bound_of_entry_bounds j f q)
  · rcases o with _ | j
    · exact hF _ _ (product_index_transfer f)
    · exact hF _ _ (h_loc_4271 j f)

end w_arith.FixedDegree_1

end

namespace w_arith.FixedDegree_1

private theorem prod_pow_sub_mul_prod_pow {R ι : Type} [CommRing R] [Fintype ι] (F : ι → R)
    (N : ℕ) (k : ι → ℕ) (hk : ∀ i, k i ≤ N) :
    (∏ i, F i ^ (N - k i)) * ∏ i, F i ^ k i = ∏ i, F i ^ N := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_add, Nat.sub_add_cancel (hk i)]

theorem mul_complementary_prod_pow_cancel : multivariate_polynomial_condition_21 := by
  intro R _ ι _ F N k E a hk hE
  calc E * (a * ∏ i, F i ^ (N - k i)) * ∏ i, F i ^ k i
      = a * (E * ((∏ i, F i ^ (N - k i)) * ∏ i, F i ^ k i)) := by ring
    _ = a := by rw [prod_pow_sub_mul_prod_pow F N k hk, hE, mul_one]

end w_arith.FixedDegree_1

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 PolynomialSubstitution_12

namespace split_system_coefficient_condition

theorem nested_polynomial_eval_iterate {s r : ℕ} {φ γ R : Type} [CommRing R] (P : SplitIndexSystem s r φ) (c : γ → R)
    (x : polynomial_index_family s r φ → R) (z : WeightedLevelRepresentation s r φ R)
    (hν : ∀ l k, z.ν l k = eval_nested_mv_polynomial c x (distance_sq_extrapolation_bound l k)) (j : ℕ) (l : Fin s ⊕ Fin r)
    (k : Fin (s + r)) :
    eval_nested_mv_polynomial c x (P.valuation_comparison_of_linear_forms (polynomial_level_representation (γ := γ)) j l k) = P.valuation_comparison_of_linear_forms z j l k := by
  unfold SplitIndexSystem.valuation_comparison_of_linear_forms
  split_ifs <;> simp [polynomial_level_representation, hν]

end split_system_coefficient_condition

theorem specialize_matrix_entries_and_det : split_system_coefficient_condition := by
  intro s r φ γ R _ P c x z hν
  refine ⟨split_system_coefficient_condition.nested_polynomial_eval_iterate P c x z hν, fun j => ?_⟩
  rw [split_index_polynomial_1, RingHom.map_det]
  congr 1
  ext a b
  simp [split_system_coefficient_condition.nested_polynomial_eval_iterate P c x z hν]

end w_arith.FixedDegree_1

end

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial w_arith.V w_arith.V.CoprimeSumHypotheses PolynomialSubstitution_12
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)

namespace univariate_reduction_1

variable {s r : ℕ} {φ γ R : Type} [CommRing R]

abbrev exists_alg_closed_valuation_extension : (γ ⊕ Fin s) ⊕ Fin r → γ ⊕ polynomial_index_family s r φ :=
  Sum.elim (Sum.elim Sum.inl fun a => .inr (.inl (.inl a))) fun b => .inr (.inl (.inr b))

theorem subst_add_1 (c : γ → R) (p q : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    subst c (p + q) = subst c p + subst c q :=
  map_add _ p q

theorem subst_mul_1 (c : γ → R) (p q : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    subst c (p * q) = subst c p * subst c q :=
  map_mul _ p q

theorem eval_subst_eq_nested_eval (c : γ → R) (x : polynomial_index_family s r φ → R) (P : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    eval (fun l => eval_nested_mv_polynomial c x (exists_geometric_bound_of_generators l)) (subst c P) =
      eval_nested_mv_polynomial c x (rename exists_alg_closed_valuation_extension (rename (Equiv.sumAssoc γ (Fin s) (Fin r)).symm P)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst, eval_nested_mv_polynomial]
  | add p q hp hq => simp only [subst_add_1, map_add, hp, hq]
  | mul_X p v hp =>
    simp only [subst_mul_1, map_mul, hp]
    congr 1
    rcases v with g | l | l <;> simp [subst, eval_nested_mv_polynomial, exists_geometric_bound_of_generators, exists_alg_closed_valuation_extension]

theorem eval_pderiv_subst (c : γ → R) (x : polynomial_index_family s r φ → R) (j : Fin r)
    (P : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    eval (fun l => eval_nested_mv_polynomial c x (exists_geometric_bound_of_generators l)) (pderiv (Sum.inr j) (subst c P)) =
      eval_nested_mv_polynomial c x (rename exists_alg_closed_valuation_extension (pderiv (Sum.inr j)
        (rename (Equiv.sumAssoc γ (Fin s) (Fin r)).symm P))) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [subst_add_1, map_add, hp, hq]
  | mul_X p v hp =>
    have hX : eval (fun l => eval_nested_mv_polynomial c x (exists_geometric_bound_of_generators l)) (pderiv (Sum.inr j) (subst c (X v))) =
        eval_nested_mv_polynomial c x (rename exists_alg_closed_valuation_extension (pderiv (Sum.inr j)
          (rename (Equiv.sumAssoc γ (Fin s) (Fin r)).symm (X v)))) := by
      rcases v with g | l | l <;> simp [subst, eval_nested_mv_polynomial, exists_geometric_bound_of_generators, exists_alg_closed_valuation_extension, pderiv_X, Pi.single_apply]
    simp only [subst_mul_1, map_mul, pderiv_mul, map_add, hp, hX, eval_subst_eq_nested_eval]

end univariate_reduction_1

open univariate_reduction_1 in
theorem univariate_reduction_holds : univariate_reduction_1 := by
  intro s r φ R _ 𝓛 c x
  simp only [complement_jacobian, etale_jacobian_matrix]
  rw [RingHom.map_det, AlgHom.map_det, RingHom.map_det]
  congr 1
  ext i j
  exact eval_pderiv_subst c x j (𝓛.ρ i)

end w_arith.FixedDegree_1

end

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial w_arith.V w_arith.V.CoprimeSumHypotheses PolynomialSubstitution_12
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)

namespace univariate_specialization_condition

variable {s r : ℕ} {φ γ R : Type} [CommRing R]

theorem eval_subst_eq_nested_eval (c : γ → R) (x : polynomial_index_family s r φ → R) (w : Fin s ⊕ Fin r → R)
    (hw : ∀ l, w l = eval_nested_mv_polynomial c x (exists_geometric_bound_of_generators (γ := γ) (φ := φ) l))
    (Q : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    eval w (subst c Q) = eval_nested_mv_polynomial c x (rename (Sum.map id Sum.inl) Q) := by
  have h : (eval w).comp (aeval (Sum.elim (fun k => C (c k)) X)).toRingHom =
      (eval_nested_mv_polynomial c x).comp (rename (R := ℤ)
          (Sum.map id (Sum.inl : Fin s ⊕ Fin r → polynomial_index_family s r φ))).toRingHom :=
    MvPolynomial.ringHom_ext (fun a => by simp [eval_nested_mv_polynomial]) fun i => by
      rcases i with g | l
      · simp [eval_nested_mv_polynomial]
      · simp [hw l, exists_geometric_bound_of_generators, eval_nested_mv_polynomial]
  exact RingHom.congr_fun h Q

theorem pderiv_subst_variable [DecidableEq (γ ⊕ (Fin s ⊕ Fin r))] [DecidableEq (Fin s ⊕ Fin r)]
    (c : γ → R) (l : Fin s ⊕ Fin r) (i : γ ⊕ (Fin s ⊕ Fin r)) :
    pderiv l (subst c (X i : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ)) =
      subst c (pderiv (Sum.inr l) (X i)) := by
  rcases i with g | m
  · simp [subst, pderiv_X]
  · by_cases h : m = l
    · subst h; simp [subst, pderiv_X]
    · simp [subst, pderiv_X, h]

theorem pderiv_aeval_sum_inr [DecidableEq (γ ⊕ (Fin s ⊕ Fin r))] [DecidableEq (Fin s ⊕ Fin r)]
    (c : γ → R) (l : Fin s ⊕ Fin r) (Q : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    pderiv l (subst c Q) = subst c (pderiv (Sum.inr l) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq =>
    simp only [subst] at hp hq ⊢
    simp only [map_add, hp, hq]
  | mul_X p i hp =>
    have hX := pderiv_subst_variable c l i
    simp only [subst] at hp hX ⊢
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, map_add, map_mul, map_mul, hp, hX]

end univariate_specialization_condition

open univariate_specialization_condition in
theorem univariate_specialization : univariate_specialization_condition := by
  intro s r φ R _ 𝓛 c x z hx hν i
  classical
  rcases i with ⟨i, _ | a⟩
  · exact eval_subst_eq_nested_eval c x z.x hx (𝓛.ρ i)
  · simp only [witt_constraint_polynomials, universal_bounded_polynomial, Option.elim, map_sum, map_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hx, hν, pderiv_aeval_sum_inr, eval_subst_eq_nested_eval c x z.x hx]

end w_arith.FixedDegree_1

end

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial w_arith.V PolynomialSubstitution_12

namespace weighted_row_factorization

variable {s r : ℕ} {φ : Type} [Fintype φ] [DecidableEq φ]

theorem prod_pow_add_single_1 {α : Type} [CommMonoid α] (F : polynomial_variable_type_1 s r φ → α) (a : polynomial_variable_type_1 s r φ)
    (n : ℕ) : ∏ x, F x ^ parametrization_of_codim_one a n x = F a ^ n := by
  simp [parametrization_of_codim_one, pow_ite]

theorem coordinate_exponent_eq_product {α : Type} [CommMonoid α] (P : SplitIndexSystem s r φ) (j : Fin (s + 1)) (f : φ)
    (F : polynomial_variable_type_1 s r φ → α) :
    ∏ x, F x ^ coordinate_exponent_1 P j f x = F (branch_index (P.shape f).real) * ∏ i, F (level_variable j f i) := by
  simp only [coordinate_exponent_1, Pi.add_apply, Finset.sum_apply, pow_add, Finset.prod_mul_distrib,
    ← Finset.prod_pow_eq_pow_sum, prod_pow_add_single_1]
  rw [Finset.prod_comm]
  simp only [prod_pow_add_single_1, pow_one]

omit [Fintype φ] in
theorem coordinate_exponent_le (P : SplitIndexSystem s r φ) (j : Fin (s + 1)) (f : φ) (x : polynomial_variable_type_1 s r φ) :
    coordinate_exponent_1 P j f x ≤ 1 + (s + r) := by
  have h1 : ∀ a : polynomial_variable_type_1 s r φ, parametrization_of_codim_one a 1 x ≤ 1 := fun a => by
    unfold parametrization_of_codim_one; split_ifs <;> simp
  simp only [coordinate_exponent_1, Pi.add_apply, Finset.sum_apply]
  calc _ ≤ 1 + ∑ _i : Fin (s + r), 1 := add_le_add (h1 _) (Finset.sum_le_sum fun i _ => h1 _)
    _ = 1 + (s + r) := by simp

end weighted_row_factorization

open weighted_row_factorization in
theorem weighted_row_factorization_holds : weighted_row_factorization := by
  intro h_loc_6525 h_le_5518 s r D W T θ e t g φ _ _ P 𝓛 h_loc_4613 R _ c x E hden
  dsimp only
  intro f j
  refine ⟨fun hk i => ?_, fun q hq => ?_, fun l k => ?_⟩
  · have hk' : (P.shape f).kind ≠ 1 := hk
    show E * eval_nested_mv_polynomial c x (exists_affine_germ_fraction P 𝓛 g 0 (split_coordinate_poly P j f i)) = 0
    simp [exists_affine_germ_fraction, split_coordinate_poly, hk']
  · show eval_nested_mv_polynomial c x (matrix_entry_poly j f q) = 0
    simp [matrix_entry_poly, not_le.mpr hq]
  set F : polynomial_variable_type_1 s r φ → R := fun i => eval_nested_mv_polynomial c x (split_index_polynomial P 𝓛 i)
  have hE : E * ∏ i, F i ^ place_degree_bound g = 1 := by
    rw [← hden, mul_comm]
    simp [exists_denominator_of_polynomial_relation, F, map_prod, map_pow]
  have hsr : s + r ≤ g := by obtain ⟨-, -, h⟩ := h_loc_4613; omega
  have hk : ∀ i, coordinate_exponent_1 P j f i ≤ place_degree_bound g := fun i =>
    (coordinate_exponent_le P j f i).trans (by unfold place_degree_bound; nlinarith)
  have hfr : ∀ (k : polynomial_variable_type_1 s r φ → ℕ) a,
      eval_nested_mv_polynomial c x (exists_affine_germ_fraction P 𝓛 g k a) = eval_nested_mv_polynomial c x a * ∏ i, F i ^ (place_degree_bound g - k i) := by
    intro k a
    simp only [exists_affine_germ_fraction, map_mul, map_prod, map_pow, F]
  set B : Matrix (Fin (s + r)) (Fin (s + r)) R := (polynomial_block_matrix 𝓛 j f).map (eval_nested_mv_polynomial c x)
  set M := (infinite_place_theta_matrix P 𝓛 j f).map (eval_nested_mv_polynomial c x)
  have dif_105 : B.det = ∏ i, B i i := Matrix.det_of_isUpperTriangular fun i k hki => by
    show eval_nested_mv_polynomial c x (matrix_entry_poly j f (i, k)) = 0
    have hki' : ¬ i ≤ k := not_le.mpr hki
    simp [matrix_entry_poly, hki']
  have h_loc_15074 : ∏ i, F i ^ coordinate_exponent_1 P j f i = eval_nested_mv_polynomial c x (eventually_norm_sub_fderiv_le_second_variable (P.shape f).real) * B.det := by
    rw [coordinate_exponent_eq_product, dif_105]; rfl
  set w := E * ∏ i, F i ^ (place_degree_bound g - coordinate_exponent_1 P j f i) with hw
  have hwu : w * (eval_nested_mv_polynomial c x (eventually_norm_sub_fderiv_le_second_variable (P.shape f).real) * B.det) = 1 := by
    have := h_loc_6525 R (polynomial_variable_type_1 s r φ) F (place_degree_bound g) (coordinate_exponent_1 P j f) E 1 hk hE
    rwa [one_mul, h_loc_15074] at this
  have h_mem_252 : (infinite_place_theta_matrix P 𝓛 j f * (polynomial_block_matrix 𝓛 j f).adjugate).map (eval_nested_mv_polynomial c x) =
      M * B.adjugate := by
    rw [Matrix.map_mul]
    congr 1
    exact RingHom.map_adjugate (eval_nested_mv_polynomial c x) _
  have hcol : ∀ i, eval_nested_mv_polynomial c x (split_index_coordinate_polynomial P 𝓛 j f l i) =
      (M * B.adjugate) l i - ((P.shape f).e l : R) * eval_nested_mv_polynomial c x (split_coordinate_poly P j f i) * B.det := by
    intro i
    rw [split_index_coordinate_polynomial, map_sub, map_mul, map_mul, map_intCast, map_prod, dif_105, ← h_mem_252]
    rfl
  have hY : ∀ i, E * eval_nested_mv_polynomial c x (exists_affine_germ_fraction P 𝓛 g (coordinate_exponent_1 P j f) (split_index_coordinate_polynomial P 𝓛 j f l i)) =
      w * eval_nested_mv_polynomial c x (split_index_coordinate_polynomial P 𝓛 j f l i) := by
    intro i; rw [hfr, hw]; ring
  have h_loc_1568 : ∀ i, E * eval_nested_mv_polynomial c x (exists_affine_germ_fraction P 𝓛 g 0 (split_coordinate_poly P j f i)) =
      eval_nested_mv_polynomial c x (split_coordinate_poly P j f i) := by
    intro i
    have := h_loc_6525 R (polynomial_variable_type_1 s r φ) F (place_degree_bound g) 0 E (eval_nested_mv_polynomial c x (split_coordinate_poly P j f i))
      (fun _ => Nat.zero_le _) hE
    simpa [hfr] using this
  have h_loc_20227 : M l k = eval_nested_mv_polynomial c x (eventually_norm_sub_fderiv_le_second_variable (P.shape f).real) * eval_nested_mv_polynomial c x (size (P.shape f).real) ^
      P.σ j k * P.valuation_comparison_of_linear_forms (weighted_level_of_coordinates P 𝓛 D W T e t g c x E) j l k := by
    show eval_nested_mv_polynomial c x (infinite_place_theta_matrix P 𝓛 j f l k) = _
    simp only [infinite_place_theta_matrix, map_mul, map_pow]
    rw [(h_le_5518 s r φ 𝓛.γ R P c x (weighted_level_of_coordinates P 𝓛 D W T e t g c x E) fun _ _ => rfl).1]
  show eval_nested_mv_polynomial c x (eventually_norm_sub_fderiv_le_second_variable (P.shape f).real) * eval_nested_mv_polynomial c x (size (P.shape f).real) ^ P.σ j k *
      P.valuation_comparison_of_linear_forms (weighted_level_of_coordinates P 𝓛 D W T e t g c x E) j l k =
    ∑ i, (eval_nested_mv_polynomial c x (eventually_norm_sub_fderiv_le_second_variable (P.shape f).real) *
      (E * eval_nested_mv_polynomial c x (exists_affine_germ_fraction P 𝓛 g (coordinate_exponent_1 P j f) (split_index_coordinate_polynomial P 𝓛 j f l i))) +
      ((P.shape f).e l : R) * (E * eval_nested_mv_polynomial c x (exists_affine_germ_fraction P 𝓛 g 0 (split_coordinate_poly P j f i)))) * B i k
  simp only [hY, h_loc_1568, hcol, ← h_loc_20227]
  have key : ∀ i, (eval_nested_mv_polynomial c x (eventually_norm_sub_fderiv_le_second_variable (P.shape f).real) * (w * ((M * B.adjugate) l i -
      ((P.shape f).e l : R) * eval_nested_mv_polynomial c x (split_coordinate_poly P j f i) * B.det)) +
      ((P.shape f).e l : R) * eval_nested_mv_polynomial c x (split_coordinate_poly P j f i)) * B i k =
      eval_nested_mv_polynomial c x (eventually_norm_sub_fderiv_le_second_variable (P.shape f).real) * w * ((M * B.adjugate) l i * B i k) := fun i => by
    linear_combination (-(((P.shape f).e l : R) * eval_nested_mv_polynomial c x (split_coordinate_poly P j f i) * B i k)) * hwu
  rw [Finset.sum_congr rfl fun i _ => key i, ← Finset.mul_sum, ← Matrix.mul_apply,
    Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply,
    smul_eq_mul]
  linear_combination (-(M l k)) * hwu

end w_arith.FixedDegree_1

end
