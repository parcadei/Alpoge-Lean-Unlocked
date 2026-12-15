import P.SplitSystemBounds_M61294

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 PolynomialSubstitution_12

namespace normalized_evaluation_identities

variable {s r : ℕ} {φ γ F : Type} [Field F]

theorem eval_aeval_coord (c : γ → F) (z : WeightedLevelRepresentation s r φ F) (l : Fin s ⊕ Fin r) :
    eval_nested_mv_polynomial c (filtered_witt_construction z) (exists_geometric_bound_of_generators (γ := γ) (φ := φ) l) = z.x l := by
  simp [exists_geometric_bound_of_generators, eval_nested_mv_polynomial, filtered_witt_construction]

theorem eval_filtered_witt (c : γ → F) (z : WeightedLevelRepresentation s r φ F) (a : Bool) :
    eval_nested_mv_polynomial c (filtered_witt_construction z) (eventually_norm_sub_fderiv_le_second_variable (γ := γ) (φ := φ) (s := s) (r := r) a) = z.u a := by
  simp [eventually_norm_sub_fderiv_le_second_variable, eval_nested_mv_polynomial, filtered_witt_construction]

theorem eval_filtered_witt_coordinate (c : γ → F) (z : WeightedLevelRepresentation s r φ F) (wed_100 : z.v false = 1) (a : Bool) :
    eval_nested_mv_polynomial c (filtered_witt_construction z) (size (γ := γ) (φ := φ) (s := s) (r := r) a) = z.v a := by
  cases a <;> simp [size, eval_nested_mv_polynomial, filtered_witt_construction, wed_100]

theorem eval_upper_entry_poly (c : γ → F) (z : WeightedLevelRepresentation s r φ F) (j : Fin (s + 1)) (f : φ)
    (hb : ∀ q, q.2 < q.1 → z.b j f q = 0) (q : Fin (s + r) × Fin (s + r)) :
    eval_nested_mv_polynomial c (filtered_witt_construction z) (matrix_entry_poly (γ := γ) j f q) = z.b j f q := by
  by_cases h : q.1 ≤ q.2
  · simp [matrix_entry_poly, eval_nested_mv_polynomial, filtered_witt_construction, h]
  · simp [matrix_entry_poly, h, hb q (lt_of_not_ge h)]

theorem eval_split_coordinate_poly (c : γ → F) (z : WeightedLevelRepresentation s r φ F) (P : SplitIndexSystem s r φ) (j : Fin (s + 1)) (f : φ)
    (hy : (P.shape f).kind ≠ 1 → ∀ i, z.y j f (none, i) = 0) (i : Fin (s + r)) :
    eval_nested_mv_polynomial c (filtered_witt_construction z) (split_coordinate_poly (γ := γ) P j f i) = z.y j f (none, i) := by
  by_cases h : (P.shape f).kind = 1
  · simp [split_coordinate_poly, eval_nested_mv_polynomial, filtered_witt_construction, h]
  · simp [split_coordinate_poly, h, hy h i]

theorem prod_pow_add_single_1 [Fintype φ] [DecidableEq φ] (U : polynomial_variable_type_1 s r φ → F) (i : polynomial_variable_type_1 s r φ) (n : ℕ) :
    ∏ i', U i' ^ parametrization_of_codim_one i n i' = U i ^ n := by
  simp [parametrization_of_codim_one, pow_ite]

theorem single_matrix_valuation_le [DecidableEq φ] (i i' : polynomial_variable_type_1 s r φ) (n : ℕ) : parametrization_of_codim_one i n i' ≤ n := by
  unfold parametrization_of_codim_one; split <;> omega

theorem specialize_bounded_polynomial [Fintype φ] (P : SplitIndexSystem s r φ) (𝓛 : PointedFieldExtension (Fin s) r) (g : ℕ)
    (c : 𝓛.γ → F) (x : polynomial_index_family s r φ → F) (k : polynomial_variable_type_1 s r φ → ℕ) (a : Poly 𝓛.γ s r φ)
    (hk : ∀ i, k i ≤ place_degree_bound g) (hδ : eval_nested_mv_polynomial c x (exists_denominator_of_polynomial_relation P 𝓛 g) ≠ 0) :
    eval_nested_mv_polynomial c x (exists_affine_germ_fraction P 𝓛 g k a) / eval_nested_mv_polynomial c x (exists_denominator_of_polynomial_relation P 𝓛 g) =
      eval_nested_mv_polynomial c x a / ∏ i, eval_nested_mv_polynomial c x (split_index_polynomial P 𝓛 i) ^ k i := by
  have hsplit : eval_nested_mv_polynomial c x (exists_denominator_of_polynomial_relation P 𝓛 g) =
      (∏ i, eval_nested_mv_polynomial c x (split_index_polynomial P 𝓛 i) ^ (place_degree_bound g - k i)) *
        ∏ i, eval_nested_mv_polynomial c x (split_index_polynomial P 𝓛 i) ^ k i := by
    rw [exists_denominator_of_polynomial_relation, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, ← pow_add, Nat.sub_add_cancel (hk i)]
  rw [hsplit] at hδ ⊢
  rw [exists_affine_germ_fraction, map_mul, map_prod, mul_comm (eval_nested_mv_polynomial c x a)]
  simp only [map_pow]
  exact mul_div_mul_left _ _ (left_ne_zero_of_mul hδ)

theorem eval_germ_fraction_mul [Fintype φ] (P : SplitIndexSystem s r φ) (𝓛 : PointedFieldExtension (Fin s) r) (g : ℕ)
    (c : 𝓛.γ → F) (x : polynomial_index_family s r φ → F) (a : Poly 𝓛.γ s r φ)
    (hδ : eval_nested_mv_polynomial c x (exists_denominator_of_polynomial_relation P 𝓛 g) ≠ 0) :
    eval_nested_mv_polynomial c x (exists_affine_germ_fraction P 𝓛 g 0 a) / eval_nested_mv_polynomial c x (exists_denominator_of_polynomial_relation P 𝓛 g) = eval_nested_mv_polynomial c x a := by
  rw [specialize_bounded_polynomial P 𝓛 g c x 0 a (fun _ => Nat.zero_le _) hδ]
  simp

theorem sum_nat_abs_le_sq (κ : ValuativeRankOneBounds (Fin s ⊕ Fin r)) (W g : ℕ) (hκ : κ.valuation_weight_bound W) (hW : W ≤ g)
    (hsr : s + r ≤ g) : ∑ l, (κ.e l).natAbs ≤ g * g := by
  calc ∑ l, (κ.e l).natAbs ≤ ∑ _l : Fin s ⊕ Fin r, W := Finset.sum_le_sum fun l _ => hκ.1 l
    _ = (s + r) * W := by simp
    _ ≤ g * g := Nat.mul_le_mul hsr hW

theorem valuation_le_of_differential_comparison (κ : ValuativeRankOneBounds (Fin s ⊕ Fin r)) (D W g : ℕ) (hκ : κ.valuation_weight_bound W) (hD : D ≤ g)
    (hW : W ≤ g) (hsr : s + r ≤ g) : κ.coordinate_pow_mem_of_homogeneous_system D W ≤ 3 * (g * g) + 2 * g + 1 := by
  have hS := sum_nat_abs_le_sq κ W g hκ hW hsr
  unfold ValuativeRankOneBounds.coordinate_pow_mem_of_homogeneous_system
  generalize ∑ l, (κ.e l).natAbs = S at hS ⊢
  generalize κ.kind = k
  fin_cases k <;> simp <;> omega

end normalized_evaluation_identities

open normalized_evaluation_identities in
theorem normalized_evaluation_identities_hold : normalized_evaluation_identities := by
  intro _ h_loc_19247 h_exists_166 h_loc_2886 s r D W T θ e t g φ _ _ P 𝓛 h_loc_4613 F _ c z h_loc_15316 hU h_loc_2086
  have hδ := h_loc_2886 h_loc_19247 h_exists_166 s r D W T θ e t g φ P 𝓛 h_loc_4613 F c z hU h_loc_2086
  dsimp only
  intro j f
  obtain ⟨⟨-, -, -, h_loc_1720, h_arg_12112, -⟩, -, hsum⟩ := h_loc_4613
  obtain ⟨wed_100, h_loc_8030⟩ := h_loc_15316
  obtain ⟨hloc, product_index_transfer, hj⟩ := h_loc_8030 f
  have hu : ∀ a, z.u a ≠ 0 := fun a => (hU.2.1 a).1
  have hW : ∀ l, ((P.shape f).e l).natAbs ≤ g := fun l => ((h_loc_1720 f).1 l).trans (by omega)
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : 3 * (g * g) + 3 * g + 1 ≤ place_degree_bound g := by unfold place_degree_bound; nlinarith
  have hfr := fun k a hk => specialize_bounded_polynomial P 𝓛 g c (filtered_witt_construction z) k a hk hδ
  have h_loc_25222 := fun a => eval_germ_fraction_mul P 𝓛 g c (filtered_witt_construction z) a hδ
  have h_loc_2027 : ∀ a, eval_nested_mv_polynomial c (filtered_witt_construction z) (split_index_polynomial P 𝓛 (branch_index a)) = z.u a := fun a => eval_filtered_witt c z a
  have h_loc_5797 : ∀ l, eval_nested_mv_polynomial c (filtered_witt_construction z) (split_index_polynomial P 𝓛 (ambient_index l)) = z.x l := fun l => eval_aeval_coord c z l
  have h_loc_21439 : eval_nested_mv_polynomial c (filtered_witt_construction z) (split_index_polynomial P 𝓛 distinguished_variable) = z.v true := eval_filtered_witt_coordinate c z wed_100 true
  refine ⟨fun o => ?_, fun l => ?_, fun i => ?_, fun o => ?_, fun o => ?_⟩
  · cases o with
    | none =>
      show eval_nested_mv_polynomial c (filtered_witt_construction z) (exists_affine_germ_fraction P 𝓛 g 0 (eventually_norm_sub_fderiv_le_second_variable (P.shape f).real)) / eval_nested_mv_polynomial c (filtered_witt_construction z) (exists_denominator_of_polynomial_relation P 𝓛 g) = z.u (P.shape f).real
      rw [h_loc_25222, eval_filtered_witt]
    | some l =>
      show eval_nested_mv_polynomial c (filtered_witt_construction z) (exists_affine_germ_fraction P 𝓛 g (parametrization_of_codim_one (branch_index (φ := φ) (P.shape f).real) ((P.shape f).e l).toNat)
        (source_coordinate_polynomial P 𝓛 f l)) / eval_nested_mv_polynomial c (filtered_witt_construction z) (exists_denominator_of_polynomial_relation P 𝓛 g) = z.u' f l
      have hk : ∀ i : polynomial_variable_type_1 s r φ, parametrization_of_codim_one (branch_index (φ := φ) (P.shape f).real) ((P.shape f).e l).toNat i ≤ place_degree_bound g :=
        fun i => (single_matrix_valuation_le _ _ _).trans (by have := hW l; omega)
      rw [hfr _ _ hk, prod_pow_add_single_1, h_loc_2027, source_coordinate_polynomial, map_mul, map_pow, eval_aeval_coord, eval_filtered_witt,
        (hloc l).1, mul_div_cancel_left₀ _ (pow_ne_zero _ (hu _))]
  · show eval_nested_mv_polynomial c (filtered_witt_construction z) (exists_affine_germ_fraction P 𝓛 g (parametrization_of_codim_one (ambient_index (φ := φ) l) 1 + parametrization_of_codim_one (branch_index (φ := φ) (P.shape f).real)
      (-(P.shape f).e l).toNat) (target_coordinate_polynomial P 𝓛 f l)) / eval_nested_mv_polynomial c (filtered_witt_construction z) (exists_denominator_of_polynomial_relation P 𝓛 g) = z.t f l
    have hk : ∀ i : polynomial_variable_type_1 s r φ, ((parametrization_of_codim_one (ambient_index l) 1 + parametrization_of_codim_one (branch_index (P.shape f).real)
        (-(P.shape f).e l).toNat : polynomial_variable_type_1 s r φ → ℕ)) i ≤ place_degree_bound g := fun i => by
      have h1 := single_matrix_valuation_le (ambient_index l) i 1
      have h2 := single_matrix_valuation_le (branch_index (φ := φ) (P.shape f).real) i (-(P.shape f).e l).toNat
      have := hW l
      simp only [Pi.add_apply]
      omega
    rw [hfr _ _ hk]
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, prod_pow_add_single_1, h_loc_2027, h_loc_5797,
      target_coordinate_polynomial, map_mul, map_pow, eval_filtered_witt, pow_one]
    rw [div_eq_iff (mul_ne_zero (hU.1 l) (pow_ne_zero _ (hu _)))]
    linear_combination (-z.t f l) * (hloc l).1 - z.u (P.shape f).real ^ ((P.shape f).e l).toNat * (hloc l).2
  · show eval_nested_mv_polynomial c (filtered_witt_construction z) (exists_affine_germ_fraction P 𝓛 g 0 (split_coordinate_poly P j f i)) / eval_nested_mv_polynomial c (filtered_witt_construction z) (exists_denominator_of_polynomial_relation P 𝓛 g) = z.y j f (none, i)
    rw [h_loc_25222, eval_split_coordinate_poly c z P j f (hj j).1 i]
  · cases o with
    | none =>
      show eval_nested_mv_polynomial c (filtered_witt_construction z) (exists_affine_germ_fraction P 𝓛 g 0 (size (P.shape f).real)) / eval_nested_mv_polynomial c (filtered_witt_construction z) (exists_denominator_of_polynomial_relation P 𝓛 g) = z.v (P.shape f).real
      rw [h_loc_25222, eval_filtered_witt_coordinate c z wed_100]
    | some q =>
      show eval_nested_mv_polynomial c (filtered_witt_construction z) (exists_affine_germ_fraction P 𝓛 g 0 (matrix_entry_poly j f q)) / eval_nested_mv_polynomial c (filtered_witt_construction z) (exists_denominator_of_polynomial_relation P 𝓛 g) = z.b j f q
      rw [h_loc_25222, eval_upper_entry_poly c z j f (hj j).2.1]
  · cases o with
    | none =>
      show eval_nested_mv_polynomial c (filtered_witt_construction z) (exists_affine_germ_fraction P 𝓛 g 0 (parameter_polynomial P 𝓛 e t f)) / eval_nested_mv_polynomial c (filtered_witt_construction z) (exists_denominator_of_polynomial_relation P 𝓛 g) = z.β none f
      rw [h_loc_25222, parameter_polynomial, map_pow, eval_aeval_coord, product_index_transfer]
    | some j' =>
      show eval_nested_mv_polynomial c (filtered_witt_construction z) (exists_affine_germ_fraction P 𝓛 g (variable_exponent P D W j' f) (coordinate_poly_1 P 𝓛 D T j' f)) / eval_nested_mv_polynomial c (filtered_witt_construction z) (exists_denominator_of_polynomial_relation P 𝓛 g) =
        z.β (some j') f
      obtain ⟨-, hb', -, h_loc_4271⟩ := hj j'
      have h_loc_23654 := valuation_le_of_differential_comparison (P.shape f) D W g (h_loc_1720 f) (by omega) (by omega) (by omega)
      have hG := (h_arg_12112 j').1
      have hk : ∀ i, variable_exponent P D W j' f i ≤ place_degree_bound g := fun i => by
        have h1 := single_matrix_valuation_le (branch_index (φ := φ) (P.shape f).real) i ((P.shape f).coordinate_pow_mem_of_homogeneous_system D W)
        have h2 : (if (P.shape f).real then parametrization_of_codim_one distinguished_variable (P.G j') else 0) i ≤ P.G j' := by
          split
          · exact single_matrix_valuation_le _ _ _
          · exact Nat.zero_le _
        simp only [variable_exponent, Pi.add_apply]
        omega
      have height_bound_prod : ∏ i, eval_nested_mv_polynomial c (filtered_witt_construction z) (split_index_polynomial P 𝓛 i) ^ variable_exponent P D W j' f i =
          z.u (P.shape f).real ^ (P.shape f).coordinate_pow_mem_of_homogeneous_system D W * z.v (P.shape f).real ^ P.G j' := by
        unfold variable_exponent
        cases hr : (P.shape f).real
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, prod_pow_add_single_1, h_loc_2027, wed_100, one_pow,
            mul_one]
        · simp only [↓reduceIte, Pi.add_apply, pow_add, Finset.prod_mul_distrib, prod_pow_add_single_1, h_loc_2027,
            h_loc_21439]
      have hnum : eval_nested_mv_polynomial c (filtered_witt_construction z) (coordinate_poly_1 P 𝓛 D T j' f) = (∏ l, z.x l) ^ D *
          (∏ i : Fin (s + r) with j'.val ≤ i.val, z.b j' f (i, i)) ^ (T - 2 * P.y j' - 1) := by
        rw [coordinate_poly_1, map_mul, map_pow, map_pow, map_prod, map_prod]
        simp only [eval_aeval_coord, eval_upper_entry_poly c z j' f hb']
      rw [hfr _ _ hk, height_bound_prod, hnum, ← h_loc_4271, mul_assoc,
        mul_div_cancel_right₀ _ (mul_ne_zero (pow_ne_zero _ (hu _)) (pow_ne_zero _ (hU.2.1 _).2))]

end w_arith.FixedDegree_1
