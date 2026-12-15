import P.ExistsIntermediateFieldDescent_M45589
import P.PowerBasisDifferentBound_M94213
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.PointedDifferentialAlgebra
open Matrix Complex SiegelGeometry NumberField
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 complex_vector_height NaturalScalarFamilyCondition definable_coordinate_bounds OrthogonalMatrixSplitting bounded_lift_relation bounded_period_condition witt_coordinate_bound_3 finite_family_number_field_valuation_condition number_field_valuation_condition_167 integral_differential_tensor_lattice valuation_subspace_2 ht DifferentialHeightData matrix_subspace_map_condition preserves_tagged_data TorusCoordinateRealization valuation_pair_condition_2 FiniteVariableFamily witt_lift_valuation_level_condition Gal_100 InvolutionPreservingRepresentation map_mod_principal)
open is_admissible_matrix.complex_span_of_rational_vectors (ArithmeticProjectorData norm_sq_mul_pow_le_sum_of_squares Ext intermediate_field_relation_hypothesis norm_bound_galois_field_condition exists_local_siegel_curve_relations eigenvalue_matrix_condition number_field_condition_1)
open is_admissible_matrix.galois_equivariant_correspondence_growth.G (arithmetic_analytic_parametrization_base_change map_mem_matrix_span map_scalar_extension_mem mem_complex_span_iff_forall_linear_map mem_of_matrix_base_change_mem commutator_mem_extension lie_of_predicate ad_mem_of_mem_derivation_residue mem_normalizer_iff_commutator exists_continuous_polynomial_divided_difference eventually_bounded_family_relation_of_mem_adjoin pp ArithmeticAnalyticParametrization)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

section
variable {R : Type} [CommRing R]
def period_block_matrix_1 (c : R) (v : is_admissible_matrix.is_projective_tensor_power g r R) (S : IteratedIdealBounds r R) : upper_half_plane_relation (g + r) R := reindex (spe_100 g r) (spe_100 g r)
  (fromBlocks 0 (fromCols 0 v) (fromRows (-(vᵀ * J (Fin g) R)) 0) (fromBlocks (-c • 1) S 0 (c • 1)))
def tensor_pair_data (p q : is_admissible_matrix.is_projective_tensor_power g r R) : IteratedIdealBounds r R := qᵀ * J (Fin g) R * p - pᵀ * J (Fin g) R * q
def relation_term_family (A : upper_half_plane_relation (g + r) R) : is_admissible_matrix.is_projective_tensor_power g r R := A.submatrix (spe_100 g r ∘ .inl) (spe_100 g r ∘ .inr ∘ .inr)
def lower_block_projection_1 (A : upper_half_plane_relation (g + r) R) : IteratedIdealBounds r R := A.submatrix (spe_100 g r ∘ .inr ∘ .inl) (spe_100 g r ∘ .inr ∘ .inr)
def exists_ball_eventually_regular (P : Matrix (power_series_order_ideal g × Fin r) (power_series_order_ideal g × Fin r) R) : is_admissible_matrix.is_projective_tensor_power g r R →ₗ[R] is_admissible_matrix.is_projective_tensor_power g r R where
  toFun w := of fun i j => (P *ᵥ valuation_nat_eq_one_of_comap_eq w) (i, j)
  map_add' a b := Matrix.ext fun i j => congrFun (mulVec_add P (valuation_nat_eq_one_of_comap_eq a) (valuation_nat_eq_one_of_comap_eq b)) (i, j)
  map_smul' c a := Matrix.ext fun i j => congrFun (mulVec_smul P c (valuation_nat_eq_one_of_comap_eq a)) (i, j)
theorem tensor_action_mul_1 (P Q : Matrix (power_series_order_ideal g × Fin r) (power_series_order_ideal g × Fin r) R) (w : is_admissible_matrix.is_projective_tensor_power g r R) : exists_ball_eventually_regular (P * Q) w = exists_ball_eventually_regular P (exists_ball_eventually_regular Q w) :=
  Matrix.ext fun i j => congrFun (mulVec_mulVec (valuation_nat_eq_one_of_comap_eq w) P Q).symm (i, j)
theorem homogeneous_family_smul_pow (c : R) (P : Matrix (power_series_order_ideal g × Fin r) (power_series_order_ideal g × Fin r) R) (w : is_admissible_matrix.is_projective_tensor_power g r R) : exists_ball_eventually_regular (c • P) w = c • exists_ball_eventually_regular P w :=
  Matrix.ext fun i j => congrFun (smul_mulVec c P (valuation_nat_eq_one_of_comap_eq w)) (i, j)
theorem admissible_action (u : upper_half_plane_relation g R) (w : is_admissible_matrix.is_projective_tensor_power g r R) : exists_ball_eventually_regular (norm_sq_mul_pow_le_sum_of_squares (Fin r) u) w = u * w := by
  ext i j
  simp [-Fintype.sum_sum_type, exists_ball_eventually_regular, norm_sq_mul_pow_le_sum_of_squares, mulVec, dotProduct, valuation_nat_eq_one_of_comap_eq, blockDiagonal_apply, Fintype.sum_prod_type, mul_apply]
variable {S : Type} [CommRing S] (f : R →+* S)
theorem map_regular_specialization (P : Matrix (power_series_order_ideal g × Fin r) (power_series_order_ideal g × Fin r) R) (w : is_admissible_matrix.is_projective_tensor_power g r R) : (exists_ball_eventually_regular P w).map f = exists_ball_eventually_regular (P.map f) (w.map f) :=
  Matrix.ext fun i j => RingHom.map_mulVec f P (valuation_nat_eq_one_of_comap_eq w) (i, j)
theorem map_tensor_pair (p q : is_admissible_matrix.is_projective_tensor_power g r R) : (tensor_pair_data p q).map f = tensor_pair_data (p.map f) (q.map f) := by
  rw [tensor_pair_data, Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, map_J]; rfl
theorem automorphic_translation_sign (χ X : IteratedIdealBounds r R) : f (χ * X).trace = (χ.map f * X.map f).trace := by
  simp [trace, mul_apply]
theorem map_smul_comm {m n : Type} (c : R) (X : Matrix m n R) : (c • X).map f = f c • X.map f := by ext; simp
theorem map_matrix_expression (c : R) (v : is_admissible_matrix.is_projective_tensor_power g r R) (X : IteratedIdealBounds r R) : (period_block_matrix_1 c v X).map f = period_block_matrix_1 (f c) (v.map f) (X.map f) := by
  ext x y
  obtain ⟨x, rfl⟩ := (spe_100 g r).surjective x
  obtain ⟨y, rfl⟩ := (spe_100 g r).surjective y
  simp only [period_block_matrix_1, map_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rcases x with x | x | x <;> rcases y with (y | y) | y | y <;> simp [one_apply, apply_ite f, J, mul_apply]
theorem pairing_mul_similitude {u : upper_half_plane_relation g R} {k : R} (h : uᵀ * J (Fin g) R * u = k • J (Fin g) R) (p q : is_admissible_matrix.is_projective_tensor_power g r R) :
    tensor_pair_data (u * p) (u * q) = k • tensor_pair_data p q := by
  have : ∀ p q : is_admissible_matrix.is_projective_tensor_power g r R, (u * q)ᵀ * J (Fin g) R * (u * p) = k • (qᵀ * J (Fin g) R * p) := fun p q => by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← h]; simp only [transpose_mul, Matrix.mul_assoc]
  rw [tensor_pair_data, this, this, tensor_pair_data, smul_sub]

theorem symplectic_similitude_restriction {u u' : upper_half_plane_relation (g + r) R} {k : R} (i : u' * u = 1)
    (row : ∀ j, u (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1)
    (m : uᵀ * J (Fin (g + r)) R * u = k • J (Fin (g + r)) R) : (algebraic_descent_of_valuation_tests u)ᵀ * J (Fin g) R * algebraic_descent_of_valuation_tests u = k • J (Fin g) R ∧
      (∃ u₁, algebraic_descent_of_valuation_tests u * u₁ = 1) ∧ ∀ A c v X, u' * period_block_matrix_1 c v X = A * u' →
        v - c • relation_term_family u = algebraic_descent_of_valuation_tests u * relation_term_family A ∧ X + tensor_pair_data v (relation_term_family u) - c • (lower_block_projection_1 u + (lower_block_projection_1 u)ᵀ) = k • lower_block_projection_1 A := by
  have i' := mul_eq_one_comm.1 i
  obtain ⟨n, h_loc_9419⟩ : ∃ n, u.submatrix (spe_100 g r) (spe_100 g r ∘ .inl) = fromRows (algebraic_descent_of_valuation_tests u) (fromRows n 0) :=
    ⟨u.submatrix (spe_100 g r ∘ .inr ∘ .inl) (spe_100 g r ∘ .inl), by
      ext ((x | x) | x | x) (y | y) <;> try rfl
      all_goals exact (congrFun (row x) _).trans (Pi.single_eq_of_ne (by simp [spe_100, zmod_cast_ne_of_lt_seven]) _)⟩
  have u0 : u.submatrix (spe_100 g r) (spe_100 g r ∘ .inr ∘ .inr) = fromRows (relation_term_family u) (fromRows (lower_block_projection_1 u) 1) := by
    ext (x | x | x) y <;> try rfl
    exact (congrFun (row x) _).trans (by simp [spe_100, Pi.single_apply, one_apply, eq_comm])
  have j : (J (Fin (g + r)) R).submatrix (spe_100 g r) (spe_100 g r) = fromBlocks (J (Fin g) R) 0 0 (fromBlocks 0 (-1) 1 0) := by
    ext ((x | x) | x | x) ((y | y) | y | y) <;> simp [spe_100, J, one_apply, zmod_cast_ne_of_lt_seven, fun a b => (zmod_cast_ne_of_lt_seven (g₀ := g) (g₁ := r) a b).symm]
  have exists_subst_hom_preserving_constant : ∀ {p q : Type} (a : p → power_series_order_ideal g ⊕ Fin r ⊕ Fin r) (b : q → power_series_order_ideal g ⊕ Fin r ⊕ Fin r) (A' A : upper_half_plane_relation (g + r) R),
      A' * u = u * A → (u.submatrix (spe_100 g r) (spe_100 g r ∘ a))ᵀ * ((J (Fin (g + r)) R).submatrix (spe_100 g r) (spe_100 g r) *
        (A'.submatrix (spe_100 g r) (spe_100 g r) * u.submatrix (spe_100 g r) (spe_100 g r ∘ b))) =
      k • ((J (Fin (g + r)) R).submatrix (spe_100 g r) (spe_100 g r) * A.submatrix (spe_100 g r) (spe_100 g r ∘ b)).submatrix a id :=
    fun a b A' A e => by
      rw [submatrix_mul_equiv A' u _ (spe_100 g r), submatrix_mul_equiv (J _ R) _ _ (spe_100 g r),
        submatrix_mul_equiv (J _ R) A _ (spe_100 g r), transpose_submatrix, submatrix_mul_equiv uᵀ _ _ (spe_100 g r), e,
        ← mul_assoc, ← mul_assoc, m, smul_mul_assoc]
      rfl
  rw [j] at exists_subst_hom_preserving_constant
  have c0 : ∀ A : upper_half_plane_relation (g + r) R, ∃ x, A.submatrix (spe_100 g r) (spe_100 g r ∘ .inr ∘ .inr) = fromRows (relation_term_family A) (fromRows (lower_block_projection_1 A) x) :=
    fun A => ⟨A.submatrix (spe_100 g r ∘ .inr ∘ .inr) (spe_100 g r ∘ .inr ∘ .inr), by ext (x | x | x) y <;> rfl⟩
  have s1 : ∀ {q : Type} (a : Matrix (power_series_order_ideal g) q R) (b : Matrix (Fin r ⊕ Fin r) q R), (fromRows a b).submatrix .inl id = a :=
    fun _ _ => rfl
  have s2 : ∀ {q : Type} (a : Matrix (power_series_order_ideal g) q R) (b c : Matrix (Fin r) q R),
    (fromRows a (fromRows b c)).submatrix (.inr ∘ .inr) id = c := fun _ _ _ => rfl
  have h1 := exists_subst_hom_preserving_constant .inl .inl 1 1 (by simp)
  have h2 := exists_subst_hom_preserving_constant .inl (.inr ∘ .inr) 1 1 (by simp)
  rw [h_loc_9419, submatrix_one_equiv, show (1 : upper_half_plane_relation (g + r) R).submatrix (spe_100 g r) (spe_100 g r ∘ .inl) = fromRows 1 0 by
    ext (x | x) y <;> simp [one_apply]] at h1
  rw [h_loc_9419, u0, submatrix_one_equiv, show (1 : upper_half_plane_relation (g + r) R).submatrix (spe_100 g r) (spe_100 g r ∘ .inr ∘ .inr) =
    fromRows 0 (fromRows 0 1) by ext (x | x | x) y <;> simp [one_apply]] at h2
  simp only [fromBlocks_mul_fromRows, s1, transpose_fromRows, fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_one,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, transpose_zero, smul_zero, Matrix.mul_neg,
    ← Matrix.mul_assoc] at h1 h2
  obtain ⟨k', hk⟩ : ∃ k' : R, algebraic_descent_of_valuation_tests u * (k' • (-J (Fin g) R * ((algebraic_descent_of_valuation_tests u)ᵀ * J (Fin g) R))) = 1 := by
    rcases isEmpty_or_nonempty (power_series_order_ideal g) with _ | ⟨⟨x⟩⟩
    · exact ⟨0, Subsingleton.elim _ _⟩
    have a : k • (J (Fin (g + r)) R * (u' * (-J (Fin (g + r)) R * u'ᵀ))) = 1 := by
      rw [← smul_mul_assoc, ← m, mul_assoc, ← mul_assoc u, i', one_mul, mul_assoc, ← mul_assoc (J _ R), mul_neg, J_squared,
        neg_neg, one_mul, ← transpose_mul, i, transpose_one]
    have b := congrFun (congrFun a (spe_100 g r (.inl x))) (spe_100 g r (.inl x))
    rw [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_comm] at b
    exact ⟨_, mul_eq_one_comm.1 (by
      rw [smul_mul_assoc, mul_assoc, h1, mul_smul_comm, smul_smul, b, one_smul, neg_mul, J_squared, neg_neg])⟩
  refine ⟨h1, ⟨_, hk⟩, fun A c v X e => ?_⟩
  have e' : period_block_matrix_1 c v X * u = u * A := by
    rw [← one_mul (period_block_matrix_1 c v X), ← i', mul_assoc u, e, mul_assoc, mul_assoc, i, mul_one]
  have h3 := exists_subst_hom_preserving_constant .inl (.inr ∘ .inr) _ _ e'
  have h4 := exists_subst_hom_preserving_constant (.inr ∘ .inr) (.inr ∘ .inr) _ _ e'
  obtain ⟨x, hx⟩ := c0 A
  rw [u0, hx, period_block_matrix_1, reindex_apply, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id] at h3 h4
  rw [h_loc_9419] at h3
  have fa : ∀ a b c d : IteratedIdealBounds r R, fromRows a b + fromRows c d = fromRows (a + c) (b + d) := fun _ _ _ _ => by
    ext (x | x) y <;> rfl
  simp only [fromBlocks_mul_fromRows, s1, s2, transpose_fromRows, fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_one,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, transpose_zero, Matrix.mul_neg, Matrix.neg_mul, fromRows_mul, fa,
    transpose_one, Matrix.mul_smul, Matrix.smul_mul, neg_smul, ← Matrix.mul_assoc] at h3 h4
  refine ⟨sub_eq_zero.1 ?_, by clear * - h4; rw [← h4, tensor_pair_data, smul_add]; module⟩
  clear * - h1 h2 h3 hk
  have z : (algebraic_descent_of_valuation_tests u)ᵀ * J (Fin g) R * (v - c • relation_term_family u - algebraic_descent_of_valuation_tests u * relation_term_family A) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc, h1, Matrix.smul_mul, ← h3,
      eq_of_sub_eq_zero ((sub_eq_add_neg _ _).trans h2)]
    module
  rw [← Matrix.one_mul (_ - _), ← hk, Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_assoc, z]
  simp
end

theorem rat_eq_zero_of_all_dvd {x : ℚ} (h : ∀ N : ℕ, 0 < N → ∃ z : ℤ, x = N * z) : x = 0 := by
  obtain ⟨a, rfl⟩ := h 1 one_pos
  obtain ⟨z, e⟩ := h (a.natAbs + 1) (Nat.succ_pos _)
  have : a = ((a.natAbs + 1 : ℕ) : ℤ) * z := by
    rw [Nat.cast_one, one_mul] at e
    exact Int.cast_injective (α := ℚ) (by rw [Int.cast_mul, Int.cast_natCast, ← e])
  simp [Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ⟨z, this⟩ (by omega)]
theorem theta_level_iff_smul {D : ℕ} {P : Matrix (power_series_order_ideal g × Fin r) (power_series_order_ideal g × Fin r) ℤ} {w : is_admissible_matrix.is_projective_tensor_power g r ℚ} :
    ThetaLevelHypotheses D P w ↔ exists_ball_eventually_regular (P.map (Int.castRingHom ℚ)) w = (D : ℚ) • w :=
  ⟨fun h => Matrix.ext fun i j => congrFun h (i, j), fun h => funext fun p => congrFun (congrFun h p.1) p.2⟩
theorem theta_level_of_polynomial_map {D : ℕ} {P : Matrix (power_series_order_ideal g × Fin r) (power_series_order_ideal g × Fin r) ℤ} (h : P * P = (D : ℤ) • P) (w : is_admissible_matrix.is_projective_tensor_power g r ℚ) :
    ThetaLevelHypotheses D P (exists_ball_eventually_regular (P.map (Int.castRingHom ℚ)) w) := theta_level_iff_smul.2 (by
  rw [← tensor_action_mul_1, ← Matrix.map_mul, h, map_smul_comm, homogeneous_family_smul_pow, map_natCast])
theorem lift {m n : Type} (N : ℕ) (x : Matrix m n (ZMod N)) : ∃ y : Matrix m n ℤ, y.map (Int.castRingHom (ZMod N)) = x := by
  choose y h using fun i j => ZMod.intCast_surjective (x i j)
  exact ⟨of y, Matrix.ext h⟩
theorem witt_lie_lift_bot (E : Ext) (T : WittCoordinateLift (g + r)) : witt_lie_lift ⊥ T ≤ is_admissible_matrix.subobject_of_weighted_submodule T := sup_le le_rfl fun A h => by
  obtain ⟨S, y, rfl⟩ := (exists_generated_affine_relation E).1 h
  rw [(Submodule.mem_bot ℚ).1 y, denominator_at_zero E.scaled_det_eq_of_mem_span.1]
  exact zero_mem _

theorem conjugate_witt_matrix_relation (E : Ext) {σ : ℂ ≃+* ℂ} {T T' : WittCoordinateLift (g + r)} {u} (mm : ConjugateLiftConditions σ T T' u) {𝔨 B L} (t : IndicatorDecomposition 𝔨 B L)
    (ad : is_admissible_matrix.SmallRangeSequence (mk true 𝔨 B L) T) {D : ℕ} {P P' : Matrix (power_series_order_ideal g × Fin r) (power_series_order_ideal g × Fin r) ℤ} (pp : P * P = (D : ℤ) • P)
    (hB : ∀ w, w ∈ B ↔ ThetaLevelHypotheses D P w) (hP : ∀ N : ℕ, 0 < N → weighted_degree_sequence_condition.Isr_100 N (norm_sq_mul_pow_le_sum_of_squares (Fin r) (algebraic_descent_of_valuation_tests (u N)) * P - P' * norm_sq_mul_pow_le_sum_of_squares (Fin r) (algebraic_descent_of_valuation_tests (u N))))
    (N : ℕ) (is_compatible_lie_extension : 0 < N) : (∀ χ : IteratedIdealBounds r ℤ, (∀ S ∈ L, (χ.map (Int.cast : ℤ → ℚ) * S).trace = 0) → ∀ x y,
      (N : ℤ) ∣ (χ * tensor_pair_data (exists_ball_eventually_regular P' x) (exists_ball_eventually_regular P' y)).trace) ∧ ∃ b n, ∀ c v X, exists_derivation_over_algebraic_extension (period_block_matrix_1 c v X) ∈ witt_lie_lift ⊥ T' →
      weighted_degree_sequence_condition.Isr_100 N ((D : ℤ) • (v - c • b) - exists_ball_eventually_regular P' (v - c • b)) ∧ ∀ χ : IteratedIdealBounds r ℤ,
        (∀ S ∈ L, (χ.map (Int.cast : ℤ → ℚ) * S).trace = 0) → (N : ℤ) ∣ (χ * (X + tensor_pair_data v b - c • n)).trace := by
  obtain ⟨u', padic_valuation_matrix_mul, valuation_int_eq_one_of_not_dvd_1⟩ := ((E.exists_independent_descent.2.1 g r).1 σ T T' u mm).1
  obtain ⟨k, -, hk⟩ := mm.mul N is_compatible_lie_extension
  let φ := Int.castRingHom (ZMod N)
  have exists_monic_division_degree_bound : ∀ z : ℤ, (N : ℤ) ∣ z ↔ φ z = 0 := fun z => (ZMod.intCast_zmod_eq_zero_iff_dvd z N).symm
  obtain ⟨h1, ⟨u₁, h2⟩, h3⟩ := symplectic_similitude_restriction (u := (u N).map φ) (u' := (u' N).map φ) (k := φ k)
    (by
      have : (_ : upper_half_plane_relation _ ℤ).map φ = (_ : upper_half_plane_relation _ ℤ).map φ := scaled_corrections_mem_valuation_subring.congruent_iff_eq_add_smul.1 (valuation_int_eq_one_of_not_dvd_1 N is_compatible_lie_extension)
      rwa [Matrix.map_mul, Matrix.map_one _ (map_zero φ) (map_one φ)] at this)
    (fun j => funext fun x => by simp [mm.row, Pi.single_apply]) (by
      have : (_ : upper_half_plane_relation _ ℤ).map φ = (_ : upper_half_plane_relation _ ℤ).map φ := scaled_corrections_mem_valuation_subring.congruent_iff_eq_add_smul.1 hk
      rwa [Matrix.map_mul, Matrix.map_mul, map_smul_comm, map_J] at this)
  have cm : ∀ w, exists_ball_eventually_regular (P'.map φ) (algebraic_descent_of_valuation_tests ((u N).map φ) * w) = algebraic_descent_of_valuation_tests ((u N).map φ) * exists_ball_eventually_regular (P.map φ) w := fun w => by
    have : (norm_sq_mul_pow_le_sum_of_squares (Fin r) (algebraic_descent_of_valuation_tests (u N)) * P).map φ = (P' * norm_sq_mul_pow_le_sum_of_squares (Fin r) (algebraic_descent_of_valuation_tests (u N))).map φ := Matrix.ext fun i j =>
      sub_eq_zero.1 ((map_sub φ _ _).symm.trans ((exists_monic_division_degree_bound _).1 (hP N is_compatible_lie_extension i j)))
    rw [Matrix.map_mul, Matrix.map_mul, norm_sq_mul_pow_le_sum_of_squares, blockDiagonal_map _ _ (map_zero φ)] at this
    rw [← admissible_action, ← admissible_action, ← tensor_action_mul_1, ← tensor_action_mul_1]
    exact congrArg (exists_ball_eventually_regular · w) this.symm
  have adjoint_conjugate_bracket_coordinates : ∀ χ X : IteratedIdealBounds r ℤ, (∀ S ∈ L, (χ.map (Int.cast : ℤ → ℚ) * S).trace = 0) → X.map (Int.castRingHom ℚ) ∈ L →
      (χ.map φ * (φ k • X.map φ)).trace = 0 := fun χ X h x => by
    rw [Matrix.mul_smul, trace_smul, ← automorphic_translation_sign, show (χ * X).trace = 0 from
      (Int.cast_eq_zero (α := ℚ) (n := (χ * X).trace)).1 ((automorphic_translation_sign (Int.castRingHom ℚ) χ X).trans (h _ x)),
      map_zero, smul_zero]
  refine ⟨fun χ h x y => (exists_monic_division_degree_bound _).2 ?_, relation_term_family (u N), lower_block_projection_1 (u N) + (lower_block_projection_1 (u N))ᵀ, fun c v X h => ?_⟩
  · obtain ⟨x', ex⟩ := lift N (u₁ * x.map φ)
    obtain ⟨y', specialize_coefficients⟩ := lift N (u₁ * y.map φ)
    rw [automorphic_translation_sign, map_tensor_pair, map_regular_specialization, map_regular_specialization, ← Matrix.one_mul (x.map φ), ← Matrix.one_mul (y.map φ), ← h2, Matrix.mul_assoc,
      Matrix.mul_assoc, ← ex, ← specialize_coefficients, cm, cm, pairing_mul_similitude h1, ← map_regular_specialization, ← map_regular_specialization, ← map_tensor_pair]
    refine adjoint_conjugate_bracket_coordinates χ _ h ?_
    rw [map_tensor_pair, map_regular_specialization, map_regular_specialization]
    exact t.2.2.2 _ ((hB _).2 (theta_level_of_polynomial_map pp _)) _ ((hB _).2 (theta_level_of_polynomial_map pp _))
  obtain ⟨A, ⟨hA, -⟩, e⟩ := (E.exists_independent_descent.2.2 g r _ _ _ _ ⊥ padic_valuation_matrix_mul fun S h => (Submodule.mem_bot ℚ).1 h ▸ isSymm_zero).2 N is_compatible_lie_extension
    (period_block_matrix_1 c v X) ⟨h, by
      rw [show exists_derivation_over_algebraic_extension (period_block_matrix_1 c v X) = bounded_aeval_of_common_denominator _ 0 _ _ from map_matrix_expression (Int.castRingHom ℚ) c v X,
        ((E.scaled_det_eq_of_mem_span.1 g r).1 ℚ _ 0 0 0 0 _ 0 _ 0).2.2.1]
      exact zero_mem _⟩
  obtain ⟨c', -, a, -, w, hw, S, hS, eA⟩ := (mk_iff E t).1
    (((E.scaled_det_eq_of_mem_span.2.2.2.2.1 g r).2.2 T mm.src).2.1 _ ad.2.2 (witt_lie_lift_bot E T hA))
  have e1 : (relation_term_family A).map (Int.castRingHom ℚ) = w := (congrArg relation_term_family eA).trans (Matrix.ext fun _ _ => specialize_block_matrix ..)
  have e2 : (lower_block_projection_1 A).map (Int.castRingHom ℚ) = S := (congrArg lower_block_projection_1 eA).trans (Matrix.ext fun _ _ => specialize_block_matrix ..)
  have spe_100 : exists_ball_eventually_regular P (relation_term_family A) = (D : ℤ) • relation_term_family A := Matrix.map_injective (f := Int.castRingHom ℚ) Int.cast_injective (by
    beta_reduce
    rw [map_regular_specialization, map_smul_comm, e1, map_natCast]; exact theta_level_iff_smul.1 ((hB w).1 hw))
  obtain ⟨r1, r2⟩ := h3 (A.map φ) (φ c) (v.map φ) (X.map φ) (by
    have : (_ : upper_half_plane_relation _ ℤ).map φ = (_ : upper_half_plane_relation _ ℤ).map φ := scaled_corrections_mem_valuation_subring.congruent_iff_eq_add_smul.1 e
    rwa [Matrix.map_mul, Matrix.map_mul, map_matrix_expression] at this)
  have add_le_mul_add_div : (v - c • relation_term_family (u N)).map φ = algebraic_descent_of_valuation_tests ((u N).map φ) * (relation_term_family A).map φ := by
    rw [Matrix.map_sub _ (map_sub φ), map_smul_comm]; exact r1
  refine ⟨fun i j => (exists_monic_division_degree_bound _).2 (congrFun (congrFun (show Matrix.map _ φ = 0 from ?_) i) j), fun χ h => (exists_monic_division_degree_bound _).2 ?_⟩
  · rw [Matrix.map_sub _ (map_sub φ), map_smul_comm, map_regular_specialization, add_le_mul_add_div, cm, ← map_regular_specialization, spe_100, map_smul_comm, Matrix.mul_smul, sub_self]
  · rw [automorphic_translation_sign, Matrix.map_sub _ (map_sub φ), Matrix.map_add _ (map_add φ), map_smul_comm, map_tensor_pair,
      Matrix.map_add _ (map_add φ)]
    exact (congrArg (fun x => (χ.map φ * x).trace) r2).trans (adjoint_conjugate_bracket_coordinates χ _ h (e2 ▸ hS))
end is_admissible_matrix.PointedDifferentialAlgebra
