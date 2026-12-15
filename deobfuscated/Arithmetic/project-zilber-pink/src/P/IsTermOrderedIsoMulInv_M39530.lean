import P.ReducedPeriodMatrixBound_M49788
import P.DisjointAverageNormDistBounds_M17161

set_option autoImplicit false

noncomputable section
namespace is_admissible_matrix.analytic_matrix_data
open Matrix Complex SiegelGeometry Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
variable {G : ℕ}
def ist_101 (G : ℕ) : Matrix (power_series_order_ideal G) (Fin G) ℂ := fromRows 1 0
def deriv_eq_sub_base_value (G : ℕ) : Matrix (Fin G) (power_series_order_ideal G) ℂ := fromCols 0 1
def o153732 (Δ : WittCoordinateLift G) : upper_half_plane_relation G ℂ := fromBlocks 0 Δ 0 0

theorem period_matrix_bezout (T : WittCoordinateLift G) : ist_101 G * derivation_to_triples T + stacked_period_matrix T * deriv_eq_sub_base_value G = 1 := by
  rw [ist_101, deriv_eq_sub_base_value, derivation_to_triples, stacked_period_matrix, fromRows_mul_fromCols, fromRows_mul_fromCols, fromBlocks_add, ← fromBlocks_one]
  simp
theorem derivation_mul_period_eq_zero_1 (T : WittCoordinateLift G) : derivation_to_triples T * stacked_period_matrix T = 0 := by simp [derivation_to_triples, stacked_period_matrix, fromCols_mul_fromRows]
theorem level_seven_order_nonneg (Δ : WittCoordinateLift G) : o153732 Δ * o153732 Δ = 0 := by simp [o153732, fromBlocks_multiply]
theorem operator_neg (Δ : WittCoordinateLift G) : o153732 (-Δ) = -o153732 Δ := by simp [o153732, fromBlocks_neg]
theorem triple_map_add (T Δ : WittCoordinateLift G) : derivation_to_triples (T + Δ) = derivation_to_triples T * (1 - o153732 Δ) := by
  rw [Matrix.mul_sub, Matrix.mul_one, derivation_to_triples, derivation_to_triples, o153732, fromCols_mul_fromBlocks]
  ext i (j | j) <;> simp
  ring
theorem stacked_period_matrix_add (T Δ : WittCoordinateLift G) : stacked_period_matrix (T + Δ) = (1 + o153732 Δ) * stacked_period_matrix T := by
  rw [Matrix.add_mul, Matrix.one_mul, stacked_period_matrix, stacked_period_matrix, o153732, fromBlocks_mul_fromRows]
  ext (i | i) j <;> simp

def pair_eq_code_of_equality (T : WittCoordinateLift G) : upper_half_plane_relation G ℂ →ₗ[ℂ] WittCoordinateLift G where
  toFun A := derivation_to_triples T * A * stacked_period_matrix T
  map_add' A B := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' t A := by simp
def coordinate_reduction_hom (T : WittCoordinateLift G) : upper_half_plane_relation G ℂ →ₗ[ℂ] Matrix (Fin G) (power_series_order_ideal G) ℂ × Matrix (power_series_order_ideal G) (Fin G) ℂ where
  toFun A := (derivation_to_triples T * A, A * stacked_period_matrix T)
  map_add' A B := by rw [Matrix.mul_add, Matrix.add_mul]; rfl
  map_smul' t A := by simp

theorem evaluation_dimension_eq_finrank (U : Submodule ℂ (upper_half_plane_relation G ℂ)) (T : WittCoordinateLift G) : finite_evaluation_comparison U T = finrank ℂ (U.map (pair_eq_code_of_equality T)) :=
  congrArg (fun V : Submodule ℂ _ => finrank ℂ V) (Submodule.span_eq (U.map (pair_eq_code_of_equality T)))
theorem comparison_eq_finrank_map (U : Submodule ℂ (upper_half_plane_relation G ℂ)) (T : WittCoordinateLift G) : matrix_comparison_of_valuative_condition U T = finrank ℂ (U.map (coordinate_reduction_hom T)) :=
  congrArg (fun V : Submodule ℂ _ => finrank ℂ V) (Submodule.span_eq (U.map (coordinate_reduction_hom T)))
theorem twice_valuation_bound_eq_lift_add_finrank (𝔩 : Lie G) (T : WittCoordinateLift G) : is_admissible_matrix.dyadic_quadratic_valuation_bound 𝔩 T = finite_evaluation_comparison (is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔩) T := by
  rw [evaluation_dimension_eq_finrank, is_admissible_matrix.exists_uniform_bound_of_small_sq_integral, Submodule.map_span, Set.image_image]
  rfl

theorem finrank_map_add_finrank_inf_ker {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W]
    (f : V →ₗ[ℂ] W) (U : Submodule ℂ V) : finrank ℂ (U.map f) + finrank ℂ ↥(U ⊓ LinearMap.ker f) = finrank ℂ U := by
  rw [← LinearMap.finrank_range_add_finrank_ker (f ∘ₗ U.subtype), LinearMap.range_comp, Submodule.range_subtype,
    LinearMap.ker_comp, ← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]

theorem adjoint_kernel_decomposition (T : WittCoordinateLift G) (J : upper_half_plane_relation G ℂ) (h1 : J * stacked_period_matrix T = I • stacked_period_matrix T) (h2 : derivation_to_triples T * J = -I • derivation_to_triples T) (h3 : J * J = -1) :
    LinearMap.ker (pair_eq_code_of_equality T) = LinearMap.ker (ad J * ad J - (2 * I) • ad J) ∧
    LinearMap.ker (coordinate_reduction_hom T) = LinearMap.ker (ad J - (2 * I) • 1) := by
  have i0 : (2 * I : ℂ) ≠ 0 := by simp
  have hL : ∀ {n : Type} (Z : Matrix (power_series_order_ideal G) n ℂ), derivation_to_triples T * Z = 0 ↔ J * Z - I • Z = 0 := fun Z => by
    refine ⟨fun h => ?_, fun h => presentation_support_restriction i0 ?_⟩
    · have : Z = stacked_period_matrix T * (deriv_eq_sub_base_value G * Z) := by
        conv_lhs => rw [← Matrix.one_mul Z, ← period_matrix_bezout T, Matrix.add_mul, Matrix.mul_assoc, h, Matrix.mul_zero,
          zero_add, Matrix.mul_assoc]
      rw [this, ← Matrix.mul_assoc J, h1, Matrix.smul_mul, sub_self]
    · have := congrArg (derivation_to_triples T * ·) h
      simp only [Matrix.mul_sub, ← Matrix.mul_assoc, h2, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_zero] at this
      linear_combination (norm := module) -this
  have hR : ∀ Z : upper_half_plane_relation G ℂ, Z * stacked_period_matrix T = 0 ↔ Z * J + I • Z = 0 := fun Z => by
    refine ⟨fun h => ?_, fun h => presentation_support_restriction i0 ?_⟩
    · have : Z = Z * ist_101 G * derivation_to_triples T := by
        conv_lhs => rw [← Matrix.mul_one Z, ← period_matrix_bezout T, Matrix.mul_add, ← Matrix.mul_assoc Z (stacked_period_matrix T), h,
          Matrix.zero_mul, add_zero, ← Matrix.mul_assoc]
      rw [this, Matrix.mul_assoc _ _ J, h2, Matrix.mul_smul, neg_smul, neg_add_cancel]
    · have := congrArg (· * stacked_period_matrix T) h
      simp only [Matrix.add_mul, Matrix.mul_assoc, h1, Matrix.smul_mul, Matrix.mul_smul, Matrix.zero_mul] at this
      linear_combination (norm := module) this
  have l1 : ∀ A, J * (J * A) = -A := fun A => by rw [← mul_assoc, h3, neg_one_mul]
  have exists_square_decomposition_of_quartic : ∀ A, A * J * J = -A := fun A => by rw [mul_assoc, h3, mul_neg_one]
  refine ⟨Submodule.ext fun A => ?_, Submodule.ext fun A => ?_⟩
  · show derivation_to_triples T * A * stacked_period_matrix T = 0 ↔ ad J (ad J A) - (2 * I) • ad J A = 0
    rw [Matrix.mul_assoc, hL, ← Matrix.mul_assoc, ← Matrix.smul_mul, ← Matrix.sub_mul, hR]
    have : ad J (ad J A) - (2 * I) • ad J A = (-2 : ℂ) • ((J * A - I • A) * J + I • (J * A - I • A)) := by
      simp only [ad_apply_eq_sum, mul_sub, sub_mul, l1, exists_square_decomposition_of_quartic, smul_mul_assoc, mul_assoc J A J]
      linear_combination (norm := module) -((2 * I_mul_I) • A)
    rw [this, smul_eq_zero, or_iff_right (by norm_num)]
  · show (derivation_to_triples T * A, A * stacked_period_matrix T) = 0 ↔ J * A - A * J - (2 * I) • A = 0
    rw [Prod.mk_eq_zero, hL, hR]
    refine ⟨fun h => by linear_combination (norm := module) h.1 - h.2, fun h => ?_⟩
    have a := congrArg (J * ·) h
    have b := congrArg (· * J) h
    simp only [mul_sub, sub_mul, l1, exists_square_decomposition_of_quartic, smul_mul_assoc, mul_smul_comm, mul_zero, zero_mul, mul_assoc J A J] at a b
    have c : J * A + A * J = 0 := presentation_support_restriction i0 (by linear_combination (norm := module) -a - b)
    exact ⟨presentation_support_restriction two_ne_zero (by linear_combination (norm := module) c + h),
      presentation_support_restriction two_ne_zero (by linear_combination (norm := module) c - h)⟩

theorem shift (U : Submodule ℂ (upper_half_plane_relation G ℂ)) (hb : ∀ A ∈ U, ∀ B ∈ U, ad A B ∈ U) (T Δ : WittCoordinateLift G) (h : o153732 Δ ∈ U) :
    finite_evaluation_comparison U (T + Δ) ≤ finite_evaluation_comparison U T ∧ matrix_comparison_of_valuative_condition U (T + Δ) ≤ matrix_comparison_of_valuative_condition U T := by
  have e := level_seven_order_nonneg Δ
  have st : ∀ A ∈ U, (1 - o153732 Δ) * A * (1 + o153732 Δ) ∈ U := fun A a => by
    convert add_mem (sub_mem a (hb _ h _ a)) (U.smul_mem (2 : ℂ)⁻¹ (hb _ h _ (hb _ h _ a))) using 1
    have : ad (o153732 Δ) (ad (o153732 Δ) A) = (2 : ℂ) • -(o153732 Δ * A * o153732 Δ) := by
      rw [two_smul]
      simp only [ad_apply_eq_sum]
      linear_combination (norm := noncomm_ring) e * A + A * e
    rw [this, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul, ad_apply_eq_sum]
    noncomm_ring
  have e1 : (1 + o153732 Δ) * (1 - o153732 Δ) = 1 := by linear_combination (norm := noncomm_ring) -e
  simp only [evaluation_dimension_eq_finrank, comparison_eq_finrank_map]
  constructor
  · refine Submodule.finrank_mono ?_
    rintro _ ⟨A, a, rfl⟩
    refine ⟨_, st A a, ?_⟩
    show derivation_to_triples T * ((1 - o153732 Δ) * A * (1 + o153732 Δ)) * stacked_period_matrix T = derivation_to_triples (T + Δ) * A * stacked_period_matrix (T + Δ)
    simp only [triple_map_add, stacked_period_matrix_add, Matrix.mul_assoc]
  · let Ψ : Matrix (Fin G) (power_series_order_ideal G) ℂ × Matrix (power_series_order_ideal G) (Fin G) ℂ →ₗ[ℂ]
        Matrix (Fin G) (power_series_order_ideal G) ℂ × Matrix (power_series_order_ideal G) (Fin G) ℂ :=
      { toFun := fun p => (p.1 * (1 - o153732 Δ), (1 + o153732 Δ) * p.2)
        map_add' := fun p q => by simp only [Prod.fst_add, Prod.snd_add, Matrix.add_mul p.1,
          Matrix.mul_add _ p.2, Prod.mk_add_mk]
        map_smul' := fun t p => by simp }
    refine le_trans (Submodule.finrank_mono ?_) (Submodule.finrank_map_le Ψ _)
    rintro _ ⟨A, a, rfl⟩
    refine ⟨_, ⟨_, st A a, rfl⟩, Prod.ext ?_ ?_⟩
    · show derivation_to_triples T * ((1 - o153732 Δ) * A * (1 + o153732 Δ)) * (1 - o153732 Δ) = derivation_to_triples (T + Δ) * A
      simp only [triple_map_add, Matrix.mul_assoc, e1, Matrix.mul_one]
    · show (1 + o153732 Δ) * ((1 - o153732 Δ) * A * (1 + o153732 Δ) * stacked_period_matrix T) = A * stacked_period_matrix (T + Δ)
      simp only [stacked_period_matrix_add, ← Matrix.mul_assoc, e1, Matrix.one_mul]

theorem to_complex_mul (A B : upper_half_plane_relation G ℚ) : is_admissible_matrix.toC (A * B) = is_admissible_matrix.toC A * is_admissible_matrix.toC B := Matrix.map_mul (f := Rat.castHom ℂ)
theorem complexify_sub (A B : upper_half_plane_relation G ℚ) : is_admissible_matrix.toC (A - B) = is_admissible_matrix.toC A - is_admissible_matrix.toC B := by ext; simp [is_admissible_matrix.toC]

theorem commutator_mem_scalar_extension (𝔩 : Lie G) : ∀ A ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔩, ∀ B ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔩, ad A B ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔩 := by
  have k : ∀ A : upper_half_plane_relation G ℂ, (∀ B ∈ 𝔩, ad A (is_admissible_matrix.toC B) ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔩) → ∀ B ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔩, ad A B ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔩 := fun A h =>
    show is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔩 ≤ (is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔩).comap (ad A) from Submodule.span_le.2 (by rintro _ ⟨B, b, rfl⟩; exact h B b)
  refine fun A a => k A fun B b => ?_
  have := neg_mem (k (is_admissible_matrix.toC B) (fun C c => Submodule.subset_span ⟨_, 𝔩.lie_mem b c, by
    rw [Ring.lie_def, complexify_sub, to_complex_mul, to_complex_mul, ad_apply_eq_sum]⟩) A a)
  rwa [ad_apply_eq_sum, neg_sub] at this

theorem lie_uniform_bound (𝔩 : Lie G) : is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔩 ≤ disjoint_average_norm_dist_bounds (is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔩) := Submodule.span_le.2 (by
  rintro _ ⟨B, b, rfl⟩
  refine Submodule.subset_span ⟨B, b, ?_⟩
  ext
  simp [exists_alg_equiv_of_fixed_values, is_admissible_matrix.toC])

theorem map_symplectic_matrix_1 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : (J (Fin G) R).map f = J (Fin G) S := by
  ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite f]

theorem finite_span_of_bounded_images {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {a : upper_half_plane_relation G R} (h : PlaceSpecialization a) : PlaceSpecialization (a.map f) := by
  have := congrArg (fun A : upper_half_plane_relation G R => A.map f) h
  simpa only [PlaceSpecialization, Matrix.map_add _ (map_add f), Matrix.map_mul, map_symplectic_matrix_1, transpose_map,
    Matrix.map_zero _ (map_zero f)] using this

def period_matrix_submodule (G : ℕ) : Submodule ℂ (upper_half_plane_relation G ℂ) where
  carrier := {a | PlaceSpecialization a}
  add_mem' a b := by
    simp only [Set.mem_setOf_eq, PlaceSpecialization, transpose_add] at a b ⊢
    linear_combination (norm := noncomm_ring) a + b
  zero_mem' := by simp [PlaceSpecialization]
  smul_mem' t A a := by
    simp only [Set.mem_setOf_eq, PlaceSpecialization, transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add] at a ⊢
    rw [a, smul_zero]
end

variable {g r : ℕ}

theorem matrix_eq_of_specialization_eq {R : Type} {A B : upper_half_plane_relation (g + r) R} (h : ∀ x y, A (spe_100 g r x) (spe_100 g r y) = B (spe_100 g r x) (spe_100 g r y)) :
    A = B := by
  ext i j
  obtain ⟨i, rfl⟩ := (spe_100 g r).surjective i
  obtain ⟨j, rfl⟩ := (spe_100 g r).surjective j
  exact h i j

theorem specialization_block_formula {R : Type} [Field R] (c : R) (a : upper_half_plane_relation g R) (v : is_projective_tensor_power g r R) (S : is_admissible_matrix.IteratedIdealBounds r R) (x y) :
    bounded_aeval_of_common_denominator c a v S (spe_100 g r x) (spe_100 g r y) = fromBlocks a (fromCols 0 v) (fromRows (-(vᵀ * J (Fin g) R)) 0)
      (fromBlocks (-c • 1) S 0 (c • 1)) x y := by
  simp only [bounded_aeval_of_common_denominator, eval_sum_elim_eq_algebra_map_mul, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]

theorem map_block_construction_1 {R S : Type} [Field R] [Field S] (f : R →+* S) (c : R) (a : upper_half_plane_relation g R) (v : is_projective_tensor_power g r R) (s : is_admissible_matrix.IteratedIdealBounds r R) :
    (bounded_aeval_of_common_denominator c a v s).map f = bounded_aeval_of_common_denominator (f c) (a.map f) (v.map f) (s.map f) := by
  refine matrix_eq_of_specialization_eq fun x y => ?_
  rw [Matrix.map_apply, specialization_block_formula, specialization_block_formula, ← map_symplectic_matrix_1 f, ← transpose_map, ← Matrix.map_mul]
  generalize vᵀ * J (Fin g) R = w
  rcases x with x | x | x <;> rcases y with y | y | y <;> simp [one_apply, apply_ite f]

def assemble_block_linear_map (g r : ℕ) (R : Type) [Field R] : (R × upper_half_plane_relation g R × is_projective_tensor_power g r R × is_admissible_matrix.IteratedIdealBounds r R) →ₗ[R] upper_half_plane_relation (g + r) R where
  toFun p := bounded_aeval_of_common_denominator p.1 p.2.1 p.2.2.1 p.2.2.2
  map_add' p q := matrix_eq_of_specialization_eq fun x y => by
    simp only [Matrix.add_apply, specialization_block_formula]
    rcases x with x | x | x <;> rcases y with y | y | y <;> simp [Matrix.add_mul, add_mul, add_comm]
  map_smul' t p := matrix_eq_of_specialization_eq fun x y => by
    simp only [Matrix.smul_apply, specialization_block_formula]
    rcases x with x | x | x <;> rcases y with y | y | y <;> simp [mul_assoc]

def tensor_power_pairing (g r : ℕ) (R : Type) [Field R] : is_projective_tensor_power g r R →ₗ[R] is_projective_tensor_power g r R →ₗ[R] is_admissible_matrix.IteratedIdealBounds r R := LinearMap.mk₂ R bilinear_operation_bound
  (fun p p' q => by simp only [bilinear_operation_bound, transpose_add, Matrix.mul_add, Matrix.add_mul]; abel)
  (fun t p q => by simp [bilinear_operation_bound, smul_sub])
  (fun p q q' => by simp only [bilinear_operation_bound, transpose_add, Matrix.mul_add, Matrix.add_mul]; abel)
  (fun t p q => by simp [bilinear_operation_bound, smul_sub])

theorem exists_specialization_decomposition (m1 : block_coordinate_linearity_and_recovery) {A : upper_half_plane_relation (g + r) ℚ} (h : rational_block_condition A) : ∃ c a v S, PlaceSpecialization a ∧ A = bounded_aeval_of_common_denominator c a v S := by
  obtain ⟨h1, c, h2⟩ := h
  obtain ⟨a, v, S, shifted_commutator_sandwich_eq_zero, -, mul_106⟩ := ((m1 g r).2.1 ℚ A (-c)).1 ⟨h1, by simpa using h2⟩
  exact ⟨_, a, v, S, shifted_commutator_sandwich_eq_zero, mul_106⟩

def exists_block_matrix_of_scale_conditions (m1 : block_coordinate_linearity_and_recovery) (𝔥 : Lie (g + r)) (hp : ∀ A ∈ 𝔥, rational_block_condition A) : BlockMatrixModel (power_series_order_ideal (g + r)) (power_series_order_ideal g) (Fin r) where
  el := assemble_block_linear_map g r ℂ
  bilinear_operation_bound := tensor_power_pairing g r ℂ
  sp := period_matrix_submodule g
  h := is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔥
  alt p := sub_self _
  inj c a b S h := (((m1 g r).1 ℂ c 0 0 a 0 b 0 S 0).2.1.1 (h.trans (map_zero (assemble_block_linear_map g r ℂ)).symm)).2
  exists_integral_commutator_expansion c a b S c' a' b' S' h h' := ((m1 g r).1 ℂ c c' 0 a a' b b' S S').2.2.2.2 h h'
  conj c a b S := map_block_construction_1 (starRingEnd ℂ) c a b S
  ad_mem a h a' h' := by
    have k : PlaceSpecialization a := h
    have k' : PlaceSpecialization a' := h'
    show PlaceSpecialization (a * a' - a' * a)
    simp only [PlaceSpecialization, transpose_sub, transpose_mul] at k k' ⊢
    linear_combination (norm := noncomm_ring) a'ᵀ * k - aᵀ * k' - k' * a + k * a'
  par A h := by
    have : is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔥 ≤ ((period_matrix_submodule g).comap (LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _)).map (assemble_block_linear_map g r ℂ) :=
      Submodule.span_le.2 (by
        rintro _ ⟨B, b, rfl⟩
        obtain ⟨c, a, v, S, k, rfl⟩ := exists_specialization_decomposition m1 (hp B b)
        exact ⟨(_, _, _, _), finite_span_of_bounded_images (Rat.castHom ℂ) k, (map_block_construction_1 (Rat.castHom ℂ) c a v S).symm⟩)
    obtain ⟨p, k, rfl⟩ := this h
    exact ⟨_, _, _, _, k, rfl⟩
  hb := commutator_mem_scalar_extension 𝔥
  hc := lie_uniform_bound 𝔥

theorem real_matrix_map_mul {l m n : Type} [Fintype m] (A : Matrix l m ℝ) (B : Matrix m n ℝ) : exists_nonzero_twisted_power_sum (A * B) = exists_nonzero_twisted_power_sum A * exists_nonzero_twisted_power_sum B :=
  Matrix.map_mul (f := ofRealHom)

theorem exists_invariant_square_neg_one (number_field_polynomial_data_2 : upper_half_plane_action_laws) {T : WittCoordinateLift (g + r)} (h : T ∈ theta_coordinate_value_pow_four_transform g r) :
    transfer_invariant_valuation_predicate T * stacked_period_matrix T = I • stacked_period_matrix T ∧ derivation_to_triples T * transfer_invariant_valuation_predicate T = -I • derivation_to_triples T ∧ transfer_invariant_valuation_predicate T * transfer_invariant_valuation_predicate T = -1 := by
  obtain ⟨d, k, -⟩ := number_field_polynomial_data_2 g r T h
  have u := mul_nonsing_inv _ d.isUnit
  have u' := nonsing_inv_mul _ d.isUnit
  refine ⟨((k _).2 rfl).1, ?_, ?_⟩
  · have z : ∀ Z : WittCoordinateLift (g + r), fromCols (0 : WittCoordinateLift (g + r)) Z * (fromBlocks (I • 1) 0 0 (-I • 1) : upper_half_plane_relation (g + r) ℂ) =
        -I • fromCols (0 : WittCoordinateLift (g + r)) Z := fun Z => by
      rw [fromCols_mul_fromBlocks]
      ext i (j | j) <;> simp
    have : derivation_to_triples T * exists_homogeneous_of_bounded_polynomial T * (fromBlocks (I • 1) 0 0 (-I • 1) : upper_half_plane_relation (g + r) ℂ) = -I • (derivation_to_triples T * exists_homogeneous_of_bounded_polynomial T) := by
      rw [exists_homogeneous_of_bounded_polynomial, mul_fromCols, derivation_mul_period_eq_zero_1]
      exact z _
    rw [transfer_invariant_valuation_predicate, ← Matrix.mul_assoc, ← Matrix.mul_assoc, this, Matrix.smul_mul, Matrix.mul_assoc, u, Matrix.mul_one]
  · have : (fromBlocks (I • 1) 0 0 (-I • 1) : upper_half_plane_relation (g + r) ℂ) * fromBlocks (I • 1) 0 0 (-I • 1) = -1 := by
      rw [← fromBlocks_one, fromBlocks_neg]
      simp [fromBlocks_multiply, smul_smul]
    rw [transfer_invariant_valuation_predicate]
    generalize (fromBlocks (I • 1) 0 0 (-I • 1) : upper_half_plane_relation (g + r) ℂ) = D at this
    linear_combination (norm := noncomm_ring) (exists_homogeneous_of_bounded_polynomial T * D) * u' * (D * (exists_homogeneous_of_bounded_polynomial T)⁻¹) + exists_homogeneous_of_bounded_polynomial T * this * (exists_homogeneous_of_bounded_polynomial T)⁻¹ - u

theorem minimal_prime_eq_ker_aeval (l1 : coefficientNorm_1) (m1 : block_coordinate_linearity_and_recovery) (number_field_polynomial_data_2 : upper_half_plane_action_laws) (𝔥 : Lie (g + r)) (hp : ∀ A ∈ 𝔥, rational_block_condition A) {T : WittCoordinateLift (g + r)}
    (h : T ∈ theta_coordinate_value_pow_four_transform g r) : ∃ x y, (exists_block_matrix_of_scale_conditions m1 𝔥 hp).CentralFixedElement (transfer_invariant_valuation_predicate T) (exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting T))) x y := by
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, -⟩ := (l1 g).1 (local_component_lifting T) h.2
  have sq : exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting T)) * exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting T)) = -1 := by
    rw [← real_matrix_map_mul, shifted_commutator_sandwich_eq_zero]
    ext i j
    simp [exists_nonzero_twisted_power_sum, one_apply, apply_ite]
  refine ⟨_, _, (number_field_polynomial_data_2 g r T h).2.2.1, (exists_invariant_square_neg_one number_field_polynomial_data_2 h).2.2, sq, by ext; simp [exists_alg_equiv_of_fixed_values, exists_nonzero_twisted_power_sum], finite_span_of_bounded_images ofRealHom mul_106, ?_⟩
  rw [real_matrix_map_mul, Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc, sq, Matrix.neg_mul, Matrix.one_mul]
  linear_combination (norm := module) I_mul_I • exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T)

def principal_block_linear_map (g r : ℕ) (R : Type) [Field R] : upper_half_plane_relation (g + r) R →ₗ[R] upper_half_plane_relation g R where
  toFun := algebraic_descent_of_valuation_tests
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem period_change_of_coordinates (l1 : coefficientNorm_1) (exi_119 : period_coordinate_list) (polynomial_matrix_data_5 : small_range_lie_subspace_laws) (m1 : block_coordinate_linearity_and_recovery) (number_field_polynomial_data_2 : upper_half_plane_action_laws) (algebra_identity_eq_1 : annihilator_analytic_extension_condition) (𝔥 : Lie (g + r)) (T₀ : WittCoordinateLift (g + r))
    (h₀ : is_admissible_matrix.SmallRangeSequence 𝔥 T₀) (T : WittCoordinateLift (g + r)) (hT : T ∈ theta_coordinate_value_pow_four_transform g r) :
    is_admissible_matrix.SmallRangeSequence 𝔥 T ↔ finite_evaluation_comparison (is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔥) T ≤ finite_evaluation_comparison (is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔥) T₀ ∧ matrix_comparison_of_valuative_condition (is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔥) T ≤ matrix_comparison_of_valuative_condition (is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔥) T₀ := by
  obtain ⟨a1, hp, a3⟩ := h₀
  obtain ⟨x₀, y₀, P₀⟩ := minimal_prime_eq_ker_aeval l1 m1 number_field_polynomial_data_2 𝔥 hp a1
  obtain ⟨x, y, P⟩ := minimal_prime_eq_ker_aeval l1 m1 number_field_polynomial_data_2 𝔥 hp hT
  have weighted_product_pos_and_bound : ∀ T ∈ theta_coordinate_value_pow_four_transform g r, finite_evaluation_comparison (is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔥) T + finrank ℂ ((exists_block_matrix_of_scale_conditions m1 𝔥 hp).matrix_submodule (transfer_invariant_valuation_predicate T)) = finrank ℂ (is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔥) ∧
      matrix_comparison_of_valuative_condition (is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔥) T + finrank ℂ ((exists_block_matrix_of_scale_conditions m1 𝔥 hp).coordinate_field (transfer_invariant_valuation_predicate T)) = finrank ℂ (is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔥) := fun T h => by
    obtain ⟨evr_100, blm_100, def_100⟩ := exists_invariant_square_neg_one number_field_polynomial_data_2 h
    obtain ⟨c1, c2⟩ := adjoint_kernel_decomposition T _ evr_100 blm_100 def_100
    rw [evaluation_dimension_eq_finrank, comparison_eq_finrank_map, BlockMatrixModel.matrix_submodule, BlockMatrixModel.coordinate_field, ← c1, ← c2]
    exact ⟨finrank_map_add_finrank_inf_ker _ _, finrank_map_add_finrank_inf_ker _ _⟩
  obtain ⟨r1, r2⟩ := weighted_product_pos_and_bound T hT
  obtain ⟨add_le_mul_add_div, mul_pow_add_sq_le⟩ := weighted_product_pos_and_bound T₀ a1
  refine ⟨fun h => ?_, fun h => ⟨hT, hp, ?_⟩⟩
  · have e := ((algebra_identity_eq_1 g r 𝔥 T₀ ⟨a1, hp, fun A a => commutator_mem_scalar_extension 𝔥 _ a3 _ (Submodule.subset_span ⟨A, a, rfl⟩)⟩).2.1 T
      ⟨hT, sub_mem h.2.2 a3⟩).2.2
    rw [twice_valuation_bound_eq_lift_add_finrank, twice_valuation_bound_eq_lift_add_finrank] at e
    have := (P₀.power_series_map_of_derivations P h.2.2).1
    omega
  have hf := (P.power_series_map_of_derivations P₀ a3).2 (by omega)
  have valuation_bound_polynomial_eval : ∀ (R : Type) [Field R] (c : R) (a : upper_half_plane_relation g R) (v : is_projective_tensor_power g r R) S, algebraic_descent_of_valuation_tests (bounded_aeval_of_common_denominator c a v S) = a :=
    fun R _ c a v S => ((m1 g r).1 R c 0 0 a 0 v 0 S 0).2.2.1
  let 𝔨 : Lie g :=
    { 𝔥.toSubmodule.map (principal_block_linear_map g r ℚ) with
      lie_mem' := by
        rintro _ _ ⟨A, a, rfl⟩ ⟨B, b, rfl⟩
        refine ⟨_, 𝔥.lie_mem a b, ?_⟩
        obtain ⟨c, a', v, S, k, rfl⟩ := exists_specialization_decomposition m1 (hp A a)
        obtain ⟨c', b', v', S', k', rfl⟩ := exists_specialization_decomposition m1 (hp B b)
        show algebraic_descent_of_valuation_tests (_ * _ - _ * _) = algebraic_descent_of_valuation_tests _ * algebraic_descent_of_valuation_tests _ - algebraic_descent_of_valuation_tests _ * algebraic_descent_of_valuation_tests _
        rw [((m1 g r).1 ℚ c c' 0 a' b' v v' S S').2.2.2.2 k k', valuation_bound_polynomial_eval, valuation_bound_polynomial_eval, valuation_bound_polynomial_eval] }
  have arithmetic_analytic_parametrization_base_change : SiegelGeometry.exists_uniform_bound_of_small_sq_integral 𝔨 = (is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔥).map (principal_block_linear_map g r ℂ) := by
    rw [is_admissible_matrix.exists_uniform_bound_of_small_sq_integral, Submodule.map_span, Set.image_image]
    show Submodule.span ℂ (_ '' (principal_block_linear_map g r ℚ '' _)) = _
    rw [Set.image_image]
    rfl
  have rk : ∀ Y, Y ∈ derivation_residue_set 𝔨 ↔ exists_nonzero_twisted_power_sum Y ∈ (is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔥).map (principal_block_linear_map g r ℂ) := fun Y => by
    have := ((exi_119 g).2.2 𝔨).1 Y 0
    rw [show SiegelGeometry.toC (0 : upper_half_plane_relation g ℝ) = 0 by ext; simp [SiegelGeometry.toC], smul_zero, add_zero, arithmetic_analytic_parametrization_base_change] at this
    exact ⟨fun k => this.2 ⟨k, zero_mem _⟩, fun k => (this.1 k).1⟩
  have translated_coordinate_estimate : upper_half_plane_condition_1 𝔨 := by
    rintro _ ⟨A, a, rfl⟩
    obtain ⟨c, a', v, S, k, rfl⟩ := exists_specialization_decomposition m1 (hp A a)
    show PlaceSpecialization (algebraic_descent_of_valuation_tests (bounded_aeval_of_common_denominator c a' v S))
    rw [valuation_bound_polynomial_eval]
    exact k
  have complex_structure_intertwine_1 : SiegelGeometry.SmallRangeSequence 𝔨 (local_component_lifting T₀) := ⟨a1.2, translated_coordinate_estimate, (rk _).2 ⟨_, a3, by rw [P₀.eq]; exact valuation_bound_polynomial_eval ℂ _ _ _ _⟩⟩
  obtain ⟨-, -, n1, power_growth_estimate_of_le_pow, -⟩ := (polynomial_matrix_data_5 g _).2.1 𝔨 complex_structure_intertwine_1
  have h_loc_2993 := (power_growth_estimate_of_le_pow _).1 ((n1 (local_component_lifting T)).2 ⟨hT.2, translated_coordinate_estimate, fun A a => by
    obtain ⟨B, b, e⟩ := (rk (toR A)).1 (Submodule.subset_span ⟨A, a, rfl⟩)
    obtain ⟨c, a', v, S, -, rfl⟩ := (exists_block_matrix_of_scale_conditions m1 𝔥 hp).par B b
    obtain ⟨v', S', k⟩ := P.norm hf b
    have e' : a' = exists_nonzero_twisted_power_sum (toR A) := (valuation_bound_polynomial_eval ℂ c a' v S).symm.trans e
    refine (rk _).2 ⟨_, k, (valuation_bound_polynomial_eval ℂ _ _ _ _).trans ?_⟩
    rw [e', ad_apply_eq_sum, ← real_matrix_map_mul, ← real_matrix_map_mul]
    ext
    simp [exists_nonzero_twisted_power_sum]⟩)
  obtain ⟨B, b, e⟩ := (rk _).1 h_loc_2993.2.2
  obtain ⟨c, a', v, S, -, rfl⟩ := (exists_block_matrix_of_scale_conditions m1 𝔥 hp).par B b
  have e' : a' = exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting T)) := (valuation_bound_polynomial_eval ℂ c a' v S).symm.trans e
  have w := add_mem b ((exists_block_matrix_of_scale_conditions m1 𝔥 hp).h.smul_mem ((1 + c * I) / 2) (sub_mem a3 ((exists_block_matrix_of_scale_conditions m1 𝔥 hp).hc _ a3)))
  rw [P₀.eq, BlockMatrixModel.conj, P₀.re, ← map_sub, ← map_smul, ← map_add, e'] at w
  refine P.pow_mul_mem_of_span_mul_le hf (b := v + ((1 + c * I) / 2) • (x₀ - exists_alg_equiv_of_fixed_values x₀)) (S := S + ((1 + c * I) / 2) • (y₀ - exists_alg_equiv_of_fixed_values y₀)) ?_
  refine Eq.mp (congrArg (fun p => (exists_block_matrix_of_scale_conditions m1 𝔥 hp).el p ∈ (exists_block_matrix_of_scale_conditions m1 𝔥 hp).h) ?_) w
  refine Prod.ext ?_ (Prod.ext (by simp) rfl)
  simp only [Prod.mk_sub_mk, Prod.smul_mk, Prod.mk_add_mk, conj_I, smul_eq_mul]
  linear_combination c * I_mul_I

end is_admissible_matrix.analytic_matrix_data
