import P.FinrankAdjoinLeCardOfGaloisLabels_M28984
import P.ThetaLevelHypotheses_M67464
import P.DirectionalDerivativeComp_M95539
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.holds_for_admissible_forms.intermediate_field_property_2
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.holds_for_admissible_forms
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {K m n k : Type} [Field K] [CharZero K]
theorem tensor_map_of_pure_tensor_formula {U : Submodule ℚ (Matrix m n ℚ)} {Y : Matrix m n K} (h : Y ∈ extend_matrix_subspace K U) :
    ∀ l : K →ₗ[ℚ] ℚ, Y.map l ∈ U := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    intro l
    convert U.smul_mem (l 1) hA using 1
    ext i j
    change l ((A i j : ℚ) : K) = l 1 * A i j
    rw [mul_comm, ← smul_eq_mul, ← map_smul, Rat.smul_one_eq_cast]
  | zero => intro l; rw [Matrix.map_zero _ (map_zero l)]; exact U.zero_mem
  | add x y _ _ hx hy => intro l; rw [Matrix.map_add _ (map_add l)]; exact U.add_mem (hx l) (hy l)
  | smul a x _ hx => exact fun l => hx (l ∘ₗ LinearMap.mulLeft ℚ a)
theorem mem_of_rational_projections [Fintype m] [Fintype n] (W : Submodule K (Matrix m n K)) (Y : Matrix m n K)
    (h : ∀ l : K →ₗ[ℚ] ℚ, (Y.map l).map (Rat.cast : ℚ → K) ∈ W) : Y ∈ W := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ K
  have e : Y = ∑ i ∈ Finset.univ.biUnion fun p : m × n => (b.repr (Y p.1 p.2)).support,
      b i • (Y.map (b.coord i)).map (Rat.cast : ℚ → K) := by
    ext p q
    conv_lhs => rw [← b.linearCombination_repr (Y p q), Finsupp.linearCombination_apply]
    rw [Matrix.sum_apply, Finsupp.sum_of_support_subset (b.repr (Y p q))
      (Finset.subset_biUnion_of_mem (fun p : m × n => (b.repr (Y p.1 p.2)).support) (Finset.mem_univ (p, q)))
      (fun i a => a • b i) fun _ _ => zero_smul _ _]
    exact Finset.sum_congr rfl fun i _ => by rw [Rat.smul_def, mul_comm]; rfl
  rw [e]
  exact W.sum_mem fun i _ => W.smul_mem _ (h _)
theorem map_rational_matrix_mul_3 [Fintype n] (A : Matrix m n ℚ) (Y : Matrix n k K) (l : K →ₗ[ℚ] ℚ) :
    (A.map (Rat.cast : ℚ → K) * Y).map l = A * Y.map l := by
  ext i j
  simp only [map_apply, Matrix.mul_apply, map_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [← Rat.smul_def, map_smul, smul_eq_mul]
theorem map_mul_rat_cast_matrix [Fintype n] (Y : Matrix m n K) (A : Matrix n k ℚ) (l : K →ₗ[ℚ] ℚ) :
    (Y * A.map (Rat.cast : ℚ → K)).map l = Y.map l * A := by
  ext i j
  simp only [map_apply, Matrix.mul_apply, map_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
theorem rat_cast_matrix_mul [Fintype n] (A : Matrix m n ℚ) (B : Matrix n k ℚ) :
    (A * B).map (Rat.cast : ℚ → K) = A.map (Rat.cast : ℚ → K) * B.map (Rat.cast : ℚ → K) :=
  Matrix.map_mul (f := Rat.castHom K)
theorem cast_complex_matrix_sub (A B : Matrix m n ℚ) : (A - B).map (Rat.cast : ℚ → K) = A.map Rat.cast - B.map Rat.cast :=
  Matrix.map_sub _ Rat.cast_sub _ _
omit [CharZero K] in
theorem rat_matrix_mem_extension_iff {U : Submodule ℚ (Matrix m n ℚ)} {A : Matrix m n ℚ} (h : A ∈ U) :
    A.map (Rat.cast : ℚ → K) ∈ extend_matrix_subspace K U := Submodule.subset_span ⟨A, h, rfl⟩
omit [CharZero K] in
theorem extended_matrix_subspace_le {U : Submodule ℚ (Matrix m n ℚ)} (W : Submodule K (Matrix m n K))
    (h : ∀ A ∈ U, A.map (Rat.cast : ℚ → K) ∈ W) : extend_matrix_subspace K U ≤ W :=
  Submodule.span_le.2 (by rintro _ ⟨A, hA, rfl⟩; exact h A hA)
theorem rat_cast_matrix_mem_of_mem_span {s : Set (Matrix m n ℚ)} (W : Submodule K (Matrix m n K))
    (h : ∀ A ∈ s, A.map (Rat.cast : ℚ → K) ∈ W) {A : Matrix m n ℚ} (hA : A ∈ Submodule.span ℚ s) :
    A.map (Rat.cast : ℚ → K) ∈ W :=
  (Submodule.span_le (p := (W.restrictScalars ℚ).comap (Algebra.linearMap ℚ K).mapMatrix)).2 h hA
end
theorem mem_extended_matrix_subspace {m n : Type} [Fintype m] [Fintype n] {U : Submodule ℚ (Matrix m n ℚ)} {Y : Matrix m n ℝ}
    (h : Y ∈ extend_matrix_subspace ℝ U) : exists_nonzero_twisted_power_sum Y ∈ extend_matrix_subspace ℂ U :=
  mem_of_rational_projections _ _ fun l => rat_matrix_mem_extension_iff (tensor_map_of_pure_tensor_formula h (l ∘ₗ (ofRealAm.toLinearMap.restrictScalars ℚ)))
theorem real_matrix_map_mul {m n k : Type} [Fintype n] (A : Matrix m n ℝ) (B : Matrix n k ℝ) : exists_nonzero_twisted_power_sum (A * B) = exists_nonzero_twisted_power_sum A * exists_nonzero_twisted_power_sum B :=
  Matrix.map_mul (f := ofRealHom)
theorem matrix_transform_sub {m n : Type} (A B : Matrix m n ℝ) : exists_nonzero_twisted_power_sum (A - B) = exists_nonzero_twisted_power_sum A - exists_nonzero_twisted_power_sum B := Matrix.map_sub _ ofReal_sub _ _
theorem rational_matrix_fixed {m n : Type} (A : Matrix m n ℚ) : exists_nonzero_twisted_power_sum (A.map Rat.cast) = A.map Rat.cast := by ext; simp [exists_nonzero_twisted_power_sum]
theorem exists_rational_linear_retraction : ∃ l : ℝ →ₗ[ℚ] ℚ, ∀ q : ℚ, l q = q :=
  let ⟨l, hl⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective 
    (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℝ).injective)
  ⟨l, fun q => LinearMap.congr_fun hl q⟩

section
variable {R R' : Type} [Field R] [Field R']
theorem map_mul_symplectic_form {m : Type} (f : R →+ R') (x : Matrix m (power_series_order_ideal g) R) :
    (x * J (Fin g) R).map f = x.map f * J (Fin g) R' := by
  ext i (j | j) <;> simp [Matrix.mul_apply, J, Matrix.one_apply]
theorem map_symplectic_mul {m : Type} (f : R →+ R') (x : Matrix (power_series_order_ideal g) m R) :
    (J (Fin g) R * x).map f = J (Fin g) R' * x.map f := by
  ext (i | i) j <;> simp [Matrix.mul_apply, J, Matrix.one_apply]
theorem finite_span_of_bounded_images (f : R →+ R') {a : upper_half_plane_relation g R} (h : PlaceSpecialization a) : PlaceSpecialization (a.map f) := by
  have h1 := congrArg (fun x : upper_half_plane_relation g R => x.map f) (show aᵀ * J (Fin g) R + J (Fin g) R * a = 0 from h)
  simp only [Matrix.map_add _ (map_add f), map_mul_symplectic_form, map_symplectic_mul, Matrix.map_zero _ (map_zero f)] at h1
  exact h1
theorem map_block_construction_1 (f : R →+ R') (c : R) (a : upper_half_plane_relation g R) (v : is_projective_tensor_power g r R) (S : IteratedIdealBounds r R) :
    (bounded_aeval_of_common_denominator c a v S).map f = bounded_aeval_of_common_denominator (f c) (a.map f) (v.map f) (S.map f) := by
  have h := map_mul_symplectic_form f vᵀ
  ext i j
  obtain ⟨i, rfl⟩ := (spe_100 g r).surjective i
  obtain ⟨j, rfl⟩ := (spe_100 g r).surjective j
  simp only [bounded_aeval_of_common_denominator, eval_sum_elim_eq_algebra_map_mul, map_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, ← transpose_map, ← h]
  rcases i with i | i | i <;> rcases j with j | j | j <;> simp [Matrix.one_apply, apply_ite f]
def matrix_subspace_2 (g : ℕ) (R : Type) [Field R] : Submodule R (upper_half_plane_relation g R) where
  carrier := {a | PlaceSpecialization a}
  zero_mem' := by simp [PlaceSpecialization]
  add_mem' := fun {x y} (hx : PlaceSpecialization x) (hy : PlaceSpecialization y) => by
    change PlaceSpecialization _
    unfold PlaceSpecialization at *
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, add_add_add_comm, hx, hy, add_zero]
  smul_mem' := fun a x (hx : PlaceSpecialization x) => by
    change PlaceSpecialization _
    unfold PlaceSpecialization at *
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hx, smul_zero]
theorem zero_family_of_tendsto_at_top : PlaceSpecialization (0 : upper_half_plane_relation g R) := (matrix_subspace_2 g R).zero_mem
theorem pairing_mul_skew {a : upper_half_plane_relation g R} (h : PlaceSpecialization a) (x y : is_projective_tensor_power g r R) : bilinear_operation_bound (a * x) y = -bilinear_operation_bound x (a * y) := by
  have h1 : aᵀ * J (Fin g) R = -(J (Fin g) R * a) := eq_neg_of_add_eq_zero_left h
  simp only [bilinear_operation_bound, transpose_mul, Matrix.mul_assoc _ aᵀ, h1, Matrix.mul_neg, Matrix.neg_mul]
  simp only [Matrix.mul_assoc]
  abel
theorem pairing_eq_zero_of_orthogonal (x : is_projective_tensor_power g r R) : bilinear_operation_bound x 0 = 0 := (tensor_power_pairing R x).map_zero
theorem tensor_pairing_zero_left (x : is_projective_tensor_power g r R) : bilinear_operation_bound 0 x = 0 := (tensor_power_pairing R).map_zero₂ x
theorem denominator_at_zero : bounded_aeval_of_common_denominator (0 : R) (0 : upper_half_plane_relation g R) (0 : is_projective_tensor_power g r R) 0 = 0 := by simp [bounded_aeval_of_common_denominator, eval_sum_elim_eq_algebra_map_mul]
def assemble_block_linear_map (m1 : block_coordinate_linearity_and_recovery) (R : Type) [Field R] : (R × upper_half_plane_relation g R × is_projective_tensor_power g r R × IteratedIdealBounds r R) →ₗ[R] upper_half_plane_relation (g + r) R where
  toFun p := bounded_aeval_of_common_denominator p.1 p.2.1 p.2.2.1 p.2.2.2
  map_add' p q := by
    simpa using ((m1 g r).1 R p.1 q.1 1 p.2.1 q.2.1 p.2.2.1 q.2.2.1 p.2.2.2 q.2.2.2).1.symm
  map_smul' t p := by simpa [denominator_at_zero] using ((m1 g r).1 R 0 p.1 t 0 p.2.1 0 p.2.2.1 0 p.2.2.2).1.symm
variable (m1 : block_coordinate_linearity_and_recovery) (c c' : R) (a a' : upper_half_plane_relation g R) (v v' : is_projective_tensor_power g r R) (S S' : IteratedIdealBounds r R)
include m1
theorem block_matrix_add : bounded_aeval_of_common_denominator c a v S + bounded_aeval_of_common_denominator c' a' v' S' = bounded_aeval_of_common_denominator (c + c') (a + a') (v + v') (S + S') :=
  ((assemble_block_linear_map m1 R).map_add (c, a, v, S) (c', a', v', S')).symm
theorem has_complexity_bound_subring : bounded_aeval_of_common_denominator c a v S - bounded_aeval_of_common_denominator c' a' v' S' = bounded_aeval_of_common_denominator (c - c') (a - a') (v - v') (S - S') :=
  ((assemble_block_linear_map m1 R).map_sub (c, a, v, S) (c', a', v', S')).symm
theorem smul_bounded_aeval (t : R) : t • bounded_aeval_of_common_denominator c a v S = bounded_aeval_of_common_denominator (t * c) (t • a) (t • v) (t • S) :=
  ((assemble_block_linear_map m1 R).map_smul t (c, a, v, S)).symm
theorem recover_common_denominator_parameter : algebraic_descent_of_valuation_tests (bounded_aeval_of_common_denominator c a v S) = a := ((m1 g r).1 R c c c a a v v S S).2.2.1
theorem transpose_bilinear_operation : (bilinear_operation_bound v v').IsSymm := ((m1 g r).1 R 0 0 0 0 0 v v' 0 0).2.2.2.1
variable {c c' a a' v v' S S'}
theorem parameters_eq_of_evaluation_eq (h : bounded_aeval_of_common_denominator c a v S = bounded_aeval_of_common_denominator c' a' v' S') : a = a' ∧ v = v' ∧ S = S' :=
  (((m1 g r).1 R c c' c a a' v v' S S').2.1.1 h).2
theorem block_matrix_commutator (h : PlaceSpecialization a) (h' : PlaceSpecialization a') : bounded_aeval_of_common_denominator c a v S * bounded_aeval_of_common_denominator c' a' v' S' - bounded_aeval_of_common_denominator c' a' v' S' * bounded_aeval_of_common_denominator c a v S =
    bounded_aeval_of_common_denominator 0 (a * a' - a' * a) (a * v' - a' * v + c' • v - c • v') (bilinear_operation_bound v v' + (2 * c') • S - (2 * c) • S') :=
  ((m1 g r).1 R c c' c a a' v v' S S').2.2.2.2 h h'
theorem specialization_bracket (h : PlaceSpecialization a) (h' : PlaceSpecialization a') : bounded_aeval_of_common_denominator 0 a v S * bounded_aeval_of_common_denominator 0 a' v' S' - bounded_aeval_of_common_denominator 0 a' v' S' * bounded_aeval_of_common_denominator 0 a v S =
    bounded_aeval_of_common_denominator 0 (a * a' - a' * a) (a * v' - a' * v) (bilinear_operation_bound v v') := by
  rw [block_matrix_commutator m1 h h']; simp
end

theorem complexify_block_matrix_2 (c : ℚ) (a : upper_half_plane_relation g ℚ) (v : is_projective_tensor_power g r ℚ) (S : IteratedIdealBounds r ℚ) :
    is_admissible_matrix.toC (bounded_aeval_of_common_denominator c a v S) = bounded_aeval_of_common_denominator (c : ℂ) (is_admissible_matrix.toC a) (v.map Rat.cast) (S.map Rat.cast) :=
  map_block_construction_1 (Rat.castHom ℂ).toAddMonoidHom c a v S
theorem place_specialization_complexification {a : upper_half_plane_relation g ℚ} (h : PlaceSpecialization a) : PlaceSpecialization (is_admissible_matrix.toC a) := finite_span_of_bounded_images (Rat.castHom ℂ).toAddMonoidHom h
theorem linear_map_mem_of_span {𝔩 : Lie g} (W : Submodule ℂ (upper_half_plane_relation g ℂ)) (h : ∀ A ∈ 𝔩, is_admissible_matrix.toC A ∈ W) : is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔩 ≤ W :=
  extended_matrix_subspace_le (U := 𝔩.toSubmodule) W h
theorem complexification_mem_span {𝔩 : Lie g} {A : upper_half_plane_relation g ℚ} (h : A ∈ 𝔩) : is_admissible_matrix.toC A ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔩 := Submodule.subset_span ⟨A, h, rfl⟩
theorem mul_vec_mem_of_span {𝔩 : Lie g} {Y : upper_half_plane_relation g ℂ} (h : Y ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔩) (l : ℂ →ₗ[ℚ] ℚ) : Y.map l ∈ 𝔩 :=
  tensor_map_of_pure_tensor_formula (U := 𝔩.toSubmodule) h l
theorem twisted_power_sum_mem_submodule {𝔩 : Lie g} {Y : upper_half_plane_relation g ℝ} (h : Y ∈ derivation_residue_set 𝔩) : exists_nonzero_twisted_power_sum Y ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔩 := mem_extended_matrix_subspace (U := 𝔩.toSubmodule) h
theorem to_complex_mul (A B : upper_half_plane_relation g ℚ) : is_admissible_matrix.toC (A * B) = is_admissible_matrix.toC A * is_admissible_matrix.toC B := rat_cast_matrix_mul A B
theorem complexify_sub (A B : upper_half_plane_relation g ℚ) : is_admissible_matrix.toC (A - B) = is_admissible_matrix.toC A - is_admissible_matrix.toC B := cast_complex_matrix_sub A B
theorem place_specialization_of_lie_mem {𝔩 : Lie g} (h : SiegelGeometry.upper_half_plane_condition_1 𝔩) {a : upper_half_plane_relation g ℂ} (ha : a ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔩) : PlaceSpecialization a :=
  linear_map_mem_of_span (matrix_subspace_2 g ℂ) (fun A hA => place_specialization_complexification (h A hA)) ha
theorem commutator_mem_scalar_extension {𝔩 : Lie g} {a z : upper_half_plane_relation g ℂ} (ha : a ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔩) (hz : z ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔩) : a * z - z * a ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔩 := by
  refine linear_map_mem_of_span ((is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔩).comap (LinearMap.mulRight ℂ z - LinearMap.mulLeft ℂ z)) (fun A hA => ?_) ha
  refine linear_map_mem_of_span ((is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔩).comap (LinearMap.mulLeft ℂ (is_admissible_matrix.toC A) - LinearMap.mulRight ℂ (is_admissible_matrix.toC A)))
    (fun B hB => ?_) hz
  change is_admissible_matrix.toC A * is_admissible_matrix.toC B - is_admissible_matrix.toC B * is_admissible_matrix.toC A ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔩
  rw [← to_complex_mul, ← to_complex_mul, ← complexify_sub]
  exact complexification_mem_span (𝔩.lie_mem hA hB)
def exists_common_valuation_denominator {n K : Type} [Field K] [Fintype n] [DecidableEq n] (z : Matrix n n K) : Submodule K (Matrix n n K) :=
  LinearMap.ker (LinearMap.mulLeft K z - LinearMap.mulRight K z)
theorem mem_matrix_centralizer_iff {n K : Type} [Field K] [Fintype n] [DecidableEq n] {z a : Matrix n n K} :
    a ∈ exists_common_valuation_denominator z ↔ z * a = a * z := LinearMap.mem_ker.trans sub_eq_zero

theorem place_specialization_of_symmetric_matrix {τ : WittCoordinateLift g} (h : τ.IsSymm) : PlaceSpecialization (exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system τ)) := by
  refine finite_span_of_bounded_images ofRealHom.toAddMonoidHom (a := complex_of_rooted_direction_system τ) ?_
  have h1 : (τ.map re)ᵀ = τ.map re := (h.map re).eq
  have h2 : (τ.map im)ᵀ = τ.map im := (h.map im).eq
  have h3 : (τ.map im + τ.map re * (τ.map im)⁻¹ * τ.map re)ᵀ = τ.map im + τ.map re * (τ.map im)⁻¹ * τ.map re := by
    simp only [transpose_add, transpose_mul, transpose_nonsing_inv, h1, h2, Matrix.mul_assoc]
  rw [PlaceSpecialization, complex_of_rooted_direction_system, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add]
  generalize τ.map im + τ.map re * (τ.map im)⁻¹ * τ.map re = Z at h3 ⊢
  simp [transpose_nonsing_inv, h1, h2, h3]

theorem derivation_mul_period_eq_zero {G : ℕ} (T : WittCoordinateLift G) : derivation_to_triples T * stacked_period_matrix T = 0 := by simp [derivation_to_triples, stacked_period_matrix, fromCols_mul_fromRows]
theorem mem_eval_image_iff {T : WittCoordinateLift (g + r)} (h : (exists_homogeneous_of_bounded_polynomial T).det ≠ 0) (y : upper_half_plane_relation (g + r) ℂ) :
    ev T y = 0 ↔ (transfer_invariant_valuation_predicate T - I • 1) * y * (transfer_invariant_valuation_predicate T + I • 1) = 0 := by
  have u : IsUnit (exists_homogeneous_of_bounded_polynomial T).det := isUnit_iff_ne_zero.2 h
  have f1 := Matrix.mul_nonsing_inv _ u
  have f2 := Matrix.nonsing_inv_mul _ u
  have hR : ∀ k : WittCoordinateLift (g + r), exists_homogeneous_of_bounded_polynomial T * fromRows k (0 : WittCoordinateLift (g + r)) = stacked_period_matrix T * k := fun k => by
    rw [exists_homogeneous_of_bounded_polynomial, fromCols_mul_fromRows, Matrix.mul_zero, add_zero]
  have e : ∀ (t : ℂ) (a b : WittCoordinateLift (g + r)), (transfer_invariant_valuation_predicate T + t • (1 : upper_half_plane_relation (g + r) ℂ)) * (exists_homogeneous_of_bounded_polynomial T * fromRows a b) =
      exists_homogeneous_of_bounded_polynomial T * fromRows ((I + t) • a) ((-I + t) • b) := fun t a b => by
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, ← Matrix.mul_smul, transfer_invariant_valuation_predicate, Matrix.mul_assoc,
      ← Matrix.mul_assoc (exists_homogeneous_of_bounded_polynomial T)⁻¹, f2, Matrix.one_mul, Matrix.mul_assoc, fromBlocks_mul_fromRows, ← Matrix.mul_add]
    congr 1
    ext (i | i) j <;> simp [add_mul]
  have d : ∀ M : Matrix (power_series_order_ideal (g + r)) (Fin (g + r)) ℂ,
      M = exists_homogeneous_of_bounded_polynomial T * fromRows ((exists_homogeneous_of_bounded_polynomial T)⁻¹ * M).toRows₁ ((exists_homogeneous_of_bounded_polynomial T)⁻¹ * M).toRows₂ := fun M => by
    rw [fromRows_toRows, ← Matrix.mul_assoc, f1, Matrix.one_mul]
  have ite_101 : I + I ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero I_ne_zero
  rw [sub_eq_add_neg, ← neg_smul]
  change derivation_to_triples T * y * stacked_period_matrix T = 0 ↔ _
  constructor
  · intro h0
    have h1 : y * stacked_period_matrix T = stacked_period_matrix T * (y * stacked_period_matrix T).toRows₂ := by
      rw [Matrix.mul_assoc] at h0
      generalize y * stacked_period_matrix T = M at h0 ⊢
      rw [← fromRows_toRows M, derivation_to_triples, fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul, add_neg_eq_zero] at h0
      conv_lhs => rw [← fromRows_toRows M, h0]
      rw [stacked_period_matrix, fromRows_mul, Matrix.one_mul]
    have h2 : (transfer_invariant_valuation_predicate T + -I • (1 : upper_half_plane_relation (g + r) ℂ)) * (y * stacked_period_matrix T) = 0 := by
      rw [h1, ← hR, e, add_neg_cancel, zero_smul, smul_zero, fromRows_zero, Matrix.mul_zero]
    have h3 : ∀ M : Matrix (power_series_order_ideal (g + r)) (Fin (g + r)) ℂ, 
        (transfer_invariant_valuation_predicate T + -I • (1 : upper_half_plane_relation (g + r) ℂ)) * y * (transfer_invariant_valuation_predicate T + I • (1 : upper_half_plane_relation (g + r) ℂ)) * M = 0 := fun M => by
      rw [Matrix.mul_assoc, d M, e, neg_add_cancel, zero_smul, hR, ← Matrix.mul_assoc, Matrix.mul_assoc _ y, h2,
        Matrix.zero_mul]
    generalize (transfer_invariant_valuation_predicate T + -I • 1) * y * (transfer_invariant_valuation_predicate T + I • 1) = X at h3 ⊢
    rw [← Matrix.mul_one X, ← fromCols_toCols (1 : upper_half_plane_relation (g + r) ℂ), mul_fromCols, h3, h3, fromCols_zero]
  · intro h0
    have h1 := congrArg (fun X : upper_half_plane_relation (g + r) ℂ => X * (exists_homogeneous_of_bounded_polynomial T * fromRows (1 : WittCoordinateLift (g + r)) (0 : WittCoordinateLift (g + r)))) h0
    simp only [Matrix.mul_assoc, e, smul_zero, Matrix.zero_mul] at h1
    rw [hR, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_smul, smul_eq_zero_iff_right ite_101,
      d (y * stacked_period_matrix T), e] at h1
    have h2 := congrArg (fun X : Matrix (power_series_order_ideal (g + r)) (Fin (g + r)) ℂ => (exists_homogeneous_of_bounded_polynomial T)⁻¹ * X) h1
    simp only [← Matrix.mul_assoc (exists_homogeneous_of_bounded_polynomial T)⁻¹ (exists_homogeneous_of_bounded_polynomial T), f2, Matrix.one_mul, Matrix.mul_zero] at h2
    rw [← fromRows_zero, fromRows_ext_iff, ← neg_add, smul_eq_zero_iff_right (neg_ne_zero.2 ite_101)] at h2
    rw [Matrix.mul_assoc, d (y * stacked_period_matrix T), h2.2, hR, ← Matrix.mul_assoc, derivation_mul_period_eq_zero, Matrix.zero_mul]
theorem complex_structure_sq_eq_neg_one {T : WittCoordinateLift (g + r)} (h : (exists_homogeneous_of_bounded_polynomial T).det ≠ 0) : (transfer_invariant_valuation_predicate T - I • 1) * (transfer_invariant_valuation_predicate T + I • 1) = 0 := by
  have h1 := (mem_eval_image_iff h 1).1 (by rw [ev, Matrix.mul_one]; exact derivation_mul_period_eq_zero T)
  rwa [Matrix.mul_one] at h1

end is_admissible_matrix.holds_for_admissible_forms.intermediate_field_property_2
