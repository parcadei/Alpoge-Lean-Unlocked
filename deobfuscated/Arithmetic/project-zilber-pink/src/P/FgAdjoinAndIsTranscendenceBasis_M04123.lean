import P.FiniteVariableFamily_M16108
import P.OneMatrixAction_M00471
import P.ExistsSectionDerivativeMatrix_M65118
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.G
open Matrix Complex SiegelGeometry Filter Topology
open SiegelGeometry.holds_for_admissible_forms (integral_matrix_over_ring period_relation_action)
open SiegelGeometry.weighted_degree_sequence_condition (has_normalized_inverse_data Isr_100 Inv_100 germ_derivation_polynomial is_term_add etale_solution_span_pow real_span_of_lattice DomainScaleBound conjugate_germ_representation aeval_preserves_congruence IsFractionFieldImage GeneratedSublattice)
open SiegelGeometry.weighted_degree_sequence_condition.G hiding bounded_doubled_coordinates exists_quartic_duplication_matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section span
variable {K : Type} [Field K] [CharZero K] [Algebra ℚ K] {m n k : Type}
abbrev arithmetic_analytic_parametrization_base_change (K : Type) [Field K] (A : Matrix m n ℚ) : Matrix m n K := A.map (Rat.cast : ℚ → K)
omit [CharZero K] in
theorem subadditive_iteration_bound (l : K →ₗ[ℚ] ℚ) (q : ℚ) (y : K) : l ((q : K) * y) = q * l y := by
  rw [← eq_ratCast (algebraMap ℚ K) q, ← Algebra.smul_def, map_smul, smul_eq_mul]
omit [CharZero K] in
theorem map_base_change_mul [Fintype n] (l : K →ₗ[ℚ] ℚ) (A : Matrix m n ℚ) (Y : Matrix n k K) : (arithmetic_analytic_parametrization_base_change K A * Y).map l = A * Y.map l := by
  ext i j; simp only [map_apply, Matrix.mul_apply, map_sum, subadditive_iteration_bound]
omit [CharZero K] in
theorem map_mul_base_change [Fintype n] (l : K →ₗ[ℚ] ℚ) (Y : Matrix m n K) (A : Matrix n k ℚ) : (Y * arithmetic_analytic_parametrization_base_change K A).map l = Y.map l * A := by
  ext i j; simp only [map_apply, Matrix.mul_apply, map_sum, mul_comm (Y _ _), subadditive_iteration_bound, mul_comm (A _ _)]
omit [CharZero K] in
theorem map_sub_linear (l : K →ₗ[ℚ] ℚ) (Y Z : Matrix m n K) : (Y - Z).map l = Y.map l - Z.map l := by ext; simp
omit [CharZero K] in
theorem matrix_map_linear_add (l : K →ₗ[ℚ] ℚ) (Y Z : Matrix m n K) : (Y + Z).map l = Y.map l + Z.map l := by ext; simp
omit [CharZero K] in
theorem map_smul_base_change (l : K →ₗ[ℚ] ℚ) (c : K) (A : Matrix m n ℚ) : (c • arithmetic_analytic_parametrization_base_change K A).map l = l c • A := by
  ext i j; simp only [map_apply, Matrix.smul_apply, smul_eq_mul, mul_comm c, subadditive_iteration_bound, mul_comm (l c)]
omit [Algebra ℚ K] in
theorem matrix_condition_base_change_mul [Fintype n] (A : Matrix m n ℚ) (B : Matrix n k ℚ) : arithmetic_analytic_parametrization_base_change K (A * B) = arithmetic_analytic_parametrization_base_change K A * arithmetic_analytic_parametrization_base_change K B :=
  Matrix.map_mul (f := Rat.castHom K)
omit [Algebra ℚ K] in
theorem matrix_base_change_sub (A B : Matrix m n ℚ) : arithmetic_analytic_parametrization_base_change K (A - B) = arithmetic_analytic_parametrization_base_change K A - arithmetic_analytic_parametrization_base_change K B := by ext; simp
omit [Algebra ℚ K] in
theorem matrix_base_change_add (A B : Matrix m n ℚ) : arithmetic_analytic_parametrization_base_change K (A + B) = arithmetic_analytic_parametrization_base_change K A + arithmetic_analytic_parametrization_base_change K B := by ext; simp
omit [Algebra ℚ K] in
theorem matrix_base_change_smul (c : ℚ) (A : Matrix m n ℚ) : arithmetic_analytic_parametrization_base_change K (c • A) = (c : K) • arithmetic_analytic_parametrization_base_change K A := by ext; simp
omit [Algebra ℚ K] in
theorem matrix_base_change_injective {A B : Matrix m n ℚ} (h : arithmetic_analytic_parametrization_base_change K A = arithmetic_analytic_parametrization_base_change K B) : A = B := by
  ext i j; exact Rat.cast_injective (α := K) (congrFun (congrFun h i) j)
omit [CharZero K] [Algebra ℚ K] in
theorem matrix_base_change_zero : arithmetic_analytic_parametrization_base_change K (0 : Matrix m n ℚ) = 0 := by ext; simp
omit [CharZero K] [Algebra ℚ K] in
theorem matrix_base_change_one [DecidableEq n] : arithmetic_analytic_parametrization_base_change K (1 : Matrix n n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
omit [CharZero K] [Algebra ℚ K] in
theorem base_change_symplectic_form (G : ℕ) : arithmetic_analytic_parametrization_base_change K (J (Fin G) ℚ) = J (Fin G) K := by
  ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite (Rat.cast : ℚ → K)]
omit [CharZero K] [Algebra ℚ K] in
theorem integral_matrix_base_change {G : ℕ} (γ : GermExpressionBound G) : arithmetic_analytic_parametrization_base_change K (integral_matrix_over_ring ℚ γ) = integral_matrix_over_ring K γ := by ext; simp [integral_matrix_over_ring]
omit [CharZero K] [Algebra ℚ K] in
theorem map_mem_matrix_span {U : Submodule ℚ (Matrix m n ℚ)} {A : Matrix m n ℚ} (h : A ∈ U) : arithmetic_analytic_parametrization_base_change K A ∈ extend_matrix_subspace K U :=
  Submodule.subset_span ⟨A, h, rfl⟩
omit [CharZero K] [Algebra ℚ K] in
theorem map_scalar_extension_mem {W : Type} [AddCommGroup W] [Module K W] {U : Submodule ℚ (Matrix m n ℚ)} (f : Matrix m n K →ₗ[K] W)
    (V : Submodule K W) (h : ∀ A ∈ U, f (arithmetic_analytic_parametrization_base_change K A) ∈ V) : ∀ Y ∈ extend_matrix_subspace K U, f Y ∈ V := fun _ hy =>
  (Submodule.span_le (p := V.comap f)).2 (by rintro _ ⟨z, hz, rfl⟩; exact h z hz) hy
omit [CharZero K] in
theorem mem_complex_span_iff_forall_linear_map [Fintype m] [Fintype n] {U : Submodule ℚ (Matrix m n ℚ)} {Y : Matrix m n K} :
    Y ∈ extend_matrix_subspace K U ↔ ∀ l : K →ₗ[ℚ] ℚ, Y.map l ∈ U := by
  classical
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      intro l
      have := map_smul_base_change l 1 A
      rw [one_smul] at this
      exact this ▸ U.smul_mem _ hA
    | zero => intro l; rw [Matrix.map_zero _ (map_zero l)]; exact zero_mem _
    | add x y _ _ hx hy => intro l; rw [matrix_map_linear_add]; exact add_mem (hx l) (hy l)
    | smul a x _ hx => exact fun l => hx (l ∘ₗ LinearMap.mulLeft ℚ a)
  · let b := Module.Basis.ofVectorSpace ℚ K
    have e : Y = ∑ i ∈ Finset.univ.biUnion fun p : m × n => (b.repr (Y p.1 p.2)).support,
        b i • arithmetic_analytic_parametrization_base_change K (Y.map (b.coord i)) := by
      ext a c
      conv_lhs => rw [← b.linearCombination_repr (Y a c), Finsupp.linearCombination_apply,
        Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem
          (fun p : m × n => (b.repr (Y p.1 p.2)).support) (Finset.mem_univ (a, c))) _ (by simp)]
      rw [Matrix.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, eq_ratCast, mul_comm]; rfl
    rw [e]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (map_mem_matrix_span (h _))
theorem exists_linear_functional_map_one (K : Type) [Field K] [Algebra ℚ K] : ∃ l : K →ₗ[ℚ] ℚ, l 1 = 1 := by
  obtain ⟨l, hl⟩ := (Algebra.linearMap ℚ K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap ℚ K).injective)
  exact ⟨l, by simpa using LinearMap.congr_fun hl 1⟩
omit [CharZero K] in
theorem mem_of_matrix_base_change_mem [Fintype m] [Fintype n] {U : Submodule ℚ (Matrix m n ℚ)} {A : Matrix m n ℚ} (h : arithmetic_analytic_parametrization_base_change K A ∈ extend_matrix_subspace K U) :
    A ∈ U := by
  obtain ⟨l, hl⟩ := exists_linear_functional_map_one K
  have e := map_smul_base_change l 1 A
  rw [one_smul, hl, one_smul] at e
  exact e ▸ mem_complex_span_iff_forall_linear_map.1 h l
omit [Algebra ℚ K] in
theorem commutator_mem_extension [Fintype n] [DecidableEq n] {U V W : Submodule ℚ (Matrix n n ℚ)}
    (h : ∀ A ∈ U, ∀ B ∈ V, A * B - B * A ∈ W) : ∀ Y ∈ extend_matrix_subspace K U, ∀ Z ∈ extend_matrix_subspace K V, Y * Z - Z * Y ∈ extend_matrix_subspace K W := fun Y hY Z int_109 =>
  map_scalar_extension_mem (LinearMap.mulRight K Z - LinearMap.mulLeft K Z) _ (fun A hA =>
    map_scalar_extension_mem (LinearMap.mulLeft K (arithmetic_analytic_parametrization_base_change K A) - LinearMap.mulRight K (arithmetic_analytic_parametrization_base_change K A)) _ (fun B hB => by
      have := map_mem_matrix_span (K := K) (h A hA B hB)
      rwa [matrix_base_change_sub, matrix_condition_base_change_mul, matrix_condition_base_change_mul] at this) Z int_109) Y hY
omit [CharZero K] in
theorem map_period_relation_action {G : ℕ} (l : K →ₗ[ℚ] ℚ) (γ : GermExpressionBound G) (Y : upper_half_plane_relation G K) : (period_relation_action K γ Y).map l = period_relation_action ℚ γ (Y.map l) := by
  rw [period_relation_action, ← integral_matrix_base_change (K := K) γ, ← integral_matrix_base_change (K := K) γ⁻¹, map_mul_base_change, map_base_change_mul]; rfl
omit [Algebra ℚ K] in
theorem base_change_period_action {G : ℕ} (γ : GermExpressionBound G) (A : upper_half_plane_relation G ℚ) : arithmetic_analytic_parametrization_base_change K (period_relation_action ℚ γ A) = period_relation_action K γ (arithmetic_analytic_parametrization_base_change K A) := by
  rw [period_relation_action, matrix_condition_base_change_mul, matrix_condition_base_change_mul, integral_matrix_base_change, integral_matrix_base_change]; rfl
end span
theorem mem_extended_matrix_subspace {m n : Type} [Fintype m] [Fintype n] {U : Submodule ℚ (Matrix m n ℚ)} {Y : Matrix m n ℝ} :
    exists_nonzero_twisted_power_sum Y ∈ extend_matrix_subspace ℂ U ↔ Y ∈ extend_matrix_subspace ℝ U := by
  simp only [mem_complex_span_iff_forall_linear_map]
  exact ⟨fun h l => h (l ∘ₗ reLm.restrictScalars ℚ), fun h l => h (l ∘ₗ ofRealAm.toLinearMap.restrictScalars ℚ)⟩

def lie_of_predicate {G : ℕ} (P : upper_half_plane_relation G ℚ → Prop) (h0 : P 0) (ha : ∀ a b, P a → P b → P (a + b)) (hs : ∀ (c : ℚ) a, P a → P (c • a))
    (hb : ∀ a b, P a → P b → P (a * b - b * a)) : Lie G where
  carrier := {a | P a}
  zero_mem' := h0
  add_mem' := ha _ _
  smul_mem' := hs
  lie_mem' := hb _ _
theorem ad_mem_of_mem_derivation_residue {G : ℕ} {𝔩 : Lie G} {a b : upper_half_plane_relation G ℚ} (h : a ∈ 𝔩) (k : b ∈ 𝔩) : a * b - b * a ∈ 𝔩 := 𝔩.lie_mem h k
theorem mem_normalizer_iff_commutator {G : ℕ} {𝔩 : Lie G} {a : upper_half_plane_relation G ℚ} : a ∈ 𝔩.normalizer ↔ ∀ b ∈ 𝔩, a * b - b * a ∈ 𝔩 :=
  LieSubalgebra.mem_normalizer_iff _ _
def optional_place_transition {G : ℕ} (A : upper_half_plane_relation G ℚ) (𝔪 : Lie G) : Lie G := lie_of_predicate (fun y => y ∈ 𝔪 ∧ A * y - y * A ∈ 𝔪) (by simp)
  (fun a b h k => ⟨add_mem h.1 k.1, by convert add_mem h.2 k.2 using 1; noncomm_ring⟩)
  (fun c a h => ⟨𝔪.smul_mem c h.1, by convert 𝔪.smul_mem c h.2 using 1; simp [smul_sub]⟩)
  fun a b h k => ⟨ad_mem_of_mem_derivation_residue h.1 k.1, by convert add_mem (ad_mem_of_mem_derivation_residue h.2 k.1) (ad_mem_of_mem_derivation_residue h.1 k.2) using 1; noncomm_ring⟩
theorem mem_extended_matrix_subspace_1 {K : Type} [Field K] [Algebra ℚ K] {G : ℕ} {A : upper_half_plane_relation G ℚ} {𝔪 : Lie G} {Y : upper_half_plane_relation G K}
    (h : Y ∈ extend_matrix_subspace K 𝔪.toSubmodule) (k : arithmetic_analytic_parametrization_base_change K A * Y - Y * arithmetic_analytic_parametrization_base_change K A ∈ extend_matrix_subspace K 𝔪.toSubmodule) : Y ∈ extend_matrix_subspace K (optional_place_transition A 𝔪).toSubmodule :=
  mem_complex_span_iff_forall_linear_map.2 fun l => ⟨mem_complex_span_iff_forall_linear_map.1 h l, by
    have := mem_complex_span_iff_forall_linear_map.1 k l
    rwa [map_sub_linear, map_base_change_mul, map_mul_base_change] at this⟩
section
variable {R : Type} [CommRing R] {G : ℕ}
theorem period_relation_action_add_1 (γ : GermExpressionBound G) (x y : upper_half_plane_relation G R) : period_relation_action R γ (x + y) = period_relation_action R γ x + period_relation_action R γ y := by
  simp only [period_relation_action]; noncomm_ring
theorem period_action_smul (γ : GermExpressionBound G) (c : R) (x : upper_half_plane_relation G R) : period_relation_action R γ (c • x) = c • period_relation_action R γ x := by simp [period_relation_action]
theorem period_action_zero_1 (γ : GermExpressionBound G) : period_relation_action R γ (0 : upper_half_plane_relation G R) = 0 := by simp [period_relation_action]
theorem period_action_bracket (γ : GermExpressionBound G) (x y : upper_half_plane_relation G R) :
    period_relation_action R γ (x * y - y * x) = period_relation_action R γ x * period_relation_action R γ y - period_relation_action R γ y * period_relation_action R γ x := by rw [period_action_sub, period_relation_action_mul_1, period_relation_action_mul_1]
theorem coordinate_neighborhood_add {x y : upper_half_plane_relation G R} (h : PlaceSpecialization x) (k : PlaceSpecialization y) : PlaceSpecialization (x + y) := by
  simp only [PlaceSpecialization, transpose_add] at h k ⊢
  linear_combination (norm := noncomm_ring) h + k
theorem coordinate_neighborhood_smul_mem (c : R) {x : upper_half_plane_relation G R} (h : PlaceSpecialization x) : PlaceSpecialization (c • x) := by
  simp only [PlaceSpecialization, transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add] at h ⊢
  rw [h, smul_zero]
theorem zero_family_of_tendsto_at_top : PlaceSpecialization (0 : upper_half_plane_relation G R) := by simp [PlaceSpecialization]
end
def lie_expression_transform {G : ℕ} {ι : Type} (σ : ι → GermExpressionBound G) (𝔩 : Lie G) : Lie G := lie_of_predicate (fun A => ∀ i, period_relation_action ℚ (σ i) A ∈ 𝔩)
  (fun i => by rw [period_action_zero_1]; exact zero_mem _) (fun a b h k i => by rw [period_relation_action_add_1]; exact add_mem (h i) (k i))
  (fun c a h i => by rw [period_action_smul]; exact 𝔩.smul_mem c (h i)) fun a b h k i => by rw [period_action_bracket]; exact ad_mem_of_mem_derivation_residue (h i) (k i)
theorem level_monodromy_comparison {G : ℕ} {α : GermExpressionBound G} {𝔩 h_arg_6425 : Lie G} (h : ∀ A, A ∈ 𝔩 ↔ period_relation_action ℚ α A ∈ h_arg_6425) : SiegelGeometry.RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension α.1) 𝔩 h_arg_6425 := fun A => by
  rw [h A, show (exists_derivation_over_algebraic_extension α.1)⁻¹ = integral_matrix_over_ring ℚ α⁻¹ from integral_matrix_inv α]; rfl
theorem exists_rational_local_matrix_data {G : ℕ} (α : GermExpressionBound G) (𝔩 : Lie G) : ∃ h_arg_6425, SiegelGeometry.RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension α.1) 𝔩 h_arg_6425 :=
  ⟨lie_expression_transform (fun _ : Unit => α⁻¹) 𝔩, level_monodromy_comparison fun A => ⟨fun h _ => by rwa [period_action_inv], fun h => by
    have := h (); rwa [period_action_inv] at this⟩⟩
theorem period_action_mem_iff {G : ℕ} {α : GermExpressionBound G} {𝔩 h_arg_6425 : Lie G} (h : SiegelGeometry.RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension α.1) 𝔩 h_arg_6425) (Y : upper_half_plane_relation G ℂ) :
    Y ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔩 ↔ period_relation_action ℂ α Y ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral h_arg_6425 :=
  (mem_complex_span_iff_forall_linear_map (U := 𝔩.toSubmodule)).trans (.trans (forall_congr' fun l => by rw [map_period_relation_action]; exact intertwine_conj_iff h _)
    (mem_complex_span_iff_forall_linear_map (U := h_arg_6425.toSubmodule)).symm)

section par
variable (g r) (R : Type) [CommRing R]
def exists_continuous_polynomial_divided_difference (i : Fin (g + r)) : R := Fin.addCases (motive := fun _ => R) (fun _ => 0) (fun _ => 1) i
def eventually_bounded_family_relation_of_mem_adjoin : upper_half_plane_relation (g + r) R := diagonal (Sum.elim (exists_continuous_polynomial_divided_difference g r R) 0)
def pp : upper_half_plane_relation (g + r) R := diagonal (Sum.elim 0 (exists_continuous_polynomial_divided_difference g r R))
theorem comparison_matrix_idempotent (i : Fin (g + r)) : exists_continuous_polynomial_divided_difference g r R i * exists_continuous_polynomial_divided_difference g r R i = exists_continuous_polynomial_divided_difference g r R i := by
  induction i using Fin.addCases <;> simp [exists_continuous_polynomial_divided_difference]
theorem constant_extension_identity : eventually_bounded_family_relation_of_mem_adjoin g r R * eventually_bounded_family_relation_of_mem_adjoin g r R = eventually_bounded_family_relation_of_mem_adjoin g r R := by
  rw [eventually_bounded_family_relation_of_mem_adjoin, diagonal_mul_diagonal]; congr 1; ext (i | i) <;> simp [comparison_matrix_idempotent]
theorem projection_projection_eq_inter : pp g r R * pp g r R = pp g r R := by
  rw [pp, diagonal_mul_diagonal]; congr 1; ext (i | i) <;> simp [comparison_matrix_idempotent]
theorem projection_mul_extension_eq_zero : pp g r R * eventually_bounded_family_relation_of_mem_adjoin g r R = 0 := by
  rw [pp, eventually_bounded_family_relation_of_mem_adjoin, diagonal_mul_diagonal, ← diagonal_zero]; congr 1; ext (i | i) <;> simp
theorem projection_mul_inclusion_eq_zero : eventually_bounded_family_relation_of_mem_adjoin g r R * pp g r R = 0 := by
  rw [pp, eventually_bounded_family_relation_of_mem_adjoin, diagonal_mul_diagonal, ← diagonal_zero]; congr 1; ext (i | i) <;> simp
theorem transpose_adjoined_matrix : (eventually_bounded_family_relation_of_mem_adjoin g r R)ᵀ = eventually_bounded_family_relation_of_mem_adjoin g r R := diagonal_transpose _
theorem transpose_pp : (pp g r R)ᵀ = pp g r R := diagonal_transpose _
theorem symplectic_intertwining : J (Fin (g + r)) R * eventually_bounded_family_relation_of_mem_adjoin g r R = pp g r R * J (Fin (g + r)) R := by
  ext (i | i) (j | j) <;> simp [eventually_bounded_family_relation_of_mem_adjoin, pp, J, one_apply]
  split_ifs with h <;> simp [h]
theorem symplectic_matrix_intertwining : J (Fin (g + r)) R * pp g r R = eventually_bounded_family_relation_of_mem_adjoin g r R * J (Fin (g + r)) R := by
  ext (i | i) (j | j) <;> simp [eventually_bounded_family_relation_of_mem_adjoin, pp, J, one_apply]
  split_ifs with h <;> simp [h]
variable {g r R}
theorem transform_eq_iff_restriction_eq {A : upper_half_plane_relation (g + r) R} {c : R} :
    (∀ j, A *ᵥ low R g j = c • low R g j) ↔ A * eventually_bounded_family_relation_of_mem_adjoin g r R = c • eventually_bounded_family_relation_of_mem_adjoin g r R := by
  refine ⟨fun h => ?_, fun h j => ?_⟩
  · ext a (b | b)
    · induction b using Fin.addCases with
      | left b => by_cases e : a = .inl (Fin.castAdd r b) <;> simp [eventually_bounded_family_relation_of_mem_adjoin, exists_continuous_polynomial_divided_difference, diagonal_apply, e]
      | right b =>
        have := congrFun (h b) a
        by_cases e : a = .inl (Fin.natAdd g b) <;> simpa [eventually_bounded_family_relation_of_mem_adjoin, exists_continuous_polynomial_divided_difference, low, diagonal_apply, e] using this
    · by_cases e : a = .inr b <;> simp [eventually_bounded_family_relation_of_mem_adjoin, diagonal_apply, e]
  · ext a
    have := congrFun (congrFun h a) (.inl (Fin.natAdd g j))
    by_cases e : a = .inl (Fin.natAdd g j) <;> simpa [eventually_bounded_family_relation_of_mem_adjoin, exists_continuous_polynomial_divided_difference, low, diagonal_apply, e] using this
def ArithmeticAnalyticParametrization (c : R) (A : upper_half_plane_relation (g + r) R) : Prop := PlaceSpecialization A ∧ A * eventually_bounded_family_relation_of_mem_adjoin g r R = c • eventually_bounded_family_relation_of_mem_adjoin g r R
theorem ArithmeticAnalyticParametrization.p {c : R} {A : upper_half_plane_relation (g + r) R} (h : ArithmeticAnalyticParametrization c A) : pp g r R * A = -(c • pp g r R) := by
  have h1 := h.1
  have h2 := congrArg transpose h.2
  have h3 := symplectic_matrix_intertwining g r R
  have h4 := J_squared (Fin (g + r)) R
  rw [transpose_mul, transpose_smul, transpose_adjoined_matrix] at h2
  have h5 : J (Fin (g + r)) R * (c • pp g r R) = (c • eventually_bounded_family_relation_of_mem_adjoin g r R) * J (Fin (g + r)) R := by
    rw [mul_smul_comm, smul_mul_assoc, h3]
  unfold PlaceSpecialization at h1
  generalize c • pp g r R = P at *
  generalize c • eventually_bounded_family_relation_of_mem_adjoin g r R = Q at *
  generalize J (Fin (g + r)) R = j at *
  linear_combination (norm := noncomm_ring) h4 * (pp g r R * A + P) - j * h3 * A - j * h5 - j * eventually_bounded_family_relation_of_mem_adjoin g r R * h1 + j * h2 * j
theorem ArithmeticAnalyticParametrization.fg_adjoin_and_is_transcendence_basis {c d : R} {A B : upper_half_plane_relation (g + r) R} (h : ArithmeticAnalyticParametrization c A) (k : ArithmeticAnalyticParametrization d B) : ArithmeticAnalyticParametrization (c - d) (A - B) :=
  ⟨place_specialization_sub h.1 k.1, by rw [sub_mul, h.2, k.2, sub_smul]⟩
theorem ArithmeticAnalyticParametrization.add {c d : R} {A B : upper_half_plane_relation (g + r) R} (h : ArithmeticAnalyticParametrization c A) (k : ArithmeticAnalyticParametrization d B) : ArithmeticAnalyticParametrization (c + d) (A + B) :=
  ⟨coordinate_neighborhood_add h.1 k.1, by rw [add_mul, h.2, k.2, add_smul]⟩
theorem ArithmeticAnalyticParametrization.smul {c : R} {A : upper_half_plane_relation (g + r) R} (h : ArithmeticAnalyticParametrization c A) (d : R) : ArithmeticAnalyticParametrization (d * c) (d • A) :=
  ⟨coordinate_neighborhood_smul_mem d h.1, by rw [smul_mul_assoc, h.2, smul_smul]⟩
theorem ArithmeticAnalyticParametrization.exists_integral_commutator_expansion {c d : R} {A B : upper_half_plane_relation (g + r) R} (h : ArithmeticAnalyticParametrization c A) (k : ArithmeticAnalyticParametrization d B) : ArithmeticAnalyticParametrization 0 (A * B - B * A) :=
  ⟨commutator_mem_chart h.1 k.1, by
    rw [sub_mul, mul_assoc, mul_assoc, h.2, k.2, mul_smul_comm, mul_smul_comm, h.2, k.2, smul_comm, sub_self, zero_smul]⟩
theorem arithmetic_parametrization_zero : ArithmeticAnalyticParametrization (0 : R) (0 : upper_half_plane_relation (g + r) R) := ⟨zero_family_of_tendsto_at_top, by simp⟩
theorem map_projection_matrix {S : Type} [CommRing S] (f : R →+* S) : (eventually_bounded_family_relation_of_mem_adjoin g r R).map f = eventually_bounded_family_relation_of_mem_adjoin g r S := by
  rw [eventually_bounded_family_relation_of_mem_adjoin, diagonal_map (map_zero f)]; congr 1
  ext (i | i)
  · induction i using Fin.addCases <;> simp [exists_continuous_polynomial_divided_difference]
  · simp
theorem map_span_nat_cast_le {S : Type} [CommRing S] (f : R →+* S) : (pp g r R).map f = pp g r S := by
  rw [pp, diagonal_map (map_zero f)]; congr 1
  ext (i | i)
  · simp
  · induction i using Fin.addCases <;> simp [exists_continuous_polynomial_divided_difference]
theorem adjoin_constants_int_eq {γ : GermExpressionBound (g + r)} : laurent_series_compatible γ ↔ γ.1 * eventually_bounded_family_relation_of_mem_adjoin g r ℤ = eventually_bounded_family_relation_of_mem_adjoin g r ℤ := by
  have := transform_eq_iff_restriction_eq (A := γ.1) (c := 1)
  simp only [one_smul] at this
  exact this
theorem mul_adjoined_constants_eq {γ : GermExpressionBound (g + r)} (h : laurent_series_compatible γ) : integral_matrix_over_ring R γ * eventually_bounded_family_relation_of_mem_adjoin g r R = eventually_bounded_family_relation_of_mem_adjoin g r R := by
  have := congrArg (fun M : upper_half_plane_relation (g + r) ℤ => M.map (Int.castRingHom R)) (adjoin_constants_int_eq.1 h)
  simp only [Matrix.map_mul, map_projection_matrix] at this
  exact this
theorem germ_condition_mul {γ δ : GermExpressionBound (g + r)} (h : laurent_series_compatible γ) (k : laurent_series_compatible δ) : laurent_series_compatible (γ * δ) :=
  adjoin_constants_int_eq.2 (by rw [Submonoid.coe_mul, mul_assoc, adjoin_constants_int_eq.1 k, adjoin_constants_int_eq.1 h])
theorem admissible_inv {γ : GermExpressionBound (g + r)} (h : laurent_series_compatible γ) : laurent_series_compatible γ⁻¹ :=
  adjoin_constants_int_eq.2 (by linear_combination (norm := noncomm_ring) inv_val_mul_val_1 γ * eventually_bounded_family_relation_of_mem_adjoin g r ℤ - (γ⁻¹).1 * adjoin_constants_int_eq.1 h)
theorem laurent_series_compatible_one : laurent_series_compatible (1 : GermExpressionBound (g + r)) := adjoin_constants_int_eq.2 (one_mul _)
theorem projection_mul_integral_matrix {γ : GermExpressionBound (g + r)} (h : laurent_series_compatible γ) : pp g r R * integral_matrix_over_ring R γ = pp g r R := by
  have h1 := integral_matrix_preserves_symplectic_form_1 (R := R) γ
  have h2 := congrArg transpose (mul_adjoined_constants_eq (R := R) h)
  have h3 := symplectic_matrix_intertwining g r R
  have h4 := J_squared (Fin (g + r)) R
  rw [transpose_mul, transpose_adjoined_matrix] at h2
  generalize J (Fin (g + r)) R = j at *
  generalize integral_matrix_over_ring R γ = a at *
  linear_combination (norm := noncomm_ring) h4 * (pp g r R * a - pp g r R) - j * h3 * (a - 1) - j * eventually_bounded_family_relation_of_mem_adjoin g r R * h1
    + j * h2 * j * a
theorem ArithmeticAnalyticParametrization.period_map_absolute_value_bound {c : R} {A : upper_half_plane_relation (g + r) R} (h : ArithmeticAnalyticParametrization c A) {γ : GermExpressionBound (g + r)} (k : laurent_series_compatible γ) : ArithmeticAnalyticParametrization c (period_relation_action R γ A) :=
  ⟨place_specialization_action _ _ h.1, by rw [period_relation_action, mul_assoc, mul_adjoined_constants_eq (admissible_inv k), mul_assoc, h.2, mul_smul_comm, mul_adjoined_constants_eq k]⟩
theorem valuation_descent_sub (A B : upper_half_plane_relation (g + r) R) : algebraic_descent_of_valuation_tests (A - B) = algebraic_descent_of_valuation_tests A - algebraic_descent_of_valuation_tests B := rfl
theorem descent_add (A B : upper_half_plane_relation (g + r) R) : algebraic_descent_of_valuation_tests (A + B) = algebraic_descent_of_valuation_tests A + algebraic_descent_of_valuation_tests B := rfl
theorem descent_smul (c : R) (A : upper_half_plane_relation (g + r) R) : algebraic_descent_of_valuation_tests (c • A) = c • algebraic_descent_of_valuation_tests A := rfl
theorem descent_one_1 : algebraic_descent_of_valuation_tests (1 : upper_half_plane_relation (g + r) R) = 1 :=
  submatrix_one _ (Function.Injective.sumMap (Fin.castAdd_injective _ _) (Fin.castAdd_injective _ _))
theorem algebraic_descent_mul {A B X Y : upper_half_plane_relation (g + r) R} (h : A * eventually_bounded_family_relation_of_mem_adjoin g r R = eventually_bounded_family_relation_of_mem_adjoin g r R * X) (k : pp g r R * B = Y * pp g r R) :
    algebraic_descent_of_valuation_tests (A * B) = algebraic_descent_of_valuation_tests A * algebraic_descent_of_valuation_tests B := by
  ext a b
  have h1 : ∀ j, A (Sum.map (Fin.castAdd r) (Fin.castAdd r) a) (.inl (Fin.natAdd g j)) = 0 := fun j => by
    have := congrFun (congrFun h (Sum.map (Fin.castAdd r) (Fin.castAdd r) a)) (.inl (Fin.natAdd g j))
    rcases a with a | a <;> simpa [eventually_bounded_family_relation_of_mem_adjoin, exists_continuous_polynomial_divided_difference] using this
  have h2 : ∀ j, B (.inr (Fin.natAdd g j)) (Sum.map (Fin.castAdd r) (Fin.castAdd r) b) = 0 := fun j => by
    have := congrFun (congrFun k (.inr (Fin.natAdd g j))) (Sum.map (Fin.castAdd r) (Fin.castAdd r) b)
    rcases b with b | b <;> simpa [pp, exists_continuous_polynomial_divided_difference] using this
  simp [algebraic_descent_of_valuation_tests, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_add, h1, h2]
theorem descent_mul_1 {c d : R} {A B : upper_half_plane_relation (g + r) R} (h : ArithmeticAnalyticParametrization c A) (k : ArithmeticAnalyticParametrization d B) : algebraic_descent_of_valuation_tests (A * B) = algebraic_descent_of_valuation_tests A * algebraic_descent_of_valuation_tests B :=
  algebraic_descent_mul (X := c • 1) (Y := -(d • 1)) (by simp [h.2]) (by simp [k.p])
theorem projector_commutator_eq {c : R} {A : upper_half_plane_relation (g + r) R} (h : ArithmeticAnalyticParametrization c A) (k : algebraic_descent_of_valuation_tests A = 0) :
    A = A * pp g r R + eventually_bounded_family_relation_of_mem_adjoin g r R * A - eventually_bounded_family_relation_of_mem_adjoin g r R * A * pp g r R := by
  have e : (1 - pp g r R - eventually_bounded_family_relation_of_mem_adjoin g r R) * A * (1 - pp g r R - eventually_bounded_family_relation_of_mem_adjoin g r R) = 0 := by
    rw [pp, eventually_bounded_family_relation_of_mem_adjoin, ← diagonal_one, diagonal_sub, diagonal_sub]
    ext (a | a) (b | b) <;> induction a using Fin.addCases <;> induction b using Fin.addCases <;> simp [exists_continuous_polynomial_divided_difference]
    exacts [congrFun (congrFun k (.inl _)) (.inl _), congrFun (congrFun k (.inl _)) (.inr _),
      congrFun (congrFun k (.inr _)) (.inl _), congrFun (congrFun k (.inr _)) (.inr _)]
  have a1 : eventually_bounded_family_relation_of_mem_adjoin g r R * (A * eventually_bounded_family_relation_of_mem_adjoin g r R) = A * eventually_bounded_family_relation_of_mem_adjoin g r R := by rw [h.2, mul_smul_comm, constant_extension_identity]
  have a2 : pp g r R * (A * eventually_bounded_family_relation_of_mem_adjoin g r R) = 0 := by rw [h.2, mul_smul_comm, projection_mul_extension_eq_zero, smul_zero]
  have a3 : pp g r R * A * pp g r R = pp g r R * A := by rw [h.p, neg_mul, smul_mul_assoc, projection_projection_eq_inter]
  linear_combination (norm := noncomm_ring) e - a1 - a2 - a3
theorem descent_period_relation_action {c : R} {A : upper_half_plane_relation (g + r) R} (h : ArithmeticAnalyticParametrization c A) {γ : GermExpressionBound (g + r)} (k : laurent_series_compatible γ) {γ₀ : GermExpressionBound g} (e : γ₀.1 = algebraic_descent_of_valuation_tests γ.1) :
    algebraic_descent_of_valuation_tests (period_relation_action R γ A) = period_relation_action R γ₀ (algebraic_descent_of_valuation_tests A) := by
  have e1 : integral_matrix_over_ring R γ₀ = algebraic_descent_of_valuation_tests (integral_matrix_over_ring R γ) := by rw [integral_matrix_over_ring, e]; rfl
  have h1 : algebraic_descent_of_valuation_tests (period_relation_action R γ A * integral_matrix_over_ring R γ) = algebraic_descent_of_valuation_tests (period_relation_action R γ A) * integral_matrix_over_ring R γ₀ :=
    e1 ▸ algebraic_descent_mul (X := c • 1) (Y := 1) (by simp [(h.period_map_absolute_value_bound k).2]) (by simp [projection_mul_integral_matrix k])
  have h2 : algebraic_descent_of_valuation_tests (integral_matrix_over_ring R γ * A) = integral_matrix_over_ring R γ₀ * algebraic_descent_of_valuation_tests A :=
    e1 ▸ algebraic_descent_mul (X := 1) (Y := -(c • 1)) (by simp [mul_adjoined_constants_eq k]) (by simp [h.p])
  have h3 : period_relation_action R γ A * integral_matrix_over_ring R γ = integral_matrix_over_ring R γ * A := by rw [period_relation_action, mul_assoc, integral_matrix_inv_mul, mul_one]
  rw [h3, h2] at h1
  generalize algebraic_descent_of_valuation_tests (period_relation_action R γ A) = X at *
  rw [period_relation_action, h1, mul_assoc, integral_matrix_mul_inv, mul_one]
end par
theorem theta_elimination_iff {A : upper_half_plane_relation (g + r) ℚ} : rational_block_condition A ↔ ∃ c, ArithmeticAnalyticParametrization c A := by simp only [rational_block_condition, ArithmeticAnalyticParametrization, transform_eq_iff_restriction_eq, exists_and_left]

end is_admissible_matrix.galois_equivariant_correspondence_growth.G
