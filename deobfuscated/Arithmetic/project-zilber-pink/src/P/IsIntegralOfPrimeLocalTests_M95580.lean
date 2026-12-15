import P.DifferentialGeneratingSystem_M53067
import P.IsolateWeightComponent_M18827
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.G
open Matrix Complex SiegelGeometry Filter Topology
open SiegelGeometry.holds_for_admissible_forms (integral_matrix_over_ring period_relation_action)
open SiegelGeometry.weighted_degree_sequence_condition (has_normalized_inverse_data Isr_100 Inv_100 germ_derivation_polynomial is_term_add etale_solution_span_pow real_span_of_lattice DomainScaleBound conjugate_germ_representation aeval_preserves_congruence IsFractionFieldImage GeneratedSublattice)
open SiegelGeometry.weighted_degree_sequence_condition.G hiding bounded_doubled_coordinates exists_quartic_duplication_matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {K : Type} [Field K] [CharZero K] {m n k : Type} [Fintype n]
def left_mul_linear_map (A : Matrix m n K) : Matrix n k K →ₗ[K] Matrix m k K :=
  ⟨⟨fun Y => A * Y, Matrix.mul_add A⟩, fun c Y => Matrix.mul_smul A c Y⟩
def mem_theta_addition_law_iff (B : Matrix n k K) : Matrix m n K →ₗ[K] Matrix m k K :=
  ⟨⟨fun Y => Y * B, fun X Y => Matrix.add_mul X Y B⟩, fun c Y => Matrix.smul_mul c Y B⟩
theorem extend_matrix_subspace_mul {U : Submodule ℚ (Matrix m n ℚ)} {V : Submodule ℚ (Matrix n k ℚ)} {W : Submodule ℚ (Matrix m k ℚ)}
    (h : ∀ A ∈ U, ∀ b ∈ V, A * b ∈ W) : ∀ Y ∈ extend_matrix_subspace K U, ∀ z ∈ extend_matrix_subspace K V, Y * z ∈ extend_matrix_subspace K W := fun Y hY z hz =>
  map_scalar_extension_mem (mem_theta_addition_law_iff z) _ (fun A hA => map_scalar_extension_mem (left_mul_linear_map (arithmetic_analytic_parametrization_base_change K A)) _ (fun b hb => by
    have := map_mem_matrix_span (K := K) (h A hA b hb)
    rwa [matrix_condition_base_change_mul] at this) z hz) Y hY
theorem trace_matrix_base_change (A : Matrix n n ℚ) : (arithmetic_analytic_parametrization_base_change K A).trace = (A.trace : ℚ) := by simp [trace]
omit [Fintype n] in
theorem map_span_mem_of_generators_1 {W : Type} [AddCommGroup W] [Module K W] {s : Set (Matrix m n ℚ)} (f : Matrix m n K →ₗ[K] W)
    (V : Submodule K W) (h : ∀ A ∈ s, f (arithmetic_analytic_parametrization_base_change K A) ∈ V) : ∀ A ∈ Submodule.span ℚ s, f (arithmetic_analytic_parametrization_base_change K A) ∈ V := fun A hA => by
  induction hA using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => rw [matrix_base_change_zero, map_zero]; exact zero_mem _
  | add x y _ _ a b => rw [matrix_base_change_add, map_add]; exact add_mem a b
  | smul c x _ a => rw [matrix_base_change_smul, map_smul]; exact V.smul_mem _ a
theorem eq_zero_of_pos_def_trace_zero [Fintype k] {Q : Matrix n n ℝ} (hQ : Q.PosDef) {x : Matrix n k ℝ} (h : (xᵀ * Q * x).trace = 0) : x = 0 := by
  have := (hQ.posSemidef.conjTranspose_mul_mul_same x).trace_eq_zero_iff.1 h
  ext i j
  by_contra h0
  have p := hQ.dotProduct_mulVec_pos (x := fun i => x i j) fun e => h0 (congrFun e i)
  rw [Matrix.mul_assoc] at this
  exact p.ne' (congrFun (congrFun this j) j)
end
theorem commutator_mem_residue_space {U V W : Lie g} (h : ∀ A ∈ U, ∀ B ∈ V, A * B - B * A ∈ W) : ∀ Y ∈ derivation_residue_set U, ∀ Z ∈ derivation_residue_set V, Y * Z - Z * Y ∈ derivation_residue_set W :=
  commutator_mem_extension (U := U.toSubmodule) (V := V.toSubmodule) (W := W.toSubmodule) h
section
variable (l1 : coefficientNorm_1) {τ : WittCoordinateLift g} {κ : Type} [Fintype κ]
include l1
theorem faithful_killing_representation (hτ : τ ∈ exi_130 g) {W : Submodule ℚ (Matrix (power_series_order_ideal g) κ ℚ)} (hW : ∀ w ∈ W, complex_of_rooted_direction_system τ * arithmetic_analytic_parametrization_base_change ℝ w ∈ extend_matrix_subspace ℝ W) {x}
    (hx : x ∈ W) (h : ∀ w ∈ W, (xᵀ * J (Fin g) ℚ * w).trace = 0) : x = 0 := by
  have : ((arithmetic_analytic_parametrization_base_change ℝ x)ᵀ * J (Fin g) ℝ * (complex_of_rooted_direction_system τ * arithmetic_analytic_parametrization_base_change ℝ x)).trace = 0 :=
    map_scalar_extension_mem (traceLinearMap κ ℝ ℝ ∘ₗ left_mul_linear_map ((arithmetic_analytic_parametrization_base_change ℝ x)ᵀ * J (Fin g) ℝ)) ⊥ (fun w hw => by
      have := trace_matrix_base_change (K := ℝ) (xᵀ * J (Fin g) ℚ * w)
      rw [h w hw, matrix_condition_base_change_mul, matrix_condition_base_change_mul, base_change_symplectic_form, Rat.cast_zero] at this
      exact this) _ (hW x hx)
  refine matrix_base_change_injective (K := ℝ) ((eq_zero_of_pos_def_trace_zero ((l1 g).1 τ hτ).2.2.1 ?_).trans matrix_base_change_zero.symm)
  rw [finite_type_of_open_fiber_point, Matrix.mul_neg, Matrix.neg_mul, trace_neg, neg_eq_zero, ← this]
  simp only [Matrix.mul_assoc]
theorem exists_approx_of_decomposition_invariant {𝒰 : Lie g} (hn : SiegelGeometry.lie_subspace_compatible 𝒰 τ) {B : Submodule ℚ (Matrix (power_series_order_ideal g) κ ℚ)} (h1 : ∀ x ∈ 𝒰, ∀ b ∈ B, x * b ∈ B)
    (h2 : ∀ w ∈ B, complex_of_rooted_direction_system τ * arithmetic_analytic_parametrization_base_change ℝ w ∈ extend_matrix_subspace ℝ B) : ∀ b ∈ B, ∃ b₁ ∈ Submodule.span ℚ {y | ∃ x ∈ 𝒰, ∃ w ∈ B, y = x * w},
      ∀ x ∈ 𝒰, x * (b - b₁) = 0 := fun b hb => by
  set W := Submodule.span ℚ {y | ∃ x ∈ 𝒰, ∃ w ∈ B, y = x * w}
  have le : W ≤ B := Submodule.span_le.2 (by rintro _ ⟨x, hx, w, hw, rfl⟩; exact h1 x hx w hw)
  have m := extend_matrix_subspace_mul (K := ℝ) (U := 𝒰.toSubmodule) (V := B) (W := W) fun x hx w hw => Submodule.subset_span ⟨x, hx, w, hw, rfl⟩
  have hW : ∀ w ∈ W, complex_of_rooted_direction_system τ * arithmetic_analytic_parametrization_base_change ℝ w ∈ extend_matrix_subspace ℝ W := map_span_mem_of_generators_1 (left_mul_linear_map (complex_of_rooted_direction_system τ)) _ (by
    rintro _ ⟨x, hx, w, hw, rfl⟩
    have := add_mem (m _ (hn.2.2 x hx) _ (map_mem_matrix_span hw)) (m _ (map_mem_matrix_span hx) _ (h2 w hw))
    rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc] at this
    change complex_of_rooted_direction_system τ * (arithmetic_analytic_parametrization_base_change ℝ x * arithmetic_analytic_parametrization_base_change ℝ w) - arithmetic_analytic_parametrization_base_change ℝ x * (complex_of_rooted_direction_system τ * arithmetic_analytic_parametrization_base_change ℝ w) + arithmetic_analytic_parametrization_base_change ℝ x * (complex_of_rooted_direction_system τ * arithmetic_analytic_parametrization_base_change ℝ w) ∈ extend_matrix_subspace ℝ W at this
    rw [sub_add_cancel] at this
    rw [matrix_condition_base_change_mul]; exact this)
  let ProductCoordinateModel : LinearMap.BilinForm ℚ (Matrix (power_series_order_ideal g) κ ℚ) := LinearMap.mk₂ ℚ (fun b b' => (bᵀ * J (Fin g) ℚ * b').trace)
    (fun _ _ _ => by simp [Matrix.add_mul]) (fun _ _ _ => by simp) (fun _ _ _ => by simp [Matrix.mul_add])
    fun _ _ _ => by simp
  have cusp_norm_bounds : ProductCoordinateModel.IsRefl := fun x y h => by
    change (yᵀ * J (Fin g) ℚ * x).trace = 0
    rw [← trace_transpose, transpose_mul, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul, Matrix.mul_neg,
      trace_neg, neg_eq_zero, ← Matrix.mul_assoc]
    exact h
  have co := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (W := W) cusp_norm_bounds).2 (Submodule.disjoint_def.2 fun x hx ho =>
    faithful_killing_representation l1 hn.1 hW hx fun w hw => cusp_norm_bounds _ _ (LinearMap.BilinForm.mem_orthogonal_iff.1 ho w hw))
  obtain ⟨b₁, shifted_commutator_sandwich_eq_zero, b₂, mul_106, rfl⟩ := Submodule.mem_sup.1 (co.sup_eq_top ▸ Submodule.mem_top (x := b))
  refine ⟨b₁, shifted_commutator_sandwich_eq_zero, fun x hx => faithful_killing_representation l1 hn.1 h2 (h1 x hx _ (sub_mem hb (le shifted_commutator_sandwich_eq_zero))) fun w hw => ?_⟩
  have : (b₂ᵀ * J (Fin g) ℚ * (x * w)).trace = 0 :=
    cusp_norm_bounds _ _ (LinearMap.BilinForm.mem_orthogonal_iff.1 mul_106 _ (Submodule.subset_span ⟨x, hx, w, hw, rfl⟩))
  rw [add_sub_cancel_left, transpose_mul, Matrix.mul_assoc b₂ᵀ, eq_neg_of_add_eq_zero_left (hn.2.1 x hx), Matrix.mul_neg,
    Matrix.neg_mul, trace_neg, neg_eq_zero, ← this]
  simp only [Matrix.mul_assoc]
end
structure LieSupportProjector (𝒰 : Lie g) (ε : upper_half_plane_relation g ℚ) : Prop where
  idem : ε * ε = ε
  adj : εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε
  unit : ∀ y ∈ derivation_residue_set 𝒰, arithmetic_analytic_parametrization_base_change ℝ ε * y = y
  kill : ∀ (κ : Type) (b : Matrix (power_series_order_ideal g) κ ℝ), (∀ x ∈ 𝒰, arithmetic_analytic_parametrization_base_change ℝ x * b = 0) → arithmetic_analytic_parametrization_base_change ℝ ε * b = 0
  comm : ∀ A : upper_half_plane_relation g ℚ, (∀ y ∈ derivation_residue_set 𝒰, arithmetic_analytic_parametrization_base_change ℝ A * y - y * arithmetic_analytic_parametrization_base_change ℝ A ∈ derivation_residue_set 𝒰) → A * ε = ε * A
theorem exi_112 (l1 : coefficientNorm_1) {τ : WittCoordinateLift g} {𝒰 : Lie g} (hn : SiegelGeometry.lie_subspace_compatible 𝒰 τ) : ∃ ε, LieSupportProjector 𝒰 ε := by
  obtain ⟨ε, e1, e2⟩ := exists_approx_of_decomposition_invariant l1 hn (κ := power_series_order_ideal g) (B := ⊤) (fun _ _ _ _ => trivial) (fun _ _ => mem_complex_span_iff_forall_linear_map.2 fun _ => trivial) 1 trivial
  have h_le_427 : ∀ (κ : Type) (Y : Matrix κ (power_series_order_ideal g) ℝ), (∀ x ∈ 𝒰, Y * arithmetic_analytic_parametrization_base_change ℝ x = 0) → Y * arithmetic_analytic_parametrization_base_change ℝ ε = 0 := fun κ Y h =>
    map_span_mem_of_generators_1 (left_mul_linear_map Y) ⊥ (by
      rintro _ ⟨x, hx, w, -, rfl⟩
      change Y * arithmetic_analytic_parametrization_base_change ℝ (x * w) = 0
      rw [matrix_condition_base_change_mul, ← Matrix.mul_assoc, h x hx, Matrix.zero_mul]) ε e1
  have blo_104 := J_squared (Fin g) ℚ
  have a1 : ∀ x ∈ 𝒰, (εᵀ * J (Fin g) ℚ - J (Fin g) ℚ) * x = 0 := fun x hx => by
    have := congrArg transpose (e2 x hx)
    have s := hn.2.1 x hx
    rw [transpose_mul, transpose_sub, transpose_one, transpose_zero] at this
    unfold PlaceSpecialization at s
    linear_combination (norm := noncomm_ring) this * J (Fin g) ℚ - (1 - εᵀ) * s
  have a2 : (εᵀ * J (Fin g) ℚ - J (Fin g) ℚ) * ε = 0 := matrix_base_change_injective (K := ℝ) (by
    rw [matrix_condition_base_change_mul, matrix_base_change_zero]; exact h_le_427 _ _ fun x hx => by rw [← matrix_condition_base_change_mul, a1 x hx, matrix_base_change_zero])
  have adj : εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε := by
    have := congrArg transpose a2
    rw [transpose_mul, transpose_sub, transpose_mul, transpose_transpose, J_transpose, transpose_zero] at this
    linear_combination (norm := noncomm_ring) a2 + this
  have u1 : ∀ y ∈ derivation_residue_set 𝒰, (1 - arithmetic_analytic_parametrization_base_change ℝ ε) * y = 0 := linear_map_mem_of_real_span (LinearMap.mulLeft ℝ _) ⊥ fun x hx => by
    change _ * arithmetic_analytic_parametrization_base_change ℝ x = 0
    rw [← matrix_base_change_one, ← matrix_base_change_sub, ← matrix_condition_base_change_mul, ← matrix_base_change_zero]; congr 1
    linear_combination (norm := noncomm_ring) J (Fin g) ℚ * a1 x hx - J (Fin g) ℚ * adj * x + blo_104 * (1 - ε) * x
  have mem_subfield_of_algebraic_sequence : ∀ y ∈ derivation_residue_set 𝒰, y * (1 - arithmetic_analytic_parametrization_base_change ℝ ε) = 0 := linear_map_mem_of_real_span (LinearMap.mulRight ℝ _) ⊥ fun x hx => by
    change arithmetic_analytic_parametrization_base_change ℝ x * _ = 0
    rw [← matrix_base_change_one, ← matrix_base_change_sub, ← matrix_condition_base_change_mul, e2 x hx, matrix_base_change_zero]
  have h_loc_10895 : ∀ (κ : Type) (b : Matrix (power_series_order_ideal g) κ ℝ), (∀ x ∈ 𝒰, arithmetic_analytic_parametrization_base_change ℝ x * b = 0) → arithmetic_analytic_parametrization_base_change ℝ ε * b = 0 := fun κ b h => by
    have := h_le_427 κ (bᵀ * J (Fin g) ℝ) fun x hx => by
      rw [Matrix.mul_assoc, eq_neg_of_add_eq_zero_right (place_specialization_base_change (K := ℝ) (hn.2.1 x hx)), Matrix.mul_neg, ← Matrix.mul_assoc,
        ← transpose_mul, h x hx]; simp
    rw [Matrix.mul_assoc, ← base_change_symplectic_form, ← matrix_condition_base_change_mul, ← adj, matrix_condition_base_change_mul, base_change_symplectic_form, ← Matrix.mul_assoc] at this
    have k := congrArg (· * J (Fin g) ℝ) this
    simp only [Matrix.mul_assoc, J_squared, Matrix.mul_neg, Matrix.mul_one, Matrix.zero_mul, neg_eq_zero] at k
    rw [← transpose_eq_zero, transpose_mul]; exact k
  refine ⟨ε, ?_, adj, fun y hy => ?_, h_loc_10895, fun A h => matrix_base_change_injective (K := ℝ) ?_⟩
  · linear_combination (norm := noncomm_ring) J (Fin g) ℚ * adj * ε - J (Fin g) ℚ * a2 + blo_104 * (ε * ε - ε)
  · linear_combination (norm := noncomm_ring) -u1 y hy
  · have evr_100 := h_le_427 _ ((1 - arithmetic_analytic_parametrization_base_change ℝ ε) * arithmetic_analytic_parametrization_base_change ℝ A) fun x hx => by
      have m : arithmetic_analytic_parametrization_base_change ℝ x ∈ derivation_residue_set 𝒰 := to_real_mem_lie hx
      linear_combination (norm := noncomm_ring) u1 _ (h _ m) + u1 _ m * arithmetic_analytic_parametrization_base_change ℝ A
    have blm_100 := h_loc_10895 _ (arithmetic_analytic_parametrization_base_change ℝ A * (1 - arithmetic_analytic_parametrization_base_change ℝ ε)) fun x hx => by
      have m : arithmetic_analytic_parametrization_base_change ℝ x ∈ derivation_residue_set 𝒰 := to_real_mem_lie hx
      linear_combination (norm := noncomm_ring) arithmetic_analytic_parametrization_base_change ℝ A * mem_subfield_of_algebraic_sequence _ m - mem_subfield_of_algebraic_sequence _ (h _ m)
    rw [matrix_condition_base_change_mul, matrix_condition_base_change_mul]
    linear_combination (norm := noncomm_ring) evr_100 - blm_100

theorem symplectic_trace_nonpos_and_eq_zero (l1 : coefficientNorm_1) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) {z : upper_half_plane_relation g ℝ} (h : z * complex_of_rooted_direction_system τ = complex_of_rooted_direction_system τ * z) :
    (zᵀ * J (Fin g) ℝ * z * J (Fin g) ℝ).trace ≤ 0 ∧ ((zᵀ * J (Fin g) ℝ * z * J (Fin g) ℝ).trace = 0 → z = 0) := by
  by_cases h0 : z = 0
  · simp [h0]
  obtain ⟨a1, -, a3, -⟩ := (l1 g).1 τ hτ
  have := trace_transpose_mul_pos_1 a3 a3.inv (y := zᵀ) (by rwa [Ne, transpose_eq_zero])
  have blo_104 := J_squared (Fin g) ℝ
  rw [Matrix.inv_eq_right_inv (B := -(complex_of_rooted_direction_system τ * J (Fin g) ℝ)) (by
    unfold finite_type_of_open_fiber_point; linear_combination (norm := noncomm_ring) J (Fin g) ℝ * a1 * J (Fin g) ℝ - blo_104), transpose_transpose,
    show zᵀ * finite_type_of_open_fiber_point τ * z * -(complex_of_rooted_direction_system τ * J (Fin g) ℝ) = -(zᵀ * J (Fin g) ℝ * z * J (Fin g) ℝ) by
      unfold finite_type_of_open_fiber_point
      linear_combination (norm := noncomm_ring) zᵀ * J (Fin g) ℝ * complex_of_rooted_direction_system τ * h * J (Fin g) ℝ
        + zᵀ * J (Fin g) ℝ * a1 * z * J (Fin g) ℝ, trace_neg] at this
  exact ⟨by linarith, fun e => by linarith⟩
theorem trace_symplectic_sandwich (x : upper_half_plane_relation g ℝ) : (J (Fin g) ℝ * x * J (Fin g) ℝ).trace = -x.trace := by
  rw [trace_mul_comm, ← mul_assoc, J_squared]; simp
theorem weighted_monomial_mem (l1 : coefficientNorm_1) (count_le_succ_height_mul_pi : lie_trace_nondegeneracy) {𝔩 : Lie g} {τ : WittCoordinateLift g} (hn : SiegelGeometry.lie_subspace_compatible 𝔩 τ) {X : upper_half_plane_relation g ℝ}
    (h : ∀ Y ∈ derivation_residue_set 𝔩, X * Y - Y * X ∈ derivation_residue_set 𝔩) : ∃ z, X - z ∈ derivation_residue_set 𝔩 ∧ (∀ Y ∈ derivation_residue_set 𝔩, z * Y = Y * z ∧ (z * Y).trace = 0) ∧
      (complex_of_rooted_direction_system τ * X + X * complex_of_rooted_direction_system τ = 0 → complex_of_rooted_direction_system τ * z + z * complex_of_rooted_direction_system τ = 0) := by
  obtain ⟨-, a2, ⟨N, a3⟩, le_one_sub_inv_mul, -, iterate_ack_le_higher_ack⟩ := count_le_succ_height_mul_pi g 𝔩 τ hn
  obtain ⟨v, hp⟩ := (le_one_sub_inv_mul N).1 a3
  obtain ⟨evr_100, blm_100, def_100, par_102⟩ := iterate_ack_le_higher_ack N v hp
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast hp.1.ne'
  generalize cont_diff_at_complex_linear_apply (v.map (Int.cast : ℤ → ℝ)) = e at *
  have m := (derivation_residue_set 𝔩).smul_mem (N : ℝ)⁻¹ (evr_100 X)
  have exists_integral_commutator_expansion := commutator_mem_residue_space (U := 𝔩) fun _ a _ b => ad_mem_of_mem_derivation_residue a b
  have o : ∀ Y ∈ derivation_residue_set 𝔩, ((X - (N : ℝ)⁻¹ • e X) * Y).trace = 0 := fun Y hY => by
    rw [sub_mul, smul_mul_assoc, trace_sub, trace_smul, def_100, blm_100 Y hY, mul_smul_comm, trace_smul, smul_smul,
      inv_mul_cancel₀ hN, one_smul, sub_self]
  refine ⟨X - (N : ℝ)⁻¹ • e X, by rwa [sub_sub_cancel], fun Y hY => ⟨sub_eq_zero.1 (a2 _ ?_ fun Z int_109 => ?_), o Y hY⟩,
    fun k => ?_⟩
  · convert sub_mem (h Y hY) (exists_integral_commutator_expansion _ m Y hY) using 1
    generalize (N : ℝ)⁻¹ • e X = X'
    noncomm_ring
  · rw [← o _ (exists_integral_commutator_expansion Y hY Z int_109)]
    generalize X - (N : ℝ)⁻¹ • e X = z
    rw [sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc, mul_assoc, trace_mul_comm Y, mul_assoc]
  · have s := ((l1 g).1 τ hn.1).1
    have e1 : complex_of_rooted_direction_system τ * ((2⁻¹ : ℝ) • (X * complex_of_rooted_direction_system τ)) - (2⁻¹ : ℝ) • (X * complex_of_rooted_direction_system τ) * complex_of_rooted_direction_system τ = X := by
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, show complex_of_rooted_direction_system τ * (X * complex_of_rooted_direction_system τ) - X * complex_of_rooted_direction_system τ * complex_of_rooted_direction_system τ = X + X by
        linear_combination (norm := noncomm_ring) k * complex_of_rooted_direction_system τ - 2 * X * s]
      module
    have e2 := par_102 ((2⁻¹ : ℝ) • (X * complex_of_rooted_direction_system τ))
    rw [e1] at e2
    have spe_100 : complex_of_rooted_direction_system τ * e X + e X * complex_of_rooted_direction_system τ = 0 := by
      rw [e2]
      generalize e ((2⁻¹ : ℝ) • (X * complex_of_rooted_direction_system τ)) = y
      linear_combination (norm := noncomm_ring) s * y - y * s
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, sub_add_sub_comm, ← smul_add, k, spe_100]; simp
theorem small_range_sequence_spec {𝔪 : Lie g} {τ : WittCoordinateLift g} (h : SiegelGeometry.SmallRangeSequence 𝔪 τ) : SiegelGeometry.lie_subspace_compatible 𝔪 τ :=
  ⟨h.1, h.2.1, fun _ hA => commutator_mem_residue_space (fun _ a _ b => ad_mem_of_mem_derivation_residue a b) _ h.2.2 _ (to_real_mem_lie hA)⟩
theorem mem_of_square_zero_normalizer (l1 : coefficientNorm_1) (exists_affine_fourth_power_repr : exponential_coordinate_list) (count_le_succ_height_mul_pi : lie_trace_nondegeneracy) {𝔪 : Lie g} {τ : WittCoordinateLift g} (h : SiegelGeometry.SmallRangeSequence 𝔪 τ) {x : upper_half_plane_relation g ℚ} (x1 : PlaceSpecialization x)
    (deformed_anticommutator : x * x = 0) (cubic_parameter_bound : x ∈ 𝔪.normalizer) : x ∈ 𝔪 := by
  obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, -⟩ := weighted_monomial_mem l1 count_le_succ_height_mul_pi (small_range_sequence_spec h) (commutator_mem_residue_space (fun _ a => mem_normalizer_iff_commutator.1 a) (arithmetic_analytic_parametrization_base_change ℝ x) (to_real_mem_lie cubic_parameter_bound))
  have s := place_specialization_sub (place_specialization_base_change (K := ℝ) x1) (specialization_of_mem_residue exists_affine_fourth_power_repr h.2.1 map_zeta_ratio_inv_action)
  rw [sub_sub_cancel] at s
  have delta_le_initial_mul_pow_two : arithmetic_analytic_parametrization_base_change ℝ x * arithmetic_analytic_parametrization_base_change ℝ x = 0 := by rw [← matrix_condition_base_change_mul, deformed_anticommutator, matrix_base_change_zero]
  obtain ⟨c1, c2⟩ := determinant_product_equations_of_fintype _ map_zeta_ratio_inv_action
  have t : (z * arithmetic_analytic_parametrization_base_change ℝ x).trace = 0 := (isNilpotent_trace_of_isNilpotent ⟨2, by
    linear_combination (norm := noncomm_ring) z * z * delta_le_initial_mul_pow_two - z * c1 * arithmetic_analytic_parametrization_base_change ℝ x⟩).eq_zero
  rw [mul_sub, trace_sub, t, zero_sub] at c2
  have := (symplectic_trace_nonpos_and_eq_zero l1 h.1 (determinant_product_equations_of_fintype _ h.2.2).1).2 (by
    rw [eq_neg_of_add_eq_zero_left s, neg_mul, neg_mul, trace_neg, mul_assoc (J (Fin g) ℝ) z z, trace_symplectic_sandwich, c2, neg_zero])
  rw [this, sub_zero] at map_zeta_ratio_inv_action
  exact mem_of_matrix_base_change_mem (U := 𝔪.toSubmodule) map_zeta_ratio_inv_action
theorem isi_100 (exists_affine_fourth_power_repr : exponential_coordinate_list) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) {A : upper_half_plane_relation g ℚ} (h : arithmetic_analytic_parametrization_base_change ℝ A * complex_of_rooted_direction_system τ - complex_of_rooted_direction_system τ * arithmetic_analytic_parametrization_base_change ℝ A ∈ derivation_residue_set (SiegelGeometry.subobject_of_weighted_submodule τ)) :
    A ∈ (SiegelGeometry.subobject_of_weighted_submodule τ).normalizer := mem_normalizer_iff_commutator.2 fun _ hb =>
  (((exists_affine_fourth_power_repr g).2.2.2.2 τ hτ).2 (optional_place_transition A (SiegelGeometry.subobject_of_weighted_submodule τ)) (mem_extended_matrix_subspace_1 ((exists_affine_fourth_power_repr g).2.2.2.2 τ hτ).1.2.2 h) hb).2
theorem mem_residue_of_commutator_mem {𝔪 : Lie g} {j Y : upper_half_plane_relation g ℝ} (s : j * j = -1) (hj : j ∈ derivation_residue_set 𝔪) (a : j * Y + Y * j = 0)
    (h : Y * j - j * Y ∈ derivation_residue_set 𝔪) : Y ∈ derivation_residue_set 𝔪 := by
  refine ((derivation_residue_set 𝔪).smul_mem_iff (show ((4 : ℕ) : ℝ) ≠ 0 by norm_num)).1 ?_
  rw [Nat.cast_smul_eq_nsmul]
  convert commutator_mem_residue_space (fun _ a _ b => ad_mem_of_mem_derivation_residue a b) _ hj _ h using 1
  linear_combination (norm := noncomm_ring) s * Y + 3 * Y * s - 2 * a * j
theorem transcendence_tower_criterion {A : upper_half_plane_relation g ℝ} (h : A + A = 0) : A = 0 := by
  rw [← two_smul ℝ] at h; simpa using h
theorem eq_of_coefficient_map_eq (l1 : coefficientNorm_1) (exists_affine_fourth_power_repr : exponential_coordinate_list) (count_le_succ_height_mul_pi : lie_trace_nondegeneracy) {𝒰 : Lie g} {τ : WittCoordinateLift g} (hn : SiegelGeometry.lie_subspace_compatible 𝒰 τ) {Y x : upper_half_plane_relation g ℝ}
    (a : complex_of_rooted_direction_system τ * Y + Y * complex_of_rooted_direction_system τ = 0) (c : ∀ y ∈ derivation_residue_set 𝒰, Y * y = y * Y) (hx : x ∈ derivation_residue_set 𝒰) (deformed_anticommutator : x * x = 0) : x * Y = 0 := by
  obtain ⟨s, -, a3, -⟩ := (l1 g).1 τ hn.1
  have m := (count_le_succ_height_mul_pi g 𝒰 τ hn).1 x hx
  have c1 := c _ hx
  have c2 := c _ (add_mem hx m)
  have curve_point_vanishing_of_fiber_hypotheses := c _ (bracket_span_le hn.2.2 x hx)
  have translated_coordinate_estimate := specialization_of_mem_residue exists_affine_fourth_power_repr hn.2.1 (sub_mem hx m)
  unfold PlaceSpecialization at translated_coordinate_estimate
  have p0 : (x + complex_of_rooted_direction_system τ * x * complex_of_rooted_direction_system τ) * Y = 0 := transcendence_tower_criterion (by
    generalize complex_of_rooted_direction_system τ = j at *
    linear_combination (norm := noncomm_ring) j * curve_point_vanishing_of_fiber_hypotheses - c2 + s * x * Y - a * (j * x - x * j) + Y * s * x)
  have integral_matrix_hypotheses_transfer : (x - complex_of_rooted_direction_system τ * x * complex_of_rooted_direction_system τ) * complex_of_rooted_direction_system τ = complex_of_rooted_direction_system τ * (x - complex_of_rooted_direction_system τ * x * complex_of_rooted_direction_system τ) := by
    linear_combination (norm := noncomm_ring) s * x * complex_of_rooted_direction_system τ - complex_of_rooted_direction_system τ * x * s
  have transfer_of_algebraic_independent_images : (x - complex_of_rooted_direction_system τ * x * complex_of_rooted_direction_system τ) * (x - complex_of_rooted_direction_system τ * x * complex_of_rooted_direction_system τ) * Y = 0 := by
    generalize complex_of_rooted_direction_system τ * x * complex_of_rooted_direction_system τ = u at *
    linear_combination (norm := noncomm_ring) 4 * deformed_anticommutator * Y - (x - u) * p0 - 2 * p0 * x + 2 * (x + u) * c1
  have com_109 : (x - complex_of_rooted_direction_system τ * x * complex_of_rooted_direction_system τ) * Y = 0 := eq_zero_of_pos_def_trace_zero a3 (by
    generalize x - complex_of_rooted_direction_system τ * x * complex_of_rooted_direction_system τ = k at *
    rw [← trace_zero (power_series_order_ideal g) ℝ, transpose_mul, finite_type_of_open_fiber_point]; congr 1
    linear_combination (norm := noncomm_ring) Yᵀ * J (Fin g) ℝ * integral_matrix_hypotheses_transfer * k * Y + Yᵀ * J (Fin g) ℝ * complex_of_rooted_direction_system τ * transfer_of_algebraic_independent_images
      - Yᵀ * translated_coordinate_estimate * complex_of_rooted_direction_system τ * k * Y)
  exact transcendence_tower_criterion (by linear_combination (norm := noncomm_ring) p0 + com_109)

end is_admissible_matrix.galois_equivariant_correspondence_growth.G
