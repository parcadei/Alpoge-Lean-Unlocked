import Mathlib
import P.DifferentialHeightData_M94773

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private lemma linear_apply_add (v : HomogeneousDerivationPolynomial g ℝ) (X Y : upper_half_plane_relation g ℝ) : cont_diff_at_complex_linear_apply v (X + Y) = cont_diff_at_complex_linear_apply v X + cont_diff_at_complex_linear_apply v Y := by
  ext i j
  simp [cont_diff_at_complex_linear_apply, mul_add, Finset.sum_add_distrib]

private lemma linear_apply_smul (v : HomogeneousDerivationPolynomial g ℝ) (a : ℝ) (X : upper_half_plane_relation g ℝ) : cont_diff_at_complex_linear_apply v (a • X) = a • cont_diff_at_complex_linear_apply v X := by
  ext i j
  simp [cont_diff_at_complex_linear_apply, Finset.mul_sum, mul_left_comm]

private lemma mul_vec_eq_matrix_apply (v : HomogeneousDerivationPolynomial g ℝ) (w : power_series_order_ideal g × power_series_order_ideal g → ℝ) :
    v *ᵥ w = fun q => cont_diff_at_complex_linear_apply v (Matrix.of fun i j => w (i, j)) q.1 q.2 :=
  rfl

private lemma matrix_of_tensor_action (v : HomogeneousDerivationPolynomial g ℝ) (w : power_series_order_ideal g × power_series_order_ideal g → ℝ) :
    (Matrix.of fun i j => (v *ᵥ w) (i, j)) = cont_diff_at_complex_linear_apply v (Matrix.of fun i j => w (i, j)) :=
  rfl

private lemma kronecker_dot_eq_trace (M M' : upper_half_plane_relation g ℝ) (x y : power_series_order_ideal g × power_series_order_ideal g → ℝ) :
    x ⬝ᵥ kroneckerMap (· * ·) M M' *ᵥ y =
      ((Matrix.of fun i j => x (i, j))ᵀ * M * (Matrix.of fun i j => y (i, j)) * M'ᵀ).trace := by
  simp only [dotProduct, mulVec, trace, diag, mul_apply, transpose_apply, of_apply,
    kroneckerMap_apply, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' _ => ?_
  conv_lhs =>
    rw [Finset.sum_comm]
    enter [2, b]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma trace_idempotent_le_card {κ : Type} [Fintype κ] [DecidableEq κ] (P : Matrix κ κ ℝ)
    (h : P * P = P) : P.trace ≤ Fintype.card κ := by
  have hf : IsIdempotentElem (Matrix.toLin' P) := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, h]
  rw [← Matrix.trace_toLin'_eq, (LinearMap.IsIdempotentElem.isProj_range _ hf).trace]
  have := Submodule.finrank_le (LinearMap.range (Matrix.toLin' P))
  rw [Module.finrank_fintype_fun_eq_card] at this
  exact_mod_cast this

private lemma matrix_ext_of_pairings {κ : Type} [Fintype κ] [DecidableEq κ] (M M' : Matrix κ κ ℝ)
    (h : ∀ x y : κ → ℝ, x ⬝ᵥ M *ᵥ y = x ⬝ᵥ M' *ᵥ y) : M = M' := by
  ext a b
  simpa [mulVec_single, single_dotProduct] using h (Pi.single a 1) (Pi.single b 1)

private lemma symplectic_mul_transpose_mul {𝔩 : Lie g} (h : upper_half_plane_condition_1 𝔩) {Z : upper_half_plane_relation g ℝ} (int_109 : Z ∈ derivation_residue_set 𝔩) :
    J (Fin g) ℝ * Zᵀ * J (Fin g) ℝ = Z := by
  have blo_104 : (Rat.castHom ℝ).mapMatrix (J (Fin g) ℚ) = J (Fin g) ℝ := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.J, Matrix.one_apply, apply_ite]
  have key : Zᵀ * J (Fin g) ℝ + J (Fin g) ℝ * Z = 0 := by
    change Z ∈ Submodule.span ℝ _ at int_109
    induction int_109 using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      have h₀ := congrArg (Rat.castHom ℝ).mapMatrix (h A hA)
      rw [map_add, map_mul, map_mul, map_zero, blo_104] at h₀
      simpa [RingHom.mapMatrix_apply, Matrix.transpose_map] using h₀
    | zero => simp
    | add x y _ _ hx hy =>
      rw [transpose_add, Matrix.add_mul, Matrix.mul_add, add_add_add_comm, hx, hy, add_zero]
    | smul a x _ hx =>
      rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hx, smul_zero]
  have h₁ : Zᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * Z) := eq_neg_of_add_eq_zero_left key
  rw [Matrix.mul_assoc, h₁, Matrix.mul_neg, ← Matrix.mul_assoc, J_squared, Matrix.neg_mul,
    Matrix.one_mul, neg_neg]

private lemma commutes_with_complex_structure (e : upper_half_plane_relation g ℝ → upper_half_plane_relation g ℝ) (C : upper_half_plane_relation g ℝ) (hC : C * C = -1)
    (log_height_add_le_of_finrank_le : ∀ X Y, e (X + Y) = e X + e Y) (aeval_smul_of_homogeneous_2 : ∀ (a : ℝ) X, e (a • X) = a • e X)
    (hcomm : ∀ Y, e (C * Y - Y * C) = C * e Y - e Y * C) (Y : upper_half_plane_relation g ℝ) :
    e (C * Y * C) = C * e Y * C := by
  have hneg : ∀ X, e (-X) = -e X := fun X => by simpa using aeval_smul_of_homogeneous_2 (-1) X
  have key : ∀ M : upper_half_plane_relation g ℝ,
      C * M * C = -M - (1 / 2 : ℝ) • (C * (C * M - M * C) - (C * M - M * C) * C) := by
    intro M
    have h2 : C * (C * M - M * C) - (C * M - M * C) * C =
        C * C * M - C * M * C - C * M * C + M * (C * C) := by noncomm_ring
    rw [h2, hC]
    simp only [neg_mul, one_mul, mul_neg, mul_one]
    module
  rw [key Y, key (e Y), sub_eq_add_neg, log_height_add_le_of_finrank_le, hneg, hneg, aeval_smul_of_homogeneous_2, hcomm, hcomm, ← sub_eq_add_neg]

private lemma lie_intertwiner_estimate {𝔩 : Lie g} (h : upper_half_plane_condition_1 𝔩) (e : upper_half_plane_relation g ℝ → upper_half_plane_relation g ℝ) (N : ℝ)
    (hnd : ∀ Y ∈ derivation_residue_set 𝔩, (∀ Z ∈ derivation_residue_set 𝔩, (Y * Z).trace = 0) → Y = 0)
    (he1 : ∀ Y, e Y ∈ derivation_residue_set 𝔩) (intertwine_transformed_operator : ∀ Y ∈ derivation_residue_set 𝔩, e Y = N • Y)
    (h_loc_4200 : ∀ Y Z, (e Y * Z).trace = (Y * e Z).trace) (X : upper_half_plane_relation g ℝ) :
    e (J (Fin g) ℝ * Xᵀ * J (Fin g) ℝ) = J (Fin g) ℝ * (e X)ᵀ * J (Fin g) ℝ := by
  rw [symplectic_mul_transpose_mul h (he1 X)]
  refine sub_eq_zero.1 (hnd _ (sub_mem (he1 _) (he1 _)) fun Z int_109 => ?_)
  have hX : (J (Fin g) ℝ * Xᵀ * J (Fin g) ℝ * Z).trace = (X * Z).trace := by
    calc (J (Fin g) ℝ * Xᵀ * J (Fin g) ℝ * Z).trace
        = ((J (Fin g) ℝ * Xᵀ * J (Fin g) ℝ * Z)ᵀ).trace := (trace_transpose _).symm
      _ = (Zᵀ * (J (Fin g) ℝ)ᵀ * X * (J (Fin g) ℝ)ᵀ).trace := by
        simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = ((J (Fin g) ℝ)ᵀ * Zᵀ * (J (Fin g) ℝ)ᵀ * X).trace := by
        rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = (Z * X).trace := by
        simp only [J_transpose, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
          symplectic_mul_transpose_mul h int_109]
      _ = (X * Z).trace := trace_mul_comm _ _
  rw [Matrix.sub_mul, trace_sub, h_loc_4200, h_loc_4200, intertwine_transformed_operator Z int_109, Matrix.mul_smul, Matrix.mul_smul, trace_smul,
    trace_smul, hX, sub_self]

private lemma quadratic_trace_identity (τ : WittCoordinateLift g) (hC : complex_of_rooted_direction_system τ * complex_of_rooted_direction_system τ = -1) (X Y : upper_half_plane_relation g ℝ) :
    (Xᵀ * finite_type_of_open_fiber_point τ * Y * (finite_type_of_open_fiber_point τ)⁻¹).trace =
      (J (Fin g) ℝ * Xᵀ * J (Fin g) ℝ * (complex_of_rooted_direction_system τ * Y * complex_of_rooted_direction_system τ)).trace := by
  have hinv : (finite_type_of_open_fiber_point τ)⁻¹ = -(complex_of_rooted_direction_system τ * J (Fin g) ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [finite_type_of_open_fiber_point, neg_mul_neg, show J (Fin g) ℝ * complex_of_rooted_direction_system τ * (complex_of_rooted_direction_system τ * J (Fin g) ℝ) =
      J (Fin g) ℝ * (complex_of_rooted_direction_system τ * complex_of_rooted_direction_system τ) * J (Fin g) ℝ by simp only [Matrix.mul_assoc], hC,
      mul_neg_one, neg_mul, J_squared, neg_neg]
  rw [hinv, finite_type_of_open_fiber_point]
  simp only [mul_neg, neg_mul, neg_neg]
  rw [show Xᵀ * (J (Fin g) ℝ * complex_of_rooted_direction_system τ) * Y * (complex_of_rooted_direction_system τ * J (Fin g) ℝ) =
      Xᵀ * J (Fin g) ℝ * (complex_of_rooted_direction_system τ * Y * complex_of_rooted_direction_system τ) * J (Fin g) ℝ by simp only [Matrix.mul_assoc],
    trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem polynomial_condition_of_matrix_submodule : multivariate_equation_condition := by
  intro coefficient_norm_4 _ trace_nondegenerate hS1 root_relations integral_polynomial_data_1 polynomial_field_data g c hc
  obtain ⟨c₁, hc₁, h₄⟩ := integral_polynomial_data_1 g c hc
  obtain ⟨c₂, hc₂, h₁⟩ := hS1 (power_series_order_ideal g) c₁ hc₁
  have hc₃ : 0 < min c₁ c₂ := lt_min hc₁ hc₂
  obtain ⟨_, -, h₁'⟩ := hS1 (power_series_order_ideal g × power_series_order_ideal g) (min c₁ c₂ ^ 2) (by positivity)
  obtain ⟨C₅, h₅⟩ := polynomial_field_data (power_series_order_ideal g × power_series_order_ideal g) (min c₁ c₂ ^ 2) (by positivity)
  refine ⟨C₅ * (4 * g ^ 2 + 1), fun 𝔩 τ N hτ hN hD => ?_⟩
  set Q := finite_type_of_open_fiber_point τ
  obtain ⟨hW, -⟩ := h₄ τ hτ
  obtain ⟨-, hW'⟩ := h₁ _ _ hW
  have hW₃ := (root_relations (power_series_order_ideal g) (power_series_order_ideal g) c₁ Q _ hc₁ hW).1 _ hc₃ (min_le_left _ _)
  have h_loc_10623 := (root_relations (power_series_order_ideal g) (power_series_order_ideal g) c₂ Q⁻¹ _ hc₂ hW').1 _ hc₃ (min_le_right _ _)
  have hK := ((root_relations (power_series_order_ideal g) (power_series_order_ideal g) _ Q _ hc₃ hW₃).2 Q⁻¹ _ h_loc_10623).1
  set K := kroneckerMap (· * ·) Q Q⁻¹
  have hKu : IsUnit K.det := (isUnit_iff_isUnit_det K).1 (PosDef.isUnit (h₁' K _ hK).1)
  have hC : complex_of_rooted_direction_system τ * complex_of_rooted_direction_system τ = -1 := ((coefficient_norm_4 g).1 τ hτ.1).1
  obtain ⟨-, hnd, -, h_loc_2886, -, h_arg_10080⟩ := trace_nondegenerate g 𝔩 τ hN
  obtain ⟨v, wed_100⟩ := (h_loc_2886 N).1 hD
  have lie_103 : (0 : ℝ) < N := by exact_mod_cast wed_100.1
  obtain ⟨he1, intertwine_transformed_operator, h_loc_4200, h_lt_1240⟩ := h_arg_10080 N v wed_100
  set V : HomogeneousDerivationPolynomial g ℝ := v.map (Int.cast : ℤ → ℝ)
  have h_le_4700 : V * V = (N : ℝ) • V := by
    refine ext_of_mulVec_single fun b => ?_
    rw [← mulVec_mulVec, smul_mulVec, mul_vec_eq_matrix_apply V (V *ᵥ _), matrix_of_tensor_action, intertwine_transformed_operator _ (he1 _)]
    rfl
  have hsym : K * V = Vᵀ * K := by
    refine matrix_ext_of_pairings _ _ fun x y => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x Vᵀ, vecMul_transpose,
      kronecker_dot_eq_trace, kronecker_dot_eq_trace, hW'.1.eq, quadratic_trace_identity τ hC,
      quadratic_trace_identity τ hC, mul_vec_eq_matrix_apply V x, mul_vec_eq_matrix_apply V y]
    change (J (Fin g) ℝ * (Matrix.of fun i j => x (i, j))ᵀ * J (Fin g) ℝ *
        (complex_of_rooted_direction_system τ * cont_diff_at_complex_linear_apply V (Matrix.of fun i j => y (i, j)) * complex_of_rooted_direction_system τ)).trace =
      (J (Fin g) ℝ * (cont_diff_at_complex_linear_apply V (Matrix.of fun i j => x (i, j)))ᵀ * J (Fin g) ℝ *
        (complex_of_rooted_direction_system τ * (Matrix.of fun i j => y (i, j)) * complex_of_rooted_direction_system τ)).trace
    rw [← lie_intertwiner_estimate hN.2.1 (cont_diff_at_complex_linear_apply V) N hnd he1 intertwine_transformed_operator h_loc_4200, h_loc_4200,
      commutes_with_complex_structure (cont_diff_at_complex_linear_apply V) (complex_of_rooted_direction_system τ) hC (linear_apply_add V) (linear_apply_smul V) h_lt_1240]
  have hadj : K⁻¹ * Vᵀ * K = V := by
    rw [Matrix.mul_assoc, ← hsym, ← Matrix.mul_assoc, nonsing_inv_mul K hKu, Matrix.one_mul]
  have trace_bound_of_entry_bounds : (Vᵀ * K * V * K⁻¹).trace ≤ (4 * g ^ 2 + 1) * (N : ℝ) ^ 2 := by
    have hP : ((N : ℝ)⁻¹ • V) * ((N : ℝ)⁻¹ • V) = (N : ℝ)⁻¹ • V := by
      rw [smul_mul_smul_comm, h_le_4700, smul_smul]
      congr 1
      field_simp
    have h1 := trace_idempotent_le_card _ hP
    rw [trace_smul, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, smul_eq_mul] at h1
    have h2 : V.trace ≤ N * ((g + g) * (g + g) : ℕ) := by
      rw [inv_mul_le_iff₀ lie_103] at h1
      exact h1
    rw [← hsym, Matrix.mul_assoc K, Matrix.mul_assoc K, trace_mul_comm K, Matrix.mul_assoc,
      nonsing_inv_mul K hKu, Matrix.mul_one, h_le_4700, trace_smul, smul_eq_mul]
    push_cast at h2
    nlinarith
  have hν : (0 : ℝ) < (4 * g ^ 2 + 1) * (N : ℝ) ^ 2 := by positivity
  have hb := h₅ K _ _ {v} hK hν (by rintro A rfl; exact trace_bound_of_entry_bounds) v rfl
    (by change K⁻¹ * Vᵀ * K ∈ _; rw [hadj]; exact Submodule.subset_span ⟨v, rfl, rfl⟩)
  refine ⟨v, fun a b => ?_, wed_100.2⟩
  calc |(v a b : ℝ)| ≤ C₅ * ((4 * g ^ 2 + 1) * (N : ℝ) ^ 2) := hb a b
    _ = C₅ * (4 * g ^ 2 + 1) * (N : ℝ) ^ 2 := by ring

end SiegelGeometry

