import P.ResidueMatrixCondition_M90018
import P.CoefficientNormEstimate_M19542
import P.ExistsCommonPolynomialDenominator_M63649
import P.ToRealMul_M14486
import P.MatrixFieldConditionHolds_M57956
import P.ComplexStructureFactorIdentities_M98114

set_option autoImplicit false
noncomputable section
namespace TorsionPoints_1.P.witt_matrix_condition
open Matrix
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation power_series_order_ideal exi_130 complex_of_rooted_direction_system)
open PolynomialMatrix_4 (ContainsSpecialLinear_1)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra


theorem local_parameter_one_1 {κ : Type} [DecidableEq κ] : local_parameter ℝ (1 : Matrix κ κ ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

theorem local_parameter_zero_1 {α β : Type} : local_parameter ℝ (0 : Matrix α β ℤ) = 0 := Matrix.map_zero _ Int.cast_zero

theorem local_parameter_relation {α β γ δ : Type} (A : Matrix α γ ℤ) (B : Matrix α δ ℤ) (C : Matrix β γ ℤ)
    (D : Matrix β δ ℤ) : local_parameter ℝ (fromBlocks A B C D) = fromBlocks (local_parameter ℝ A) (local_parameter ℝ B) (local_parameter ℝ C) (local_parameter ℝ D) :=
  fromBlocks_map _ _ _ _ _

theorem block_matrix_sub_2 {ι κ : Type} (A A' : Matrix ι ι ℤ) (B B' : Matrix ι κ ℤ) (C C' : Matrix κ ι ℤ) (D D' : Matrix κ κ ℤ) :
    fromBlocks A B C D - fromBlocks A' B' C' D' = fromBlocks (A - A') (B - B') (C - C') (D - D') := by
  simp only [sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]

theorem trace_block_matrix {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι ι ℤ) (B : Matrix ι κ ℤ) (C : Matrix κ ι ℤ) (D : Matrix κ κ ℤ) :
    (fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type]

theorem stabilizer_trivial_iff_commute {ι : Type} [Fintype ι] [DecidableEq ι] (L : DerivationEmbeddingInvariance Unit ι) (x : Matrix ι ι ℤ) :
    x ∈ Hom L L (⊥ : Subgroup Unit) ↔ local_parameter ℝ x * L.j = L.j * local_parameter ℝ x := by
  show (local_parameter ℝ x * L.j = L.j * local_parameter ℝ x ∧ ∀ s ∈ (⊥ : Subgroup Unit), local_parameter compatible_residues x * L.ρ s = L.ρ s * local_parameter compatible_residues x) ↔ _
  refine ⟨fun hx => hx.1, fun hx => ⟨hx, fun s _ => ?_⟩⟩
  rw [Subsingleton.elim s 1, map_one, Matrix.mul_one, Matrix.one_mul]

theorem exists_local_parameter_approximation {ι : Type} [Fintype ι] [DecidableEq ι] (L : DerivationEmbeddingInvariance Unit ι) (N : ℕ) : Proj (Hom L L ⊥) N ↔ (0 < N ∧ ∀ x : Matrix ι ι ℤ, ∃ y,
    local_parameter ℝ y * L.j = L.j * local_parameter ℝ y ∧ ∀ z, local_parameter ℝ z * L.j = L.j * local_parameter ℝ z → ((N • x - y) * z).trace = 0) := by
  simp only [Proj, stabilizer_trivial_iff_commute]

theorem commute_of_commute_neg {ι : Type} [Fintype ι] {A C : Matrix ι ι ℝ} (h : A * -C = -C * A) : A * C = C * A := by
  rwa [Matrix.mul_neg, Matrix.neg_mul, neg_inj] at h

theorem commute_neg_right {ι : Type} [Fintype ι] {A C : Matrix ι ι ℝ} (h : A * C = C * A) : A * -C = -C * A := by
  rw [Matrix.mul_neg, Matrix.neg_mul, h]

theorem local_parameter_intertwining {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {j : Matrix ι ι ℝ} {M : Matrix κ κ ℝ} (a : Matrix κ ι ℤ) (b : Matrix ι κ ℤ)
    (hba : b * a = 1) (ha : local_parameter ℝ a * j = M * local_parameter ℝ a) (hb : local_parameter ℝ b * M = j * local_parameter ℝ b) {N : ℕ}
    (h : 0 < N ∧ ∀ x : Matrix κ κ ℤ, ∃ y, local_parameter ℝ y * M = M * local_parameter ℝ y ∧
      ∀ z, local_parameter ℝ z * M = M * local_parameter ℝ z → ((N • x - y) * z).trace = 0) :
    0 < N ∧ ∀ x : Matrix ι ι ℤ, ∃ y, local_parameter ℝ y * j = j * local_parameter ℝ y ∧
      ∀ z, local_parameter ℝ z * j = j * local_parameter ℝ z → ((N • x - y) * z).trace = 0 := by
  refine ⟨h.1, fun x => ?_⟩
  obtain ⟨y, hy, hyz⟩ := h.2 (a * x * b)
  refine ⟨b * y * a, ?_, fun z hz => ?_⟩
  · simp only [local_parameter_mul]
    calc local_parameter ℝ b * local_parameter ℝ y * local_parameter ℝ a * j = local_parameter ℝ b * (local_parameter ℝ y * M) * local_parameter ℝ a := by
          rw [Matrix.mul_assoc _ (local_parameter ℝ a), ha]; simp only [Matrix.mul_assoc]
      _ = local_parameter ℝ b * M * local_parameter ℝ y * local_parameter ℝ a := by rw [hy]; simp only [Matrix.mul_assoc]
      _ = j * (local_parameter ℝ b * local_parameter ℝ y * local_parameter ℝ a) := by rw [hb]; simp only [Matrix.mul_assoc]
  · have hw : local_parameter ℝ (a * z * b) * M = M * local_parameter ℝ (a * z * b) := by
      simp only [local_parameter_mul]
      calc local_parameter ℝ a * local_parameter ℝ z * local_parameter ℝ b * M = local_parameter ℝ a * (local_parameter ℝ z * j) * local_parameter ℝ b := by
            rw [Matrix.mul_assoc _ (local_parameter ℝ b), hb]; simp only [Matrix.mul_assoc]
        _ = local_parameter ℝ a * j * local_parameter ℝ z * local_parameter ℝ b := by rw [hz]; simp only [Matrix.mul_assoc]
        _ = M * (local_parameter ℝ a * local_parameter ℝ z * local_parameter ℝ b) := by rw [ha]; simp only [Matrix.mul_assoc]
    have e1 : (a * x * b * (a * z * b)).trace = (x * z).trace := by
      rw [show a * x * b * (a * z * b) = a * (x * (b * a) * z * b) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm, hba, Matrix.mul_one, Matrix.mul_assoc (x * z) b a,
        Matrix.mul_assoc x z (b * a), hba, Matrix.mul_one]
    have e2 : (y * (a * z * b)).trace = (b * y * a * z).trace := by
      rw [show y * (a * z * b) = y * a * z * b by simp only [Matrix.mul_assoc], Matrix.trace_mul_comm,
        show b * (y * a * z) = b * y * a * z by simp only [Matrix.mul_assoc]]
    have key : ((N • (a * x * b) - y) * (a * z * b)).trace = ((N • x - b * y * a) * z).trace := by
      simp only [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul, e1, e2]
    rw [← key]; exact hyz _ hw

theorem trace_orthogonality_positive_multiplier {κ : Type} [Fintype κ] [DecidableEq κ] {M : Matrix κ κ ℝ} {N : ℕ}
    (h : 0 < N ∧ ∀ x : Matrix κ κ ℤ, ∃ y, local_parameter ℝ y * M = M * local_parameter ℝ y ∧
      ∀ z, local_parameter ℝ z * M = M * local_parameter ℝ z → ((N • x - y) * z).trace = 0) :
    0 < N ∧ ∀ x : Matrix (κ ⊕ κ) (κ ⊕ κ) ℤ, ∃ y, local_parameter ℝ y * fromBlocks M 0 0 M = fromBlocks M 0 0 M * local_parameter ℝ y ∧
      ∀ z, local_parameter ℝ z * fromBlocks M 0 0 M = fromBlocks M 0 0 M * local_parameter ℝ z → ((N • x - y) * z).trace = 0 := by
  refine ⟨h.1, fun x => ?_⟩
  choose f hf1 hf2 using h.2
  obtain ⟨x1, deformed_anticommutator, cubic_parameter_bound, delta_le_initial_mul_pow_two, rfl⟩ : ∃ a b c d, x = fromBlocks a b c d :=
    ⟨_, _, _, _, (fromBlocks_toBlocks x).symm⟩
  refine ⟨fromBlocks (f x1) (f deformed_anticommutator) (f cubic_parameter_bound) (f delta_le_initial_mul_pow_two), ?_, fun z hz => ?_⟩
  · simp only [local_parameter_relation, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hf1]
  · obtain ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le, four_tuple_coordinates, rfl⟩ : ∃ a b c d, z = fromBlocks a b c d :=
      ⟨_, _, _, _, (fromBlocks_toBlocks z).symm⟩
    simp only [local_parameter_relation, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      fromBlocks_inj] at hz
    obtain ⟨h1, h2, h3, h4⟩ := hz
    rw [fromBlocks_smul, block_matrix_sub_2, fromBlocks_multiply, trace_block_matrix, Matrix.trace_add, Matrix.trace_add,
      hf2 _ _ h1, hf2 _ _ h2, hf2 _ _ h3, hf2 _ _ h4]
    simp


theorem mem_centralizer_bot_iff {h : ℕ} (S : Set (upper_half_plane_relation h ℚ)) (x : upper_half_plane_relation h ℚ) :
    x ∈ MatrixSubmoduleGeometry.transcendental_div_of_algebraic_independent S ((⊥ : Submodule ℚ (upper_half_plane_relation h ℚ)) : Set (upper_half_plane_relation h ℚ)) ↔ ∀ y ∈ S, x * y = y * x := by
  simp only [MatrixSubmoduleGeometry.transcendental_div_of_algebraic_independent, Set.mem_ofPred_eq, SetLike.mem_coe, Submodule.mem_bot, sub_eq_zero]

def rational_relation_submodule {h : ℕ} (S : Set (upper_half_plane_relation h ℚ)) : Submodule ℚ (upper_half_plane_relation h ℚ) where
  carrier := MatrixSubmoduleGeometry.transcendental_div_of_algebraic_independent S ((⊥ : Submodule ℚ (upper_half_plane_relation h ℚ)) : Set (upper_half_plane_relation h ℚ))
  add_mem' {x x'} hx hx' := (mem_centralizer_bot_iff S _).2 fun y hy => by
    rw [Matrix.add_mul, Matrix.mul_add, (mem_centralizer_bot_iff S x).1 hx y hy, (mem_centralizer_bot_iff S x').1 hx' y hy]
  zero_mem' := (mem_centralizer_bot_iff S _).2 fun y _ => by rw [Matrix.zero_mul, Matrix.mul_zero]
  smul_mem' c x hx := (mem_centralizer_bot_iff S _).2 fun y hy => by
    rw [Matrix.smul_mul, Matrix.mul_smul, (mem_centralizer_bot_iff S x).1 hx y hy]

theorem derivation_residue_set_mono_1 {h : ℕ} {a b : SiegelGeometry.Lie h} (hle : a ≤ b) : SiegelGeometry.derivation_residue_set a ≤ SiegelGeometry.derivation_residue_set b := by
  unfold SiegelGeometry.derivation_residue_set SiegelGeometry.real_span_of_rational_matrices
  exact Submodule.span_mono (Set.image_mono (SetLike.coe_subset_coe.2 hle))

theorem real_matrix_commutes_with_valuation {h : ℕ} {τ : WittCoordinateLift h} (hτ : τ ∈ exi_130 h) (x : upper_half_plane_relation h ℚ) :
    x ∈ rational_relation_submodule (SiegelGeometry.subobject_of_weighted_submodule τ : Set (upper_half_plane_relation h ℚ)) ↔ SiegelGeometry.toR x * complex_of_rooted_direction_system τ = complex_of_rooted_direction_system τ * SiegelGeometry.toR x := by
  obtain ⟨-, -, -, center_eq_comap_1, hmt⟩ := SiegelGeometry.exponential_coordinate_list_holds h
  obtain ⟨𝔷, h_arg_405, h_arg_11634⟩ := center_eq_comap_1 {x}
  obtain ⟨hadm, stable_subspace_of_commuting_span⟩ := hmt τ hτ
  refine ⟨fun hx => ?_, fun hx => (mem_centralizer_bot_iff _ x).2 fun y hy => ?_⟩
  · have hle : SiegelGeometry.subobject_of_weighted_submodule τ ≤ 𝔷 := fun y hy => (h_arg_405 y).2 fun B hB => by
      rw [Set.mem_singleton_iff.1 hB]; exact ((mem_centralizer_bot_iff _ x).1 hx y hy).symm
    exact ((h_arg_11634 (complex_of_rooted_direction_system τ)).1 (derivation_residue_set_mono_1 hle hadm.2.2) x (Set.mem_singleton x)).symm
  · have hcx : complex_of_rooted_direction_system τ ∈ SiegelGeometry.derivation_residue_set 𝔷 := (h_arg_11634 (complex_of_rooted_direction_system τ)).2 fun B hB => by
      rw [Set.mem_singleton_iff.1 hB]; exact hx.symm
    exact ((h_arg_405 y).1 (stable_subspace_of_commuting_span 𝔷 hcx hy) x (Set.mem_singleton x)).symm

theorem projective_point_field_condition_mono_1 {ι : Type} [Fintype ι] [DecidableEq ι] {U : Set (Matrix ι ι ℚ)} {A B : ℝ}
    (h : MatrixSubmoduleGeometry.projective_point_field_condition U A) (hAB : A ≤ B) : MatrixSubmoduleGeometry.projective_point_field_condition U B := by
  intro x hx
  refine Submodule.span_mono ?_ (h hx)
  rintro y ⟨hy, z, hz, hb⟩
  exact ⟨hy, z, hz, fun i k => (hb i k).trans hAB⟩

theorem to_real_eq_local_parameter {h : ℕ} (z : upper_half_plane_relation h ℤ) : SiegelGeometry.toR (MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le z) = local_parameter ℝ z := by
  ext i k; simp [SiegelGeometry.toR, MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le]

theorem to_real_int_matrix {h : ℕ} (z : upper_half_plane_relation h ℤ) : SiegelGeometry.toR (SiegelGeometry.exists_derivation_over_algebraic_extension z) = local_parameter ℝ z := by
  ext i k; simp [SiegelGeometry.toR, SiegelGeometry.exists_derivation_over_algebraic_extension]

theorem determinant_bound_sub_smul {h : ℕ} (N : ℕ) (x B : upper_half_plane_relation h ℤ) :
    MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le (N • x - B) = (N : ℚ) • MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le x - MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le B := by
  ext i k
  simp only [MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply]
  simp

theorem cast_neg_symplectic_matrix {h : ℕ} : (-Matrix.J (Fin h) ℤ).map (Int.cast : ℤ → ℝ) = -Matrix.J (Fin h) ℝ := by
  rw [Matrix.map_neg _ Int.cast_neg, Matrix.J, Matrix.J, fromBlocks_map, Matrix.map_zero _ Int.cast_zero,
    Matrix.map_neg _ Int.cast_neg, Matrix.map_one _ Int.cast_zero Int.cast_one]

theorem neg_symplectic_matrix_relation {h : ℕ} {τ : WittCoordinateLift h} (hτ : τ ∈ exi_130 h) :
    TorsionPoints_1.PositiveTraceInvolution (fun _ => (1 : compatible_residues)) (DerivationEmbeddingInvariance.theta_relations_of_matrix (-complex_of_rooted_direction_system τ)) (-Matrix.J (Fin h) ℤ) := by
  obtain ⟨hsq, commuting_matrix_polynomial_relation, hpos, -⟩ := (SiegelGeometry.coefficient_norm_estimate h).1 τ hτ
  refine ⟨?_, ⟨?_, ?_⟩, fun s => ?_⟩
  · show -complex_of_rooted_direction_system τ * -complex_of_rooted_direction_system τ = -1
    rw [neg_mul_neg]; exact hsq
  · rw [Matrix.transpose_neg, Matrix.J_transpose]
  · show ((-complex_of_rooted_direction_system τ)ᵀ * (-Matrix.J (Fin h) ℤ).map (Int.cast : ℤ → ℝ)).PosDef
    have e : (complex_of_rooted_direction_system τ)ᵀ * Matrix.J (Fin h) ℝ = SiegelGeometry.finite_type_of_open_fiber_point τ := by
      rw [SiegelGeometry.finite_type_of_open_fiber_point]; exact eq_neg_of_add_eq_zero_left commuting_matrix_polynomial_relation
    rw [cast_neg_symplectic_matrix, Matrix.transpose_neg, neg_mul_neg, e]; exact hpos
  · simp [DerivationEmbeddingInvariance.theta_relations_of_matrix]

theorem rational_relation_submodule_inclusion {h : ℕ} {τ : WittCoordinateLift h} (adj : residue_ring_matrix_condition) (hτ : τ ∈ exi_130 h) :
    MatrixSubmoduleGeometry.rational_matrix_set_condition (rational_relation_submodule (SiegelGeometry.subobject_of_weighted_submodule τ : Set (upper_half_plane_relation h ℚ)) : Set (upper_half_plane_relation h ℚ)) := by
  intro x hx h_loc_2977
  obtain ⟨m, B, hm, hB⟩ := MatrixSubmoduleGeometry.Z.eval_weighted_homogeneous_scale x
  have h_loc_21158 := (adj Unit (power_series_order_ideal h) (DerivationEmbeddingInvariance.theta_relations_of_matrix (-complex_of_rooted_direction_system τ)) (fun _ => 1) (-Matrix.J (Fin h) ℤ) ⊥ (neg_symplectic_matrix_relation hτ)).2
  have hxc := (real_matrix_commutes_with_valuation hτ x).1 hx
  have h_loc_14058 : local_parameter ℝ B = (m : ℝ) • SiegelGeometry.toR x := by
    rw [← to_real_eq_local_parameter, hB]; ext i k; simp [SiegelGeometry.toR]
  have weight_le : B ∈ Hom (DerivationEmbeddingInvariance.theta_relations_of_matrix (-complex_of_rooted_direction_system τ)) (DerivationEmbeddingInvariance.theta_relations_of_matrix (-complex_of_rooted_direction_system τ)) ⊥ := by
    rw [stabilizer_trivial_iff_commute]
    show local_parameter ℝ B * -complex_of_rooted_direction_system τ = -complex_of_rooted_direction_system τ * local_parameter ℝ B
    rw [h_loc_14058, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, Matrix.neg_mul, hxc]
  have h_mem_1702 : ∀ z ∈ Hom (DerivationEmbeddingInvariance.theta_relations_of_matrix (-complex_of_rooted_direction_system τ)) (DerivationEmbeddingInvariance.theta_relations_of_matrix (-complex_of_rooted_direction_system τ)) ⊥, (B * z).trace = 0 := by
    intro z hz
    rw [stabilizer_trivial_iff_commute] at hz
    have hz' : MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le z ∈ rational_relation_submodule (SiegelGeometry.subobject_of_weighted_submodule τ : Set (upper_half_plane_relation h ℚ)) :=
      (real_matrix_commutes_with_valuation hτ _).2 (by rw [to_real_eq_local_parameter]; exact commute_of_commute_neg hz)
    have : (((B * z).trace : ℤ) : ℚ) = 0 := by
      rw [← MatrixSubmoduleGeometry.Z.trace_mul_cast, hB, Matrix.smul_mul, Matrix.trace_smul, h_loc_2977 _ hz', smul_zero]
    exact_mod_cast this
  have hB0 := h_loc_21158 B weight_le h_mem_1702
  subst hB0
  have h0 : (m : ℚ) • x = 0 := by rw [← hB]; ext i k; simp [MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le]
  exact (smul_eq_zero.1 h0).resolve_left hm

theorem padic_presentation_arithmetic_action {ι : Type} [Fintype ι] [DecidableEq ι] {h : ℕ} {τ : WittCoordinateLift h} {j : Matrix ι ι ℝ}
    (hτ : τ ∈ exi_130 h) (hf : padic_presentation_condition j τ) (γ : SiegelGeometry.GermExpressionBound h) : padic_presentation_condition j (SiegelGeometry.arithmeticAction_1 γ.1 τ) := by
  obtain ⟨a, b, hba, ha, hb⟩ := hf
  obtain ⟨hact, commuting_matrix_polynomial_relation, -, hα⟩ := SiegelGeometry.nondegenerate_matrix_conditions_hold h
  have h1 : (γ⁻¹).1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
  have hgi : local_parameter ℝ (γ⁻¹).1 * local_parameter ℝ γ.1 = 1 := by rw [← local_parameter_mul, h1, local_parameter_one_1]
  have h_loc_19695 : ∀ {μ : Type} (Y : Matrix (power_series_order_ideal h) μ ℝ), local_parameter ℝ (γ⁻¹).1 * (local_parameter ℝ γ.1 * Y) = Y := by
    intro μ Y; rw [← Matrix.mul_assoc, hgi, Matrix.one_mul]
  have hcx : complex_of_rooted_direction_system (SiegelGeometry.arithmeticAction_1 γ.1 τ) = local_parameter ℝ γ.1 * complex_of_rooted_direction_system τ * local_parameter ℝ (γ⁻¹).1 := by
    have := ((hα _ (commuting_matrix_polynomial_relation γ).1).2 τ hτ).2.1
    rw [← hact] at this
    rw [this, to_real_int_matrix, Matrix.inv_eq_left_inv hgi]
  refine ⟨γ.1 * a, b * (γ⁻¹).1, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (γ⁻¹).1, h1, Matrix.one_mul, hba]
  · rw [local_parameter_mul, Matrix.mul_assoc, ha, hcx]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, h_loc_19695]
  · calc local_parameter ℝ (b * (γ⁻¹).1) * -complex_of_rooted_direction_system (SiegelGeometry.arithmeticAction_1 γ.1 τ) = -(local_parameter ℝ b * (complex_of_rooted_direction_system τ * local_parameter ℝ (γ⁻¹).1)) := by
          rw [local_parameter_mul, hcx]; simp only [Matrix.mul_neg, Matrix.mul_assoc, h_loc_19695]
      _ = local_parameter ℝ b * -complex_of_rooted_direction_system τ * local_parameter ℝ (γ⁻¹).1 := by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = j * local_parameter ℝ (b * (γ⁻¹).1) := by rw [hb, local_parameter_mul, Matrix.mul_assoc]

theorem exists_quartic_duplication_matrix {h R X : ℕ} {τ : WittCoordinateLift h} (adj : residue_ring_matrix_condition) (num : finite_fiber_closure) (hR : ContainsSpecialLinear_1 R) (h4 : 4 * h ≤ R)
    (hτ : τ ∈ exi_130 h) (hc : TorsionPoints_1.Core τ X) : ∃ N ≤ exists_uniform_valuation_bound_of_is_algebraic 4 R X, (0 < N ∧ ∀ x : Matrix (power_series_order_ideal h) (power_series_order_ideal h) ℤ, ∃ y,
      local_parameter ℝ y * -complex_of_rooted_direction_system τ = -complex_of_rooted_direction_system τ * local_parameter ℝ y ∧
        ∀ z, local_parameter ℝ z * -complex_of_rooted_direction_system τ = -complex_of_rooted_direction_system τ * local_parameter ℝ z → ((N • x - y) * z).trace = 0) := by
  have hcard : Fintype.card (power_series_order_ideal h) ≤ R := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have key := real_matrix_commutes_with_valuation hτ
  have eval2_smul_of_is_homogeneous : MatrixSubmoduleGeometry.projective_point_field_condition (rational_relation_submodule (SiegelGeometry.subobject_of_weighted_submodule τ : Set (upper_half_plane_relation h ℚ)) : Set (upper_half_plane_relation h ℚ)) (exists_uniform_valuation_bound_of_is_algebraic 2 R X : ℝ) := by
    obtain ⟨c2, nor_101, H2⟩ := MatrixSubmoduleGeometry.Z.matrix_condition_of_maximal_difference MatrixSubmoduleGeometry.intertwine_and_conjugate_hom (power_series_order_ideal h) R hR hcard
    have hbot : MatrixSubmoduleGeometry.projective_point_field_condition ((⊥ : Submodule ℚ (upper_half_plane_relation h ℚ)) : Set (upper_half_plane_relation h ℚ)) (X : ℝ) := by
      intro x hx
      rw [SetLike.mem_coe, Submodule.mem_bot] at hx
      rw [hx]; exact Submodule.zero_mem _
    have h2 := ((H2 X (Nat.cast_nonneg X)).2.2 (SiegelGeometry.subobject_of_weighted_submodule τ).toSubmodule ⊥ hc.2 hbot).2.2
    refine projective_point_field_condition_mono_1 h2 ?_
    have : (X + 2) ^ c2 ≤ exists_uniform_valuation_bound_of_is_algebraic 2 R X := by
      show (X + 2) ^ c2 ≤ (X + 2) ^ PolynomialMatrix_4.E 2 R
      exact Nat.pow_le_pow_right (by omega) nor_101
    exact_mod_cast this
  have hnd := rational_relation_submodule_inclusion adj hτ
  obtain ⟨c1, hc1, H1⟩ := MatrixSubmoduleGeometry.Z.matrix_field_condition_holds_1 (power_series_order_ideal h) R hR hcard
  obtain ⟨N, hD, h_le_6503⟩ :=
    (H1 (rational_relation_submodule (SiegelGeometry.subobject_of_weighted_submodule τ : Set (upper_half_plane_relation h ℚ))) (exists_uniform_valuation_bound_of_is_algebraic 2 R X : ℝ) (Nat.cast_nonneg _) eval2_smul_of_is_homogeneous).2 hnd
  have hN : N ≤ exists_uniform_valuation_bound_of_is_algebraic 4 R X := by
    have h0 : (exists_uniform_valuation_bound_of_is_algebraic 2 R X + 2) ^ c1 ≤ exists_uniform_valuation_bound_of_is_algebraic 1 R (exists_uniform_valuation_bound_of_is_algebraic 2 R X) := by
      show (exists_uniform_valuation_bound_of_is_algebraic 2 R X + 2) ^ c1 ≤ (exists_uniform_valuation_bound_of_is_algebraic 2 R X + 2) ^ PolynomialMatrix_4.E 1 R
      exact Nat.pow_le_pow_right (by omega) hc1
    have h1 : (N : ℝ) ≤ (exists_uniform_valuation_bound_of_is_algebraic 1 R (exists_uniform_valuation_bound_of_is_algebraic 2 R X) : ℝ) := h_le_6503.trans (by exact_mod_cast h0)
    have h_loc_21736 : N ≤ exists_uniform_valuation_bound_of_is_algebraic 1 R (exists_uniform_valuation_bound_of_is_algebraic 2 R X) := by exact_mod_cast h1
    exact h_loc_21736.trans (num.1 1 2 4 R (exists_uniform_valuation_bound_of_is_algebraic 2 R X) X hR (by norm_num) (by norm_num) le_rfl)
  refine ⟨N, hN, hD.1, fun x => ?_⟩
  obtain ⟨B, hB, scale_eq⟩ := hD.2 x
  refine ⟨B, commute_neg_right (by rw [← to_real_eq_local_parameter]; exact (key _).1 hB), fun z hz => ?_⟩
  have hz' : MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le z ∈ rational_relation_submodule (SiegelGeometry.subobject_of_weighted_submodule τ : Set (upper_half_plane_relation h ℚ)) :=
    (key _).2 (by rw [to_real_eq_local_parameter]; exact commute_of_commute_neg hz)
  have : ((((N • x - B) * z).trace : ℤ) : ℚ) = 0 := by
    rw [← MatrixSubmoduleGeometry.Z.trace_mul_cast, determinant_bound_sub_smul]; exact scale_eq _ hz'
  exact_mod_cast this

end TorsionPoints_1.P.witt_matrix_condition

open Matrix TorsionPoints_1 TorsionPoints_1.P.witt_matrix_condition
open SiegelGeometry (complex_of_rooted_direction_system)

theorem TorsionPoints_1.P.proj_comp_smul_add (adj : TorsionPoints_1.residue_ring_matrix_condition) (num : TorsionPoints_1.finite_fiber_closure) : TorsionPoints_1.modular_matrix_condition_3 := by
  intro ι _ _ h R X τ j hR h4 hfac hτ
  refine ⟨fun γ => padic_presentation_arithmetic_action hτ hfac γ, fun hc => ?_⟩
  obtain ⟨N, hN, hP⟩ := exists_quartic_duplication_matrix adj num hR h4 hτ hc
  obtain ⟨a, b, hba, ha, hb⟩ := hfac
  have hb' : -(local_parameter ℝ b * complex_of_rooted_direction_system τ) = j * local_parameter ℝ b := by rw [← Matrix.mul_neg]; exact hb
  refine ⟨N, hN, (exists_local_parameter_approximation _ N).2 (local_parameter_intertwining a b hba ha hb hP), (exists_local_parameter_approximation _ N).2 ?_⟩
  exact local_parameter_intertwining (j := fromBlocks j 0 0 (-complex_of_rooted_direction_system τ)) (M := fromBlocks (-complex_of_rooted_direction_system τ) 0 0 (-complex_of_rooted_direction_system τ))
    (fromBlocks a 0 0 1) (fromBlocks b 0 0 1) (by simp [fromBlocks_multiply, hba])
    (by rw [local_parameter_relation]; simp [fromBlocks_multiply, ha])
    (by rw [local_parameter_relation]; simp [fromBlocks_multiply, hb]) (trace_orthogonality_positive_multiplier hP)
