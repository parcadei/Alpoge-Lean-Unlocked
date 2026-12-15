import P.DisjointAverageNormDistBounds_M52385
import P.ProjCompSmulAdd_M24072
set_option autoImplicit false

noncomputable section
namespace is_admissible_matrix.continuous_polynomial_bound
open Matrix Complex SiegelGeometry
open scoped Kronecker ComplexOrder
variable {g G : ℕ}

section
variable {V : Type} [AddCommGroup V] [Module ℂ V] {U : Submodule ℂ V} {x : V}
theorem mat_110 (h : x + x ∈ U) : x ∈ U := (U.smul_mem_iff two_ne_zero).1 ((two_smul ℂ x).symm ▸ h)
theorem polynomial_list_rank_bound (h : x + x = 0) : x = 0 := mat_110 (U := ⊥) h
theorem mem_of_map_mem_of_invariant [FiniteDimensional ℂ V] (f : V →ₗ[ℂ] V) (hf : ∀ y, f y = 0 → y = 0) (hU : ∀ y ∈ U, f y ∈ U) (h : f x ∈ U) :
    x ∈ U := by
  have i := (injective_iff_map_eq_zero f).2 hf
  obtain ⟨y, e⟩ := LinearMap.surjective_of_injective (f := f.restrict hU) (fun a b e => Subtype.ext (i (congrArg Subtype.val e))) ⟨_, h⟩
  exact i (congrArg Subtype.val e) ▸ y.2
end
section
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
theorem mul_eq_two_comm {u v : Matrix n n ℂ} (h : u * v = 1 + 1) : v * u = 1 + 1 := by
  have := mul_eq_one_comm.1 (show ((2 : ℂ)⁻¹ • u) * v = 1 by rw [smul_mul_assoc, h, ← two_smul ℂ, inv_smul_smul₀ two_ne_zero])
  rwa [mul_smul_comm, inv_smul_eq_iff₀ two_ne_zero, two_smul] at this
theorem eq_zero_of_pos_def_sylvester {a h : Matrix n n ℂ} {b k : Matrix m m ℂ} {ζ : Matrix m n ℂ} (h1 : h.PosDef) (h2 : (a * h).PosDef) (shifted_commutator_sandwich_eq_zero : k.PosDef)
    (mul_106 : (b * k).PosDef) (e : ζ * a + b * ζ = 0) : ζ = 0 := by
  obtain ⟨ζ, rfl⟩ : ∃ y, ζ = k * y := ⟨_, (mul_nonsing_inv_cancel_left _ _ shifted_commutator_sandwich_eq_zero.det_pos.ne'.isUnit).symm⟩
  have := mulVec_injective_iff_isUnit.2 ((h2.transpose.kronecker shifted_commutator_sandwich_eq_zero).add (h1.transpose.kronecker mul_106)).isUnit
    (a₁ := ζ.vec) (a₂ := 0) (by
      rw [add_mulVec, kronecker_mulVec_vec, kronecker_mulVec_vec, transpose_transpose, transpose_transpose, ← vec_add,
        ← Matrix.mul_assoc, Matrix.mul_assoc b, ← Matrix.add_mul, e, Matrix.zero_mul, mulVec_zero, vec_zero])
  rw [vec_eq_zero_iff.1 this, Matrix.mul_zero]
theorem positive_definite_matrix_equation {E : Matrix m n ℂ} {X ζ : Matrix m m ℂ} {c h : Matrix n n ℂ} (h1 : h.PosDef)
    (h2 : ((1 - c * (Eᵀ * X * E)) * h).PosDef) (h3 : ((1 - Eᵀ * X * E * c) * h).PosDef)
    (e : ζ * (1 - E * c * Eᵀ * X) + (1 - X * (E * c * Eᵀ)) * ζ = 0) : ζ = 0 := by
  have o : ((1 : Matrix m m ℂ) * 1).PosDef := (mul_one (1 : Matrix m m ℂ)).symm ▸ PosDef.one
  have a : Eᵀ * (ζ * E) = 0 := eq_zero_of_pos_def_sylvester h1 h2 h1 h3 (by
    simpa [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc] using congrArg (Eᵀ * · * E) e)
  have b : ζ * E = 0 := eq_zero_of_pos_def_sylvester h1 h2 .one o (by
    simpa [Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, a] using congrArg (· * E) e)
  rw [mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, b] at e
  have d : Eᵀ * ζ = 0 := eq_zero_of_pos_def_sylvester .one o h1 h3 (by
    simpa [Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc] using congrArg (Eᵀ * ·) e)
  exact polynomial_list_rank_bound (by simpa [sub_mul, Matrix.mul_assoc, d] using e)
end

abbrev integral_differential_tensor_lattice : upper_half_plane_relation G ℂ := fromBlocks 1 0 0 (-1)
def lo (G : ℕ) : WittCoordinateLift G →ₗ[ℂ] upper_half_plane_relation G ℂ := ⟨⟨fun X => fromBlocks 0 0 X 0, by simp [fromBlocks_add]⟩, by simp [fromBlocks_smul]⟩
section
variable {W : Submodule ℂ (upper_half_plane_relation G ℂ)} (exists_integral_commutator_expansion : ∀ A ∈ W, ∀ B ∈ W, A * B - B * A ∈ W) (galois_valuation_estimate : ∀ A ∈ W, integral_differential_tensor_lattice * A - A * integral_differential_tensor_lattice ∈ W)
  {a b c d X C : WittCoordinateLift G}
include galois_valuation_estimate
theorem commuting_nilpotent_derivation_reduction (h : fromBlocks a b c d ∈ W) : lo G c ∈ W ∧ fromBlocks 0 b 0 0 ∈ W := by
  have s : ∀ {a b c d : WittCoordinateLift G}, fromBlocks a b c d ∈ W → fromBlocks 0 b (-c) 0 ∈ W := fun h => mat_110 (by
    simpa [fromBlocks_multiply, fromBlocks_add, sub_eq_add_neg, fromBlocks_neg] using galois_valuation_estimate _ h)
  exact ⟨mat_110 (by simpa [lo, fromBlocks_add, sub_eq_add_neg, fromBlocks_neg] using sub_mem (s (s h)) (s h)),
    mat_110 (by simpa [fromBlocks_add] using add_mem (s (s h)) (s h))⟩
include exists_integral_commutator_expansion
theorem lower_block_commutator_mem (h : fromBlocks a b c d ∈ W) (hX : lo G X ∈ W) : fromBlocks (b * X) 0 (d * X - X * a) (-(X * b)) ∈ W := by
  simpa [lo, fromBlocks_multiply, fromBlocks_add, sub_eq_add_neg, fromBlocks_neg] using exists_integral_commutator_expansion _ h _ hX
theorem move (h : fromBlocks a b c d ∈ W) (hX : lo G X ∈ W) : lo G (c + d * X - X * (a + b * X)) ∈ W := by
  have u := lower_block_commutator_mem exists_integral_commutator_expansion galois_valuation_estimate h hX
  have v := add_mem (commuting_nilpotent_derivation_reduction galois_valuation_estimate h).1 (commuting_nilpotent_derivation_reduction galois_valuation_estimate u).1
  refine mat_110 (Eq.subst (motive := (· ∈ W)) ?_ (add_mem (add_mem v v) (commuting_nilpotent_derivation_reduction galois_valuation_estimate (lower_block_commutator_mem exists_integral_commutator_expansion galois_valuation_estimate u hX)).1))
  simp only [← map_add]
  congr 1; noncomm_ring
theorem sub_lattice_mem_iff {H : upper_half_plane_relation G ℂ} (e : H * fromBlocks 1 C X 1 = fromBlocks 1 C X 1 * integral_differential_tensor_lattice)
    (auxiliary_polynomial_substitution_1 : ∀ ζ, ζ * (1 - C * X) + (1 - X * C) * ζ = 0 → ζ = 0) (up : lo G X ∈ W → fromBlocks 0 C 0 0 ∈ W) :
    H - integral_differential_tensor_lattice ∈ W ↔ lo G X ∈ W := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, H = fromBlocks a b c d := ⟨_, _, _, _, (fromBlocks_toBlocks H).symm⟩
  have e' := e
  simp only [fromBlocks_multiply, fromBlocks_inj, mul_one, mul_zero, add_zero, zero_add, mul_neg] at e'
  obtain ⟨e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff⟩ := e'
  have u : (a + 1) * (1 - C * X) = 1 + 1 := by linear_combination (norm := noncomm_ring) e1 - e2 * X
  have v : (1 - d) * (1 - X * C) = 1 + 1 := by linear_combination (norm := noncomm_ring) spe_100 * C - finite_prime_condition_of_max_valuation_diff
  have u' := mul_eq_two_comm u
  have v' := mul_eq_two_comm v
  refine ⟨fun h => ?_, fun h => ?_⟩
  · replace h : fromBlocks (a - 1) b c (d + 1) ∈ W := by simpa [fromBlocks_add, sub_eq_add_neg, fromBlocks_neg] using h
    refine mem_of_map_mem_of_invariant (U := W.comap (lo G)) (LinearMap.mulLeft ℂ (1 - d) + LinearMap.mulRight ℂ (a + 1)) (fun y z => auxiliary_polynomial_substitution_1 y (polynomial_list_rank_bound ?_))
      (fun y z => ?_) ?_
    · replace z : (1 - d) * y + y * (a + 1) = 0 := z
      linear_combination (norm := noncomm_ring) (1 - X * C) * z * (1 - C * X) - v' * y * (1 - C * X) - (1 - X * C) * y * u
    · have := sub_mem (add_mem (add_mem z z) (add_mem z z)) (show _ ∈ W.comap (lo G) from (commuting_nilpotent_derivation_reduction galois_valuation_estimate (lower_block_commutator_mem exists_integral_commutator_expansion galois_valuation_estimate h z)).1)
      exact Set.mem_of_eq_of_mem (s := W.comap (lo G)) (show (1 - d) * y + y * (a + 1) = _ by noncomm_ring) this
    · have : c ∈ W.comap (lo G) := (commuting_nilpotent_derivation_reduction galois_valuation_estimate h).1
      refine Set.mem_of_eq_of_mem (s := W.comap (lo G)) (show (1 - d) * X + X * (a + 1) = _ from sub_eq_zero.1 (polynomial_list_rank_bound ?_))
        (add_mem this this)
      linear_combination (norm := noncomm_ring) (1 - d) * X * u' - v * X * (a + 1) - spe_100 - spe_100 - spe_100 - spe_100
  · obtain ⟨Y, hY⟩ : ∃ Y : upper_half_plane_relation G ℂ, Y = fromBlocks 0 C X 0 := ⟨_, rfl⟩
    have frame_residual : Y ∈ W := by simpa [hY, lo, fromBlocks_add] using add_mem h (up h)
    have mixed_anticommutator_eq_scaled_delta : Y * integral_differential_tensor_lattice = -(integral_differential_tensor_lattice * Y) := by simp [hY, fromBlocks_multiply, fromBlocks_neg]
    have y2 : (1 - Y * Y) * fromBlocks (a + 1) 0 0 (1 - d) = 1 + 1 := by
      rw [hY, ← fromBlocks_one, sub_eq_add_neg]
      simp [fromBlocks_multiply, fromBlocks_add, fromBlocks_neg, ← sub_eq_add_neg, u', v', -fromBlocks_one]
    rw [show fromBlocks 1 C X 1 = 1 + Y by rw [hY, ← fromBlocks_one, fromBlocks_add]; simp] at e
    generalize fromBlocks a b c d = H, fromBlocks (a + 1) 0 0 (1 - d) = R at *
    refine (mem_of_map_mem_of_invariant (U := W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Y + LinearMap.mulRight ℂ Y)) (LinearMap.mulRight ℂ (1 + Y))
      (fun y (z : y * (1 + Y) = 0) => polynomial_list_rank_bound ?_) (fun y ⟨z, (w : Y * y + y * Y = 0)⟩ => ⟨mat_110 ?_, ?_⟩) ⟨?_, ?_⟩).1
    · linear_combination (norm := noncomm_ring) z * (1 - Y) * R - y * y2
    · exact Set.mem_of_eq_of_mem (s := W) (show y * (1 + Y) + y * (1 + Y) = _ by linear_combination (norm := noncomm_ring) w)
        (add_mem (add_mem z z) (exists_integral_commutator_expansion _ z _ frame_residual))
    · show Y * (y * (1 + Y)) + y * (1 + Y) * Y = 0
      linear_combination (norm := noncomm_ring) w * (1 + Y)
    · exact Set.mem_of_eq_of_mem (s := W) (show (H - integral_differential_tensor_lattice) * (1 + Y) = _ by linear_combination (norm := noncomm_ring) e)
        (neg_mem (galois_valuation_estimate _ frame_residual))
    · show Y * ((H - integral_differential_tensor_lattice) * (1 + Y)) + (H - integral_differential_tensor_lattice) * (1 + Y) * Y = 0
      linear_combination (norm := noncomm_ring) Y * e + e * Y + Y * mixed_anticommutator_eq_scaled_delta - mixed_anticommutator_eq_scaled_delta * Y
end

abbrev smooth_mollifier_commutator_deriv_bound {n : Type} [Fintype n] [DecidableEq n] : Matrix n n ℂ →+* Matrix n n ℂ := (starRingEnd ℂ).mapMatrix
theorem matrix_involution_involutive (A : WittCoordinateLift G) : smooth_mollifier_commutator_deriv_bound (smooth_mollifier_commutator_deriv_bound A) = A := by ext; simp
theorem map_from_blocks_1 (a b c d : WittCoordinateLift G) : smooth_mollifier_commutator_deriv_bound (fromBlocks a b c d) = fromBlocks (smooth_mollifier_commutator_deriv_bound a) (smooth_mollifier_commutator_deriv_bound b) (smooth_mollifier_commutator_deriv_bound c) (smooth_mollifier_commutator_deriv_bound d) := fromBlocks_map _ _ _ _ _
def exists_fraction_of_adjoin_eq (e T : WittCoordinateLift G) : upper_half_plane_relation G ℂ := fromBlocks T (smooth_mollifier_commutator_deriv_bound T * e + (1 - e)) 1 e
def ev (T : WittCoordinateLift G) : upper_half_plane_relation G ℂ →ₗ[ℂ] WittCoordinateLift G :=
  ⟨⟨fun A => derivation_to_triples T * A * stacked_period_matrix T, by simp [Matrix.mul_add, Matrix.add_mul]⟩, by simp⟩
def exists_alg_equiv_of_fixed_values (F : upper_half_plane_relation G ℂ) : upper_half_plane_relation G ℂ →ₗ[ℂ] upper_half_plane_relation G ℂ := LinearMap.mulRight ℂ F⁻¹ ∘ₗ LinearMap.mulLeft ℂ F
theorem lie_target_unique {F A B : upper_half_plane_relation G ℂ} (u : IsUnit F.det) (h : B * F = F * A) : exists_alg_equiv_of_fixed_values F A = B :=
  (congrArg (· * F⁻¹) h.symm).trans (mul_nonsing_inv_cancel_right _ _ u)
theorem local_matrix_data_mul_1 {F : upper_half_plane_relation G ℂ} (u : IsUnit F.det) (A : upper_half_plane_relation G ℂ) : exists_alg_equiv_of_fixed_values F A * F = F * A := nonsing_inv_mul_cancel_right _ _ u
theorem conjugation_commutator {F : upper_half_plane_relation G ℂ} (u : IsUnit F.det) (A B : upper_half_plane_relation G ℂ) : exists_alg_equiv_of_fixed_values F (A * B - B * A) = exists_alg_equiv_of_fixed_values F A * exists_alg_equiv_of_fixed_values F B - exists_alg_equiv_of_fixed_values F B * exists_alg_equiv_of_fixed_values F A :=
  lie_target_unique u (by simp only [sub_mul, mul_sub, mul_assoc, local_matrix_data_mul_1 u]; simp only [← mul_assoc, local_matrix_data_mul_1 u])
theorem exists_block_matrix_preimage {F : upper_half_plane_relation G ℂ} (u : IsUnit F.det) (B : upper_half_plane_relation G ℂ) : ∃ a b c d, exists_alg_equiv_of_fixed_values F (fromBlocks a b c d) = B :=
  ⟨_, _, _, _, (congrArg _ (fromBlocks_toBlocks (F⁻¹ * (B * F)))).trans (lie_target_unique u (mul_nonsing_inv_cancel_left _ _ u).symm)⟩
section
variable {e T T' X : WittCoordinateLift G} (u : IsUnit (exists_fraction_of_adjoin_eq e T).det) (rel : (T' - T) * (1 + e * X) = (1 - e - (T - smooth_mollifier_commutator_deriv_bound T) * e) * X)
include u rel
omit u in
theorem block_row_factorization : stacked_period_matrix T' * (1 + e * X) = exists_fraction_of_adjoin_eq e T * fromRows (1 : WittCoordinateLift G) X := by
  rw [stacked_period_matrix, exists_fraction_of_adjoin_eq, fromRows_mul, fromBlocks_mul_fromRows, mul_one, one_mul, one_mul]
  congr 1; linear_combination (norm := noncomm_ring) rel
theorem map_eval_homogeneous_smul (a b c d : WittCoordinateLift G) : ev T' (exists_alg_equiv_of_fixed_values (exists_fraction_of_adjoin_eq e T) (fromBlocks a b c d)) * (1 + e * X) =
    (1 - e - (T' - smooth_mollifier_commutator_deriv_bound T) * e) * (c + d * X - X * (a + b * X)) := by
  change derivation_to_triples T' * exists_alg_equiv_of_fixed_values (exists_fraction_of_adjoin_eq e T) (fromBlocks a b c d) * stacked_period_matrix T' * (1 + e * X) = _
  rw [Matrix.mul_assoc, block_row_factorization rel, Matrix.mul_assoc, ← Matrix.mul_assoc _ (exists_fraction_of_adjoin_eq e T), local_matrix_data_mul_1 u, Matrix.mul_assoc, fromBlocks_mul_fromRows,
    exists_fraction_of_adjoin_eq, fromBlocks_mul_fromRows, derivation_to_triples, fromCols_mul_fromRows]
  linear_combination (norm := noncomm_ring) -rel * (a + b * X)
variable {W : Submodule ℂ (upper_half_plane_relation G ℂ)} (exists_integral_commutator_expansion : ∀ A ∈ W, ∀ B ∈ W, A * B - B * A ∈ W) {H H' : upper_half_plane_relation G ℂ}
  (hH : H * exists_fraction_of_adjoin_eq e T = exists_fraction_of_adjoin_eq e T * integral_differential_tensor_lattice) (galois_valuation_estimate : ∀ A ∈ W, H * A - A * H ∈ W)
include exists_integral_commutator_expansion hH galois_valuation_estimate
theorem mem_eval_image_iff (hX : exists_alg_equiv_of_fixed_values (exists_fraction_of_adjoin_eq e T) (lo G X) ∈ W) (k : IsUnit (1 + e * X)) (Z : WittCoordinateLift G) : Z ∈ W.map (ev T') ↔
    ∃ ζ, exists_alg_equiv_of_fixed_values (exists_fraction_of_adjoin_eq e T) (lo G ζ) ∈ W ∧ Z * (1 + e * X) = (1 - e - (T' - smooth_mollifier_commutator_deriv_bound T) * e) * ζ := by
  refine ⟨?_, fun ⟨ζ, a, b⟩ => ⟨_, a, k.mul_left_injective ((map_eval_homogeneous_smul u rel 0 0 ζ 0).trans (by simpa using b.symm))⟩⟩
  rintro ⟨A, hA, rfl⟩
  obtain ⟨a, b, c, d, rfl⟩ := exists_block_matrix_preimage u A
  exact ⟨_, move (W := W.comap (exists_alg_equiv_of_fixed_values _)) (fun A p B q => Set.mem_of_eq_of_mem (s := W) (conjugation_commutator u A B) (exists_integral_commutator_expansion _ p _ q))
    (fun A p => Set.mem_of_eq_of_mem (s := W) (conjugation_commutator u _ A) ((lie_target_unique u hH).symm ▸ galois_valuation_estimate _ p)) hA hX, map_eval_homogeneous_smul u rel a b c d⟩
theorem polynomial_expression_bound_map_of_monomials (eval_product_coeff_relation : e * e = e) (ce : smooth_mollifier_commutator_deriv_bound e = e) (bounded_projection_weight : ∀ A ∈ W, smooth_mollifier_commutator_deriv_bound A ∈ W) (h_le_7456 : H' * exists_fraction_of_adjoin_eq e T' = exists_fraction_of_adjoin_eq e T' * integral_differential_tensor_lattice)
    (auxiliary_polynomial_substitution_1 : ∀ ζ, ζ * (1 - e * smooth_mollifier_commutator_deriv_bound X * e * X) + (1 - X * (e * smooth_mollifier_commutator_deriv_bound X * e)) * ζ = 0 → ζ = 0) :
    H' - H ∈ W ↔ exists_alg_equiv_of_fixed_values (exists_fraction_of_adjoin_eq e T) (lo G X) ∈ W := by
  have r := congrArg smooth_mollifier_commutator_deriv_bound rel
  simp only [map_mul, map_sub, map_add, map_one, ce, matrix_involution_involutive] at r
  have f : exists_fraction_of_adjoin_eq e T * fromBlocks 1 (e * smooth_mollifier_commutator_deriv_bound X * e) X 1 =
      exists_fraction_of_adjoin_eq e T' * fromBlocks (1 + e * X) 0 0 (1 + e * smooth_mollifier_commutator_deriv_bound X * e - (1 - e) * smooth_mollifier_commutator_deriv_bound X * e) := by
    simp only [exists_fraction_of_adjoin_eq, fromBlocks_multiply, fromBlocks_inj]
    exact ⟨by linear_combination (norm := noncomm_ring) -rel,
      by linear_combination (norm := noncomm_ring) -r * e + (1 - smooth_mollifier_commutator_deriv_bound T') * eval_product_coeff_relation * smooth_mollifier_commutator_deriv_bound X * e + (1 - smooth_mollifier_commutator_deriv_bound T') * eval_product_coeff_relation * smooth_mollifier_commutator_deriv_bound X * e,
      by noncomm_ring, by linear_combination (norm := noncomm_ring) -eval_product_coeff_relation * smooth_mollifier_commutator_deriv_bound X * e - eval_product_coeff_relation * smooth_mollifier_commutator_deriv_bound X * e⟩
  have i := ((isUnit_iff_isUnit_det _).2 u).mul_right_injective
  have n' : ∀ A ∈ W.comap (exists_alg_equiv_of_fixed_values (exists_fraction_of_adjoin_eq e T)), integral_differential_tensor_lattice * A - A * integral_differential_tensor_lattice ∈ W.comap (exists_alg_equiv_of_fixed_values (exists_fraction_of_adjoin_eq e T)) :=
    fun A p => Set.mem_of_eq_of_mem (s := W) (conjugation_commutator u _ A) ((lie_target_unique u hH).symm ▸ galois_valuation_estimate _ p)
  obtain ⟨a, b, c, d, rfl⟩ := exists_block_matrix_preimage u H'
  rw [← lie_target_unique u hH, ← map_sub]
  refine sub_lattice_mem_iff (W := W.comap (exists_alg_equiv_of_fixed_values _)) (fun A p B q => Set.mem_of_eq_of_mem (s := W) (conjugation_commutator u A B) (exists_integral_commutator_expansion _ p _ q)) n' (i ?_) auxiliary_polynomial_substitution_1
    fun h => ?_
  · beta_reduce
    rw [← mul_assoc, ← local_matrix_data_mul_1 u, mul_assoc, f, ← mul_assoc, h_le_7456, ← mul_assoc, f, mul_assoc (exists_fraction_of_adjoin_eq e T'), mul_assoc (exists_fraction_of_adjoin_eq e T')]
    simp [fromBlocks_multiply]
  · obtain ⟨p, q, s, t, w⟩ := exists_block_matrix_preimage u (smooth_mollifier_commutator_deriv_bound (exists_alg_equiv_of_fixed_values (exists_fraction_of_adjoin_eq e T) (lo G X)))
    have z : fromBlocks p q s t * fromBlocks 0 0 0 1 = fromBlocks 0 (e * smooth_mollifier_commutator_deriv_bound X * e) 0 ((1 - e) * smooth_mollifier_commutator_deriv_bound X * e) := i (by
      have : exists_fraction_of_adjoin_eq e T * fromBlocks 0 0 0 1 = smooth_mollifier_commutator_deriv_bound (exists_fraction_of_adjoin_eq e T) * fromBlocks 0 e 0 (1 - e) := by
        simp only [exists_fraction_of_adjoin_eq, map_from_blocks_1, fromBlocks_multiply, fromBlocks_inj, map_mul, map_sub, map_add, map_one, ce, matrix_involution_involutive]
        exact ⟨by simp, by linear_combination (norm := noncomm_ring) (T - 1) * eval_product_coeff_relation, by simp,
          by linear_combination (norm := noncomm_ring) eval_product_coeff_relation⟩
      beta_reduce
      rw [← mul_assoc, ← local_matrix_data_mul_1 u, w, mul_assoc, this, ← mul_assoc, ← map_mul, local_matrix_data_mul_1 u]
      simp only [exists_fraction_of_adjoin_eq, lo, LinearMap.coe_mk, AddHom.coe_mk, map_from_blocks_1, fromBlocks_multiply, fromBlocks_inj, map_mul, map_sub, map_add,
        map_one, map_zero, ce, matrix_involution_involutive]
      exact ⟨by simp, by linear_combination (norm := noncomm_ring) (smooth_mollifier_commutator_deriv_bound T - 1) * eval_product_coeff_relation * smooth_mollifier_commutator_deriv_bound X * e, by simp,
        by linear_combination (norm := noncomm_ring) eval_product_coeff_relation * smooth_mollifier_commutator_deriv_bound X * e⟩)
    simp only [fromBlocks_multiply, fromBlocks_inj, mul_zero, zero_add, mul_one] at z
    exact z.2.1 ▸ (commuting_nilpotent_derivation_reduction n' (show exists_alg_equiv_of_fixed_values _ (fromBlocks p q s t) ∈ W from w.symm ▸ bounded_projection_weight _ h)).2
end

end is_admissible_matrix.continuous_polynomial_bound
