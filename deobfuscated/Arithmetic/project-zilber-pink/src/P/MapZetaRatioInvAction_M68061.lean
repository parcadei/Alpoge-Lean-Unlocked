import P.IterateGrowthBounds_M05918
import P.CoefficientNormEstimate_M19542

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.AnalyticMatrixFamily
open Matrix SiegelGeometry
open polynomial_differentiation_condition_1 (eval_ratio_field_descent auxiliary_matrix_minor substitution_intermediate_valuation_condition)
variable {κ ι ν μ R R' : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [CommRing R] [CommRing R'] {g g' m N N' : ℕ}
section
variable {Ψ M M' A A' E E' : Matrix κ κ R} {S T : Matrix (power_series_order_ideal g) κ R} {S' T' : Matrix κ (power_series_order_ideal g) R} {φ φ' : upper_half_plane_relation g R}
def matrix_pair_compatibility_1 (Ψ M M' : Matrix κ κ R) : Prop := Mᵀ * Ψ = Ψ * M'
theorem matrix_pair_compatibility_1.mul (a : matrix_pair_compatibility_1 Ψ M M') (b : matrix_pair_compatibility_1 Ψ A A') : matrix_pair_compatibility_1 Ψ (M * A) (A' * M') := by
  rw [matrix_pair_compatibility_1, transpose_mul, mul_assoc, a, ← mul_assoc, b, mul_assoc]
theorem matrix_pair_compatibility_1.tendsto_of_flat_valuation_transfer : matrix_pair_compatibility_1 Ψ 1 1 := by simp [matrix_pair_compatibility_1]
theorem matrix_pair_compatibility_1.fg_adjoin_and_is_transcendence_basis (a : matrix_pair_compatibility_1 Ψ M M') (b : matrix_pair_compatibility_1 Ψ A A') : matrix_pair_compatibility_1 Ψ (M - A) (M' - A') := by rw [matrix_pair_compatibility_1, transpose_sub, sub_mul, mul_sub, a, b]
theorem matrix_pair_compatibility_1.pow (a : matrix_pair_compatibility_1 Ψ M M') (k : ℕ) : matrix_pair_compatibility_1 Ψ (M ^ k) (M' ^ k) := by
  induction k with
  | zero => exact .tendsto_of_flat_valuation_transfer
  | succ k ih => rw [pow_succ, pow_succ']; exact ih.mul a
theorem compatible_neg_iff_skew_adjoint : matrix_pair_compatibility_1 Ψ M (-M) ↔ Mᵀ * Ψ + Ψ * M = 0 := by rw [matrix_pair_compatibility_1, mul_neg, eq_neg_iff_add_eq_zero]
theorem matrix_pair_compatibility_1.block_diagonal_adjoint {Φ B B' : Matrix ι ι R} (a : matrix_pair_compatibility_1 Ψ M M') (b : Bᵀ * Φ = Φ * B') : (fromBlocks M 0 0 B)ᵀ * fromBlocks Ψ 0 0 (-Φ) =
    fromBlocks Ψ 0 0 (-Φ) * fromBlocks M' 0 0 B' := by simp [fromBlocks_transpose, fromBlocks_multiply, show _ = _ from a, b]
theorem descent_eq_neg_trace (a : matrix_pair_compatibility_1 (J (Fin g) R) φ φ') : eval_ratio_field_descent φ = (φ' * φ).trace := by
  rw [eval_ratio_field_descent, mul_assoc (J (Fin g) R), a, ← mul_assoc, J_squared, neg_mul, neg_mul, one_mul, trace_neg, neg_neg]
theorem eval_ratio_map (f : R →+* R') (φ : upper_half_plane_relation g R) : eval_ratio_field_descent (φ.map f) = f (eval_ratio_field_descent φ) := by
  rw [eval_ratio_field_descent, eval_ratio_field_descent, map_neg, AddMonoidHom.map_trace, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, map_J, transpose_map]
theorem quadratic_invariant_smul (c : R) (φ : upper_half_plane_relation g R) : eval_ratio_field_descent (c • φ) = c ^ 2 * eval_ratio_field_descent φ := by simp [eval_ratio_field_descent, sq, mul_assoc]
theorem trace_block_diagonal (A : Matrix κ κ R) (B : Matrix ι ι R) : (fromBlocks A 0 0 B).trace = A.trace + B.trace := by
  simp [trace, Fintype.sum_sum_type]
variable (Ψ E S S') in
structure OrthogonalTripotentDecomposition : Prop where
  i : S * S' = 1
  e : S' * S = E
  a : S'ᵀ * Ψ = -(J (Fin g) R * S)
  b : Sᵀ * J (Fin g) R = -(Ψ * S')
variable (F : OrthogonalTripotentDecomposition Ψ E S S') (F' : OrthogonalTripotentDecomposition Ψ E' T T')
include F
theorem OrthogonalTripotentDecomposition.map (f : R →+* R') : OrthogonalTripotentDecomposition (Ψ.map f) (E.map f) (S.map f) (S'.map f) :=
  ⟨by rw [← Matrix.map_mul, F.i, Matrix.map_one _ (map_zero f) (map_one f)], by rw [← Matrix.map_mul, F.e],
    by rw [← transpose_map, ← Matrix.map_mul, F.a, Matrix.map_neg _ (map_neg f), Matrix.map_mul, map_J],
    by rw [← transpose_map, ← map_J _ f, ← Matrix.map_mul, F.b, Matrix.map_neg _ (map_neg f), Matrix.map_mul]⟩
theorem OrthogonalTripotentDecomposition.matrix_evaluations_eq_on_domain : S * E = S := by rw [← F.e, ← Matrix.mul_assoc, F.i, Matrix.one_mul]
theorem OrthogonalTripotentDecomposition.r : E * S' = S' := by rw [← F.e, Matrix.mul_assoc, F.i, Matrix.mul_one]
theorem OrthogonalTripotentDecomposition.mul : T * M * S' * (S * A * T') = T * (M * E * A) * T' := by simp only [← F.e, Matrix.mul_assoc]
theorem OrthogonalTripotentDecomposition.trdeg_of_independent_coordinate_polynomials : (S * M * S').trace = (M * E).trace := by rw [trace_mul_cycle, F.e, trace_mul_comm]
theorem OrthogonalTripotentDecomposition.q : S'ᵀ * (Ψ * M * E) * S' = -(J (Fin g) R * (S * M * S')) := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, F.r, Matrix.mul_assoc, ← Matrix.mul_assoc, F.a, Matrix.neg_mul, Matrix.mul_assoc,
    Matrix.mul_assoc]
include F'
theorem OrthogonalTripotentDecomposition.ext : T * M * S' = T * A * S' ↔ E' * M * E = E' * A * E :=
  ⟨fun h => by simpa only [← F.e, ← F'.e, Matrix.mul_assoc] using congrArg (T' * · * S) h, fun h => by
    have := congrArg (T * · * S') h
    simp only [← Matrix.mul_assoc, F'.matrix_evaluations_eq_on_domain] at this
    simpa only [Matrix.mul_assoc, F.r] using this⟩
theorem OrthogonalTripotentDecomposition.exists_spanning_families_of_power_bound (a : matrix_pair_compatibility_1 Ψ M M') : matrix_pair_compatibility_1 (J (Fin g) R) (T * M * S') (S * M' * T') := by
  rw [matrix_pair_compatibility_1, transpose_mul, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, F'.b, Matrix.mul_neg, ← Matrix.mul_assoc Mᵀ, a,
    Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, F.a]
  simp only [Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
theorem OrthogonalTripotentDecomposition.eval_ratio_field_descent (a : matrix_pair_compatibility_1 Ψ M M') : eval_ratio_field_descent (T * M * S') = (M' * E' * M * E).trace := by rw [descent_eq_neg_trace (F.exists_spanning_families_of_power_bound F' a), F'.mul, F.trdeg_of_independent_coordinate_polynomials]
end
open scoped MatrixOrder in
theorem localized_indicator_weight_sub_eq {Ψ w w' M M' : Matrix κ κ ℝ} (h : (Ψ * w).PosDef) (h' : (Ψ * w').PosDef) (c : M * w = w' * M) (a : matrix_pair_compatibility_1 Ψ M M') :
    0 ≤ (M' * M).trace ∧ ((M' * M).trace = 0 → M = 0) := by
  obtain ⟨P, P', i, e⟩ : ∃ P P' : Matrix κ κ ℝ, P * P' = 1 ∧ Ψ * w = Pᵀ * P :=
    let ⟨P, ⟨u, a⟩, b⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 h.isStrictlyPositive
    ⟨P, ↑u⁻¹, a ▸ u.mul_inv, b⟩
  have u : w * P' * (P'ᵀ * Ψ) = 1 := mul_eq_one_comm.1 (by
    rw [mul_assoc, ← mul_assoc Ψ, e, mul_assoc, i, mul_one, ← transpose_mul, i, transpose_one])
  have s := h'.posSemidef.conjTranspose_mul_mul_same (M * P')
  have t : ((M * P')ᴴ * (Ψ * w') * (M * P')).trace = (M' * M).trace := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, show P'ᵀ * Mᵀ * (Ψ * w') * (M * P') = P'ᵀ * (Mᵀ * Ψ) * (w' * M) * P' by
      simp only [mul_assoc], a, ← c, show P'ᵀ * (Ψ * M') * (M * w) * P' = P'ᵀ * Ψ * (M' * M) * (w * P') by simp only [mul_assoc],
      trace_mul_cycle, u, one_mul]
  refine ⟨t ▸ s.trace_nonneg, fun z => ?_⟩
  rw [← mul_one M, ← mul_eq_one_comm.1 i, ← mul_assoc, show M * P' = 0 from Matrix.ext fun k j => by_contra fun n =>
    (h'.dotProduct_mulVec_pos (x := ((M * P') · j)) fun e => n (congrFun e k)).ne' (by
      have := congrFun₂ (s.trace_eq_zero_iff.1 (t.trans z)) j j
      rwa [mul_assoc] at this), zero_mul]
theorem weighted_sum_on_count_fibre {Ψ w w' M M' E : Matrix κ κ ℝ} (h : (Ψ * w).PosDef) (h' : (Ψ * w').PosDef) (c : M * w = w' * M) (a : matrix_pair_compatibility_1 Ψ M M')
    (i : E * E = E) (b : matrix_pair_compatibility_1 Ψ E E) (d : Commute E w) : (M' * M * E).trace ≤ (M' * M).trace := by
  have := (localized_indicator_weight_sub_eq h h' (by rw [mul_assoc, ((Commute.one_left w).sub_left d).eq, ← mul_assoc, c, mul_assoc]) (a.mul (matrix_pair_compatibility_1.tendsto_of_flat_valuation_transfer.fg_adjoin_and_is_transcendence_basis b))).1
  rwa [mul_assoc, trace_mul_comm, mul_assoc, mul_assoc, (IsIdempotentElem.one_sub i).eq, ← mul_assoc, mul_sub, mul_one, trace_sub,
    sub_nonneg] at this
abbrev siegel_lattice_integrality (A : Matrix ν μ ℚ) : Matrix ν μ ℝ := A.map (Rat.castHom ℝ)
abbrev prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (A : Matrix ν μ ℤ) : Matrix ν μ ℚ := A.map (Int.castRingHom ℚ)
theorem siegel_lattice_integrality_injective : Function.Injective (siegel_lattice_integrality : Matrix ν μ ℚ → _) := Matrix.map_injective Rat.cast_injective
theorem integer_matrix_map_injective : Function.Injective (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero : Matrix ν μ ℤ → _) := Matrix.map_injective Int.cast_injective
def Z (A : Matrix ν μ ℚ) : Prop := ∀ i j, A i j ∈ (⊥ : Subring ℚ)
theorem Z.ex {A : Matrix ν μ ℚ} (h : Z A) : ∃ K, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero K = A := by
  choose K k using fun i j => Subring.mem_bot.1 (h i j)
  exact ⟨of K, Matrix.ext k⟩
theorem adjoint_conjugate_bracket_coordinates (K : Matrix ν μ ℤ) : Z (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero K) := fun _ _ => intCast_mem _ _
theorem Z.mul {A : Matrix ν ι ℚ} {B : Matrix ι μ ℚ} (a : Z A) (b : Z B) : Z (A * B) := fun i j =>
  sum_mem fun k _ => mul_mem (a i k) (b k j)
theorem map_zeta_ratio_inv_action : Z (1 : Matrix κ κ ℚ) := fun i j => by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
theorem Z.block_diagonal_adjoint {ν' μ' : Type} {A : Matrix ν μ ℚ} {B : Matrix ν' μ' ℚ} (a : Z A) (b : Z B) : Z (fromBlocks A 0 0 B) := by
  rintro (i | i) (j | j)
  exacts [a i j, zero_mem _, zero_mem _, b i j]
theorem singleton_minor_iff_exists_multiplier {α : Matrix ν μ ℚ} : auxiliary_matrix_minor N α ↔ ∃ q : ℕ, 0 < q ∧ q ≤ N ∧ Z ((q : ℚ) • α) :=
  exists_congr fun q => and_congr_right fun q0 => and_congr_right fun _ => forall₂_congr fun i j => by
    rw [Subring.mem_bot, Matrix.smul_apply, smul_eq_mul]
    refine ⟨fun ⟨k, h⟩ => ⟨(α i j).num * k, by rw [h]; push_cast; rw [← Rat.den_mul_eq_num]; ring⟩, fun ⟨z, h⟩ => ?_⟩
    have : α i j = Rat.divInt z q := by
      rw [Rat.divInt_eq_div, h, Int.cast_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 q0.ne')]
    exact Int.natCast_dvd_natCast.1 (this ▸ Rat.den_dvd z q)
theorem support_bound_mono {α : Matrix ν μ ℚ} (h : auxiliary_matrix_minor N α) (l : N ≤ N') : auxiliary_matrix_minor N' α := h.imp fun _ k => ⟨k.1, k.2.1.trans l, k.2.2⟩
theorem auxiliary_minor_mul {α : Matrix ν ι ℚ} {β : Matrix ι μ ℚ} (h : auxiliary_matrix_minor N α) (k : auxiliary_matrix_minor N' β) : auxiliary_matrix_minor (N * N') (α * β) :=
  let ⟨q, a, b, h⟩ := singleton_minor_iff_exists_multiplier.1 h; let ⟨p, c, d, k⟩ := singleton_minor_iff_exists_multiplier.1 k
  singleton_minor_iff_exists_multiplier.2 ⟨q * p, Nat.mul_pos a c, Nat.mul_le_mul b d, by
    rw [Nat.cast_mul, mul_smul, ← Matrix.mul_smul, ← Matrix.smul_mul]; exact h.mul k⟩
theorem auxiliary_minor_from_blocks {ν' μ' : Type} {α : Matrix ν μ ℚ} {β : Matrix ν' μ' ℚ} (h : auxiliary_matrix_minor N α) (k : Z β) : auxiliary_matrix_minor N (fromBlocks α 0 0 β) :=
  let ⟨q, a, b, h⟩ := singleton_minor_iff_exists_multiplier.1 h
  singleton_minor_iff_exists_multiplier.2 ⟨q, a, b, by rw [fromBlocks_smul, smul_zero, smul_zero]; exact h.block_diagonal_adjoint fun i j => mul_mem (natCast_mem _ q) (k i j)⟩
theorem quadratic_invariant_nonneg_and_definite {τ τ' : WittCoordinateLift g} (h : τ ∈ exi_130 g) (h' : τ' ∈ exi_130 g) {M : upper_half_plane_relation g ℚ} (c : siegel_lattice_integrality M * complex_of_rooted_direction_system τ = complex_of_rooted_direction_system τ' * siegel_lattice_integrality M) :
    0 ≤ eval_ratio_field_descent M ∧ (eval_ratio_field_descent M = 0 → M = 0) := by
  have a : matrix_pair_compatibility_1 (J (Fin g) ℝ) (siegel_lattice_integrality M) (-(J (Fin g) ℝ * ((siegel_lattice_integrality M)ᵀ * J (Fin g) ℝ))) := by rw [matrix_pair_compatibility_1, mul_neg, ← mul_assoc, J_squared]; simp
  have := localized_indicator_weight_sub_eq (Ψ := -J (Fin g) ℝ) (neg_mul (J (Fin g) ℝ) _ ▸ ((coefficient_norm_estimate g).1 τ h).2.2.1) (neg_mul (J (Fin g) ℝ) _ ▸ ((coefficient_norm_estimate g).1 τ' h').2.2.1) c
    (show matrix_pair_compatibility_1 _ _ _ by rw [matrix_pair_compatibility_1, mul_neg, neg_mul]; exact congrArg _ a)
  rw [← descent_eq_neg_trace a, eval_ratio_map] at this
  exact ⟨Rat.cast_nonneg.1 this.1, fun z => siegel_lattice_integrality_injective ((this.2 (by rw [z, map_zero])).trans (Matrix.map_zero _ (map_zero _)).symm)⟩
theorem small {τ τ' : WittCoordinateLift g} (h : τ ∈ exi_130 g) (h' : τ' ∈ exi_130 g) {M A K : upper_half_plane_relation g ℚ} {d s : ℚ} (c : siegel_lattice_integrality M * complex_of_rooted_direction_system τ = complex_of_rooted_direction_system τ' * siegel_lattice_integrality M)
    (c' : siegel_lattice_integrality A * complex_of_rooted_direction_system τ = complex_of_rooted_direction_system τ' * siegel_lattice_integrality A) (e : M - A = d • K) (k : Z K) (b : eval_ratio_field_descent M ≤ s) (b' : eval_ratio_field_descent A ≤ s) (l : 4 * s < d ^ 2) : M = A := by
  obtain ⟨K, rfl⟩ := k.ex
  have p := (quadratic_invariant_nonneg_and_definite h h' (M := M + A) (by rw [siegel_lattice_integrality, Matrix.map_add _ (map_add _), add_mul, mul_add, c, c'])).1
  have q := quadratic_invariant_nonneg_and_definite h h' (M := M - A) (by rw [siegel_lattice_integrality, Matrix.map_sub _ (map_sub _), sub_mul, mul_sub, c, c'])
  have r : eval_ratio_field_descent (M - A) + eval_ratio_field_descent (M + A) = 2 * eval_ratio_field_descent M + 2 * eval_ratio_field_descent A := by
    simp only [eval_ratio_field_descent, transpose_add, transpose_sub, mul_add, add_mul, mul_sub, sub_mul, trace_add, trace_sub]; ring
  refine sub_eq_zero.1 (q.2 (q.1.eq_of_not_lt' fun u => ?_))
  rw [e, quadratic_invariant_smul, eval_ratio_map, eq_intCast] at u r
  have : (1 : ℚ) ≤ (eval_ratio_field_descent K : ℤ) := by exact_mod_cast (Int.cast_pos.1 (pos_of_mul_pos_right u (sq_nonneg d)) : 0 < eval_ratio_field_descent K)
  nlinarith [sq_nonneg d]
theorem factorial_mem_prime_of_log_norm_bound {e : transform_compatible m ℚ} (h : e * e = e) : ∃ (U : Matrix (Fin m) (Fin e.rank) ℚ) (V : Matrix (Fin e.rank) (Fin m) ℚ), U * V = e ∧ V * U = 1 := by
  have b := Module.finBasisOfFinrankEq ℚ (LinearMap.range e.mulVecLin) (n := e.rank) rfl
  refine ⟨LinearMap.toMatrix b (Pi.basisFun ℚ _) (Submodule.subtype _), LinearMap.toMatrix (Pi.basisFun ℚ _) b
    e.mulVecLin.rangeRestrict, ?_, ?_⟩ <;> rw [← LinearMap.toMatrix_comp]
  · exact LinearMap.toMatrix'_toLin' e
  · rw [← LinearMap.toMatrix_id b]
    refine congrArg _ (LinearMap.ext ?_)
    rintro ⟨_, x, rfl⟩
    exact Subtype.ext (show e *ᵥ e *ᵥ x = e *ᵥ x by rw [mulVec_mulVec, h])
theorem trace_eq_rank_of_idempotent_1 {e : transform_compatible m ℚ} (h : e * e = e) : e.trace = e.rank := by
  obtain ⟨U, V, a, b⟩ := factorial_mem_prime_of_log_norm_bound h
  rw [← congrArg trace a, trace_mul_comm, b, trace_one, Fintype.card_fin]
theorem exists_even_dot_product {e ψ : transform_compatible m ℚ} (h : e * e = e) (s : ψᵀ = -ψ) (d : ψ.det ≠ 0) (j : matrix_pair_compatibility_1 ψ e e) : Even e.rank := by
  obtain ⟨U, V, a, b⟩ := factorial_mem_prime_of_log_norm_bound h
  have u : V * ψ⁻¹ * Vᵀ * (Uᵀ * ψ * U) = 1 := by
    rw [show V * ψ⁻¹ * Vᵀ * (Uᵀ * ψ * U) = V * (ψ⁻¹ * ((U * V)ᵀ * ψ)) * U by simp only [transpose_mul, Matrix.mul_assoc], a, j,
      nonsing_inv_mul_cancel_left _ _ d.isUnit, ← congrArg (V * · * U) a, ← Matrix.mul_assoc, b, Matrix.one_mul, b]
  have := det_transpose (Uᵀ * ψ * U)
  rw [transpose_mul, transpose_mul, transpose_transpose, s, Matrix.neg_mul, Matrix.mul_neg, det_neg, ← Matrix.mul_assoc, Fintype.card_fin,
    mul_eq_right₀ (isUnit_det_of_left_inverse u).ne_zero] at this
  exact (neg_one_pow_eq_one_iff_even (by norm_num)).1 this
theorem sym (h : substitution_intermediate_valuation_condition) (m : ℕ) : ∃ c : ℕ, ∀ (ψ e : transform_compatible m ℚ) g g' B, ψᵀ = -ψ → ψ.det ≠ 0 → auxiliary_matrix_minor B ψ → auxiliary_matrix_minor B ψ⁻¹ → auxiliary_matrix_minor B e → e * e = e →
    matrix_pair_compatibility_1 ψ e e → e.rank = 2 * g → ∃ S S', OrthogonalTripotentDecomposition (g := g + g') (fromBlocks ψ 0 0 (-J (Fin g') ℚ)) (fromBlocks e 0 0 1) S S' ∧
      auxiliary_matrix_minor ((B + 2) ^ c) S ∧ auxiliary_matrix_minor ((B + 2) ^ c) S' := (h m).imp fun c h ψ e g g' B s d b b' b'' i j r => by
  obtain ⟨σ, σ', a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := h (-ψ) e g B (by rw [transpose_neg, s]) (s ▸ (det_transpose ψ).trans_ne d)
    (b.imp fun _ k => ⟨k.1, k.2.1, fun i j => k.2.2 i j⟩)
    (by rw [← s, ← transpose_nonsing_inv]; exact b'.imp fun _ k => ⟨k.1, k.2.1, fun i j => k.2.2 j i⟩) b'' i
    (by rw [mul_neg, neg_mul, j]) r
  have shifted_commutator_sandwich_eq_zero : σ'ᵀ * ψ = -(J (Fin g) ℚ * σ) := by
    rw [← a3, Matrix.mul_assoc, a2, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc, ← j, ← Matrix.mul_assoc, ← transpose_mul,
      ← a2, Matrix.mul_assoc, a1, Matrix.mul_one]
  have mul_106 : σᵀ * J (Fin g) ℚ = -(ψ * σ') := by simpa [s] using (congrArg transpose shifted_commutator_sandwich_eq_zero).symm
  let P : power_series_order_ideal (g + g') ≃ power_series_order_ideal g ⊕ power_series_order_ideal g' := (finSumFinEquiv.symm.sumCongr finSumFinEquiv.symm).trans (Equiv.sumSumSumComm _ _ _ _)
  have h_loc_4494 : J (Fin (g + g')) ℚ = (fromBlocks (J (Fin g) ℚ) 0 0 (J (Fin g') ℚ)).submatrix P P := Matrix.ext (by
    rintro (a | a) (b | b) <;> obtain ⟨a | a, rfl⟩ := finSumFinEquiv.surjective a <;> obtain ⟨b | b, rfl⟩ := finSumFinEquiv.surjective b <;>
      simp [P, J, one_apply, -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right])
  have l1 : (fromBlocks σ' 0 0 (1 : upper_half_plane_relation g' ℚ))ᵀ * fromBlocks ψ 0 0 (-J (Fin g') ℚ) =
      -(fromBlocks (J (Fin g) ℚ) 0 0 (J (Fin g') ℚ) * fromBlocks σ 0 0 (1 : upper_half_plane_relation g' ℚ)) := by
    simp [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg, shifted_commutator_sandwich_eq_zero]
  have exists_square_decomposition_of_quartic : (fromBlocks σ 0 0 (1 : upper_half_plane_relation g' ℚ))ᵀ * fromBlocks (J (Fin g) ℚ) 0 0 (J (Fin g') ℚ) =
      -(fromBlocks ψ 0 0 (-J (Fin g') ℚ) * fromBlocks σ' 0 0 (1 : upper_half_plane_relation g' ℚ)) := by
    simp [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg, mul_106]
  refine ⟨(fromBlocks σ 0 0 1).submatrix P id, (fromBlocks σ' 0 0 1).submatrix id P, ⟨?_, ?_, ?_, ?_⟩,
    (auxiliary_minor_from_blocks le_one_sub_inv_mul map_zeta_ratio_inv_action).imp fun _ k => ⟨k.1, k.2.1, fun _ _ => k.2.2 _ _⟩, (auxiliary_minor_from_blocks iterate_two_pow_le_ack map_zeta_ratio_inv_action).imp fun _ k => ⟨k.1, k.2.1, fun _ _ => k.2.2 _ _⟩⟩
  · exact (submatrix_mul_equiv _ _ _ (.refl _) _).trans (by simp [fromBlocks_multiply, a1])
  · simp [fromBlocks_multiply, a2]
  · rw [h_loc_4494, submatrix_mul_equiv]
    exact congrArg (submatrix · P id) l1
  · rw [h_loc_4494, transpose_submatrix, submatrix_mul_equiv]
    exact congrArg (submatrix · id P) exists_square_decomposition_of_quartic

end finite_scale_index.is_adjoint_weight_basis.AnalyticMatrixFamily
