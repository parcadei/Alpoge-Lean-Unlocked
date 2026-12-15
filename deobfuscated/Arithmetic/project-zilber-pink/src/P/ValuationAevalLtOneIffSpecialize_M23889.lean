import P.ExistsBoundedIntegralPolynomial_M81996
import P.ExistsIntermediateFieldWithIndepGenera_M94854
import P.CurvePointVanishingOfFiberHypotheses_M69088
import P.AlgebraicIndependentOfAdjoinEqTop_M38827
import P.ExistsAdjoinCoeffsOfValuationCover_M03054

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.B
open Matrix Polynomial
open scoped IntermediateField
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis pairing_condition_of_abs_det_le)
open N.IntermediateFieldIntegrality_2 (HeightGrowthBounds is_integral_nat_cast_complex_1)
variable {p n m l : ℕ} (e : Loc p)

theorem exists_algebraic_same_valuation {z : ℂ} (h : z ≠ 0) : ∃ y, IsAlgebraic ↥(e.K ⊓ RingHom.eqLocusField e.v.σ.toRingHom (RingHom.id ℂ)) y ∧
    e.v.ν y = e.v.ν z := by
  obtain ⟨_, J, blo_104⟩ := e.cp
  obtain ⟨g, hg⟩ : ∃ g : PadicAlgCl p →+* ℂ, ∀ y, J (g y) = y :=
    ⟨J.symm.toRingHom.comp (algebraMap _ ℂ_[p]), fun y => J.apply_symm_apply _⟩
  have ap : ∀ (x : ℚ_[p]) (ε : ℝ), 0 < ε → ∃ r : ℚ, e.v.ν (g (algebraMap _ _ x) - r) < ε := fun x ε o =>
    (Padic.rat_dense _ x o).imp fun r c => by
      rwa [← map_ratCast g, ← map_ratCast (algebraMap ℚ_[p] (PadicAlgCl p)), ← map_sub, ← map_sub, blo_104, hg, PadicComplex.norm_extends,
        norm_algebraMap']
  obtain ⟨y, c⟩ := (UniformSpace.Completion.denseRange_coe (α := PadicAlgCl p)).exists_dist_lt (J z)
    (norm_pos_iff.2 ((_root_.map_ne_zero J).2 h))
  have mem : ∀ x, g.comp (algebraMap ℚ_[p] _) x ∈ e.K ⊓ RingHom.eqLocusField e.v.σ.toRingHom (RingHom.id ℂ) := fun x => by
    refine Subfield.mem_inf.2 ⟨(e.hK.2 _).2 fun ε o => (ap x ε o).elim fun r c => ⟨r, SubfieldClass.ratCast_mem _ r, c⟩, ?_⟩
    show e.v.σ (g (algebraMap _ _ x)) = g (algebraMap _ _ x)
    by_contra o
    obtain ⟨r, c⟩ := ap x _ (e.v.ν.pos (sub_ne_zero.2 o))
    have := Top.AbsoluteValueExtension.abs_sub_lt e.v.nonarchimedean_sum_le_one_mul ((e.v.fr _).1.trans_lt c) c
    rw [map_sub e.v.σ, map_ratCast, sub_sub_sub_cancel_right] at this
    exact this.false
  refine ⟨g y, (Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]) y).ringHom_of_comp_eq (RingHom.codRestrict _ _ mem) g
    (RingHom.injective _) (RingHom.ext fun _ => rfl), ?_⟩
  rw [dist_eq_norm'] at c
  rw [blo_104, blo_104, hg, ← sub_add_cancel (y : ℂ_[p]) (J z), IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm c.ne, max_eq_right c.le]

theorem exists_algebraic_diagonal_data {H : WeightedLieBasis n l} {t : transform_compatible n ℂ} (h : t ∈ growth_subalgebra.T H ⊤) : ∃ d d₀ : complex_coordinate_condition n ℂ, t = diagonal d ∧
    (∀ τ : ℂ →+* ℂ, τ.mapMatrix (diagonal d₀) ∈ growth_subalgebra.T H ⊤) ∧ ∀ i,
    IsAlgebraic ↥(e.K ⊓ RingHom.eqLocusField e.v.σ.toRingHom (RingHom.id ℂ)) (d₀ i) ∧ e.v.ν (d i * d₀ i) = 1 := by
  induction h using Submonoid.closure_induction with
  | mem g h =>
    obtain ⟨ν, z, -, -, rfl⟩ := h
    obtain ⟨y, a, b⟩ := exists_algebraic_same_valuation e (inv_ne_zero z.ne_zero)
    obtain ⟨y, rfl⟩ : IsUnit y := (e.v.ν.ne_zero_iff.1 (b.trans_ne (e.v.ν.ne_zero (inv_ne_zero z.ne_zero)))).isUnit
    refine ⟨_, _, rfl, fun τ => Submonoid.subset_closure ⟨ν, _, trivial, trivial, growth_subalgebra.map_end_pow_apply τ ν y⟩, fun i => ?_⟩
    rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, ← mul_zpow, map_zpow₀, map_mul, b, ← map_mul,
      mul_inv_cancel₀ z.ne_zero, map_one, _root_.one_zpow]
    exact ⟨mem_algebraicClosure_iff.1 (zpow_mem (mem_algebraicClosure_iff.2 a) _), rfl⟩
  | one => exact ⟨fun _ => 1, fun _ => 1, diagonal_one.symm, fun τ => by rw [diagonal_one, map_one]; exact one_mem _,
      fun i => ⟨isAlgebraic_one, by simp⟩⟩
  | mul a b _ _ h h' =>
    obtain ⟨d, d₀, rfl, a, b⟩ := h
    obtain ⟨d', d₁, rfl, a', b'⟩ := h'
    exact ⟨_, fun i => d₀ i * d₁ i, diagonal_mul_diagonal _ _, fun τ => by
      rw [← diagonal_mul_diagonal, map_mul]; exact mul_mem (a τ) (a' τ), fun i => ⟨(b i).1.mul (b' i).1, by
      rw [mul_mul_mul_comm, map_mul, (b i).2, (b' i).2, one_mul]⟩⟩

theorem exists_prime_pow_multiple {N : ℕ} (is_compatible_lie_extension : 0 < N) {α : ℂ} (a1 : α ≠ 1) (i : IsIntegral ℤ (N * α)) {P : ℚ[X]} (scaled_corrections_mem_valuation_subring : P.Monic) (BinaryPolynomial_1 : aeval α P = 0)
    (nm : ∀ τ : ℂ ≃+* ℂ, ‖τ α‖ = 1) : ∃ b ∈ e.w.V, b * (α - 1) = p ^ Nat.log p ((2 * N) ^ (4 * P.natDegree + 1)) := by
  have al : IsIntegral ℚ α := ⟨P, scaled_corrections_mem_valuation_subring, BinaryPolynomial_1⟩
  haveI := IntermediateField.adjoin.finiteDimensional al
  obtain ⟨d, d0, d1, -, d2, -⟩ := (show HeightGrowthBounds ℚ⟮α⟯ (2 * N) (α - 1) from ⟨sub_mem
    (IntermediateField.mem_adjoin_simple_self ℚ α) (one_mem _), by
    rw [Nat.cast_mul, mul_assoc, mul_sub, mul_one]; exact (is_integral_nat_cast_complex_1 2).mul (i.sub (is_integral_nat_cast_complex_1 N)), fun τ => by
    rw [map_sub, map_one]
    refine (norm_sub_le _ _).trans ?_
    rw [nm, norm_one]
    exact_mod_cast (show 1 + 1 ≤ 2 * N by omega)⟩).exi_104 (by positivity)
  have dg := natDegree_le_natDegree (minpoly.min ℚ α scaled_corrections_mem_valuation_subring BinaryPolynomial_1)
  rw [IntermediateField.adjoin.finrank al] at d1
  obtain ⟨j, d, c, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd d0.ne' p e.v.hp.1.ne_one
  have d3 := Nat.pos_of_mul_pos_left d0
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_log_of_pow_le e.v.hp.1.one_lt (((Nat.le_mul_of_pos_right _ d3).trans d1).trans
    (Nat.pow_le_pow_right (by positivity) (show _ ≤ 4 * P.natDegree + 1 by omega))))
  obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.1 (d2.tower_top (A := e.w.V))
  refine ⟨_, mul_mem (mul_mem (pow_mem (natCast_mem _ p) k) ((e.valuation_le_pow_of_mem_pow (d : ℂ)⁻¹).2 (by
    rw [map_inv₀, e.exists_fixed_tripotent_of_idempotent (e.v.hp.1.coprime_iff_not_dvd.2 c).symm, inv_one]))) w.2, ?_⟩
  have := sub_ne_zero.2 a1
  have : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 d3.ne'
  rw [show w.1 = _ from hw, hk]
  push_cast
  field_simp
  ring

theorem eval_diagonal_root_of_aeval_eq_zero {A : transform_compatible n ℂ} {Y : Matrix (Fin m) (Fin n) ℂ} {S : Matrix (Fin n) (Fin m) ℂ} {d : complex_coordinate_condition m ℂ} (i : Y * S = 1)
    (h : Y * A = diagonal d * Y) {P : ℂ[X]}
    (z : aeval A P = 0) (j) : P.eval (d j) = 0 := by
  have := aeval_mul_vec_of_eigenvector_4 (s := diagonal d) (μ := d j) (v := Pi.single j 1) (by rw [diagonal_mulVec_single, ← smul_eq_mul, Pi.single_smul']) P
  rw [← Matrix.mul_one (aeval _ P), ← i, ← Matrix.mul_assoc, ← intertwine_aeval_1 h, z, Matrix.mul_zero, Matrix.zero_mul, zero_mulVec] at this
  simpa using (congrFun this j).symm

theorem valuation_aeval_lt_one_iff_specialize (lb : growth_subalgebra.valued_field_specialization_condition) (weighted_projectors_mul_inverse : has_prescribed_valuation_exponents.field_extension_polynomial_condition) : local_fiber_equivalence_mod_three := fun D C g _ => by
  obtain ⟨c, -, lb⟩ := lb _ _ _ g.hH.1
  refine ⟨(4 * D.n + 1) * c + 1, by positivity, fun p _ e eg l Λ ϱ j hj E δ x N ⟨t1, t2, matrix_submodule_bound_combined⟩ it ne rk odd_box_size_mul_square homogeneous_relation_matrix hk fx => ?_⟩
  subst eg
  have σ := e.hH.1
  have hp := e.v.hp.1
  have lc : c < p := (Nat.le_mul_of_pos_left c (Nat.succ_pos _)).trans_lt (Nat.lt_of_succ_lt l)
  obtain ⟨r1, r2, add_le_mul_add_div⟩ := inv_mem_and_mul_inv σ t1
  obtain ⟨is_compatible_lie_extension, h1, h2, -, ⟨A, hA⟩, -⟩ := K.weighted_pullback_self_iff.1 hk
  obtain ⟨S, hS⟩ := mulVec_surjective_iff_exists_right_inverse.1 ((LinearMap.range_eq_top (f := E.mulVecLin)).1
    (Submodule.eq_top_of_finrank_eq (rk.trans (Module.finrank_fin_fun ℂ).symm)))
  obtain ⟨η, -, hη, -⟩ := exists_algebraic_diagonal_data e.toLoc it.2
  have mixed_anticommutator_eq_scaled_delta : ϱ⁻¹ * E * (S * ϱ) = 1 := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc E, hS, one_mul, add_le_mul_add_div]
  have frame_residual : diagonal η * ϱ⁻¹ = ϱ⁻¹ * e.C j := by rw [← hη, mul_assoc, r2, mul_one]
  have y2 : ϱ⁻¹ * E * integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses δ = diagonal η * (ϱ⁻¹ * E) := by
    rw [Matrix.mul_assoc, ← odd_box_size_mul_square, ← Matrix.mul_assoc, ← Matrix.mul_assoc, frame_residual]
  have h_le_4472 : ∀ P : ℚ[X], aeval δ P = 0 → ∀ i, aeval (η i) P = 0 := fun P z i =>
    (eval_map_algebraMap P _).symm.trans (eval_diagonal_root_of_aeval_eq_zero mixed_anticommutator_eq_scaled_delta y2 (exists_bounded_integral_polynomial z) i)
  have distinguished_value_2 : ∀ i, IsIntegral ℤ (N * η i) := fun i => ⟨_, A.charpoly_monic, by
    have := eval_diagonal_root_of_aeval_eq_zero (A := A.map (algebraMap ℤ ℂ)) (d := (N : ℂ) • η) mixed_anticommutator_eq_scaled_delta (by
      rw [diagonal_smul, Matrix.smul_mul, ← y2, ← Matrix.mul_smul]
      exact congrArg _ (Matrix.ext fun a b => by
        have := congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ hA a b)
        simpa [pairing_condition_of_abs_det_le] using this)) (aeval_self_charpoly _) i
    rwa [charpoly_map, eval_map] at this⟩
  have local_congruence_of_intertwining := minpoly.monic (Matrix.isIntegral δ)
  have exi_136 : growth_subalgebra.G e.H Λ (⊤ : Subring ℂ) ≤ growth_subalgebra.G e.H ⊤ ⊤ := by
    refine sup_le le_sup_left (Submonoid.closure_le.2 ?_)
    rintro _ ⟨i, a, -, b⟩
    exact Submonoid.mem_sup_right (Submonoid.subset_closure ⟨i, a, trivial, b⟩)
  have nm := (weighted_projectors_mul_inverse D x homogeneous_relation_matrix δ h2.1 ((isUnit_iff_isUnit_det δ).1 (IsUnit.of_mul_eq_one _ h1)).ne_zero fx).2.2.1
  obtain ⟨t, u1, mem_subfield_of_algebraic_sequence⟩ := lb ⊤ ℂ e.w.V ⟨_, (e.valuation_le_pow_of_mem_pow _).2 (by
      rw [map_inv₀, e.exists_fixed_tripotent_of_idempotent (hp.coprime_iff_not_dvd.2 (mt hp.dvd_factorial.1 lc.not_ge)).symm, inv_one]),
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 c.factorial_ne_zero)⟩ _ (pow_mem (natCast_mem _ p) (Nat.log p ((2 * N) ^ (4 * D.n + 1))))
    _ it.2 (fun i o _ => by
      have n1 := ne i o
      rw [hη, diagonal_apply_eq] at n1 ⊢
      have := exists_prime_pow_multiple e.toLoc is_compatible_lie_extension n1 (distinguished_value_2 i) δ.charpoly_monic (h_le_4472 _ (aeval_self_charpoly δ) i) fun τ => nm _ (local_congruence_of_intertwining.mem_rootSet.2
        ((aeval_algHom_apply τ.toRingHom.toRatAlgHom _ _).trans (by rw [h_le_4472 _ (minpoly.aeval ℚ δ), map_zero])))
      rwa [charpoly_natDegree_eq_dim, Fintype.card_fin] at this)
    _ (exi_136 r1) (e.C j)
    (map_mem_growth_subalgebra two_ne_zero.isUnit e.K.subtype (fun _ h => h) hj) (by rw [hη, frame_residual])
  obtain ⟨d, d₀, rfl, v1, v2⟩ := exists_algebraic_diagonal_data e.toLoc u1
  have z : ∀ i, d i * d₀ i ≠ 0 := fun i => e.v.ν.ne_zero_iff.1 ((v2 i).2.trans_ne one_ne_zero)
  have exists_uniform_adjoint_residual_bound : ∀ d : complex_coordinate_condition e.s.N ℂ, (∀ i, d i ≠ 0) → (diagonal d)⁻¹ = diagonal fun i => (d i)⁻¹ := fun d h => inv_eq_right_inv (by
    rw [diagonal_mul_diagonal, ← diagonal_one]; exact congrArg _ (funext fun i => mul_inv_cancel₀ (h i)))
  have m0 : diagonal d₀ ∈ growth_subalgebra.G e.H Λ ⊤ := Submonoid.mem_sup_left (v1 (.id ℂ))
  refine ⟨ϱ * diagonal d₀, Nat.log p ((2 * N) ^ (4 * D.n + 1)) * c, ⟨mul_mem t1 m0, fun i j => by
    rw [mul_diagonal]; exact (t2 i j).mul (v2 j).1, fun τ h => ?_⟩, fun g h => ⟨h.1, ?_⟩, ?_, fun i j => ?_⟩
  · obtain ⟨a, b⟩ := matrix_submodule_bound_combined τ h
    rw [Matrix.mul_inv_rev, Matrix.map_mul, mul_assoc, ← mul_assoc ϱ⁻¹]
    refine ⟨mul_mem (inv_mem_and_mul_inv σ m0).1 (mul_mem a (Submonoid.mem_sup_left (v1 τ))), fun j o => (b j o).imp fun i k i' n => ?_⟩
    rw [exists_uniform_adjoint_residual_bound _ fun i => right_ne_zero_of_mul (z i), diagonal_mul, diagonal_map (map_zero τ), mul_diagonal, k i' n, zero_mul, mul_zero]
  · obtain ⟨d', -, k, -⟩ := exists_algebraic_diagonal_data e.toLoc h.2
    rw [Matrix.mul_inv_rev, ← mul_assoc, mul_assoc _ ϱ⁻¹, mul_assoc _ _ ϱ, k, mul_assoc, (commute_diagonal d' d₀).eq, ← mul_assoc,
      (inv_mem_and_mul_inv σ m0).2.2, one_mul, ← k]
    exact h.2
  · rw [pow_mul]
    refine ((Nat.pow_le_pow_left ((Nat.pow_log_le_self p (by positivity)).trans (Nat.pow_le_pow_left ((mul_comm _ _).trans_le
      (Nat.mul_le_mul_left N hp.two_le)) _)) c).trans_eq (pow_mul _ _ _).symm).trans
      (Nat.pow_le_pow_right (mul_pos is_compatible_lie_extension hp.pos) (Nat.le_succ _))
  · have := (e.valuation_le_pow_of_mem_pow _).1 (mem_subfield_of_algebraic_sequence i j).2
    rw [Matrix.mul_inv_rev, inv_eq_left_inv r2, exists_uniform_adjoint_residual_bound _ fun i => left_ne_zero_of_mul (z i), mul_diagonal, ← pow_mul, map_mul, map_pow,
      e.v.hp.2, inv_pow, inv_mul_le_iff₀ (pow_pos (Nat.cast_pos.2 hp.pos) _), mul_one, ← mul_one (e.v.ν _), ← (v2 j).2, ← map_mul,
      mul_assoc, inv_mul_cancel_left₀ (left_ne_zero_of_mul (z j))] at this
    rwa [mul_diagonal]

end finite_scale_index.RankedValueSpace.B
