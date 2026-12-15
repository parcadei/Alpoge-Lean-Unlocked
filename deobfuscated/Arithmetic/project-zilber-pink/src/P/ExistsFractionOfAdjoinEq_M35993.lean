import P.ExistsIntermediateFieldWithIndepGenera_M94854
import P.CurvePointVanishingOfFiberHypotheses_M69088
import P.SingletonHeightPrimeSetCondition_M13236
import P.TendstoOfFlatValuationTransfer_M30728

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace
open Matrix IsHypersurfacePresentation
section
variable {n l : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis n l} {Λ : growth_subalgebra.IntegralLieBracketBasis l} {μ : Fin l → ℤ} {R : Type} [CommRing R] {g g' : transform_compatible n R}
theorem complex_eigenspace_factorization : RingBifiltration H μ g ↔ g.BlockTriangular fun i => OrderDual.toDual (H.wt i ⬝ᵥ μ) := ⟨fun h i j a => h i j a, fun h _ _ a => h a⟩
theorem RingBifiltration.mul (h : RingBifiltration H μ g) (h' : RingBifiltration H μ g') : RingBifiltration H μ (g * g') := complex_eigenspace_factorization.2 ((complex_eigenspace_factorization.1 h).mul (complex_eigenspace_factorization.1 h'))
theorem RingBifiltration.exi_104 (h : RingBifiltration H μ g) (u : IsUnit g) : RingBifiltration H μ g⁻¹ :=
  haveI := u.invertible
  complex_eigenspace_factorization.2 (blockTriangular_inv_of_blockTriangular (complex_eigenspace_factorization.1 h))
theorem RingBifiltration.map {R' : Type} [CommRing R'] (h : RingBifiltration H μ g) (f : R →+* R') : RingBifiltration H μ (g.map f) := fun i j a =>
  (congrArg f (h i j a)).trans (map_zero f)
theorem matrix_local_condition_inv (u : IsUnit g) : g * g⁻¹ = 1 ∧ g⁻¹ * g = 1 :=
  ⟨mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 u), nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 u)⟩
theorem map_inv' {R' : Type} [CommRing R'] (u : IsUnit g) (f : R →+* R') : g⁻¹.map f = (g.map f)⁻¹ :=
  (inv_eq_right_inv (by rw [← Matrix.map_mul, (matrix_local_condition_inv u).1, Matrix.map_one _ (map_zero f) (map_one f)])).symm
variable (H μ) in
def MatrixExpression (g g' : transform_compatible n R) : Prop := IsUnit g ∧ ∃ k, IsUnit k ∧ RingBifiltration H μ k ∧ g' = g * k
theorem MatrixExpression.u (h : MatrixExpression H μ g g') : IsUnit g' := let ⟨a, _, b, _, e⟩ := h; e ▸ a.mul b
theorem MatrixExpression.symm (h : MatrixExpression H μ g g') : MatrixExpression H μ g' g := let ⟨_, k, b, c, e⟩ := h
  ⟨h.u, k⁻¹, isUnit_nonsing_inv_iff.2 b, c.exi_104 b, by rw [e, Matrix.mul_assoc, (matrix_local_condition_inv b).1, Matrix.mul_one]⟩
theorem MatrixExpression.trans {g''} (h : MatrixExpression H μ g g') (h' : MatrixExpression H μ g' g'') : MatrixExpression H μ g g'' :=
  let ⟨a, k, b, c, e⟩ := h
  let ⟨_, k', b', c', e'⟩ := h'
  ⟨a, k * k', b.mul b', c.mul c', by rw [e', e, Matrix.mul_assoc]⟩
theorem MatrixExpression.reindex_bounded_family (u : IsUnit g) (u' : IsUnit g') (h : RingBifiltration H μ (g⁻¹ * g')) : MatrixExpression H μ g g' :=
  ⟨u, _, (isUnit_nonsing_inv_iff.2 u).mul u', h, by rw [← Matrix.mul_assoc, (matrix_local_condition_inv u).1, Matrix.one_mul]⟩
theorem MatrixExpression.f (h : MatrixExpression H μ g g') : RingBifiltration H μ (g⁻¹ * g') := by
  obtain ⟨a, k, -, c, rfl⟩ := h
  rwa [← Matrix.mul_assoc, (matrix_local_condition_inv a).2, Matrix.one_mul]
theorem MatrixExpression.left {a} (h : MatrixExpression H μ g g') (u : IsUnit a) : MatrixExpression H μ (a * g) (a * g') :=
  let ⟨b, k, c, d, e⟩ := h
  ⟨u.mul b, k, c, d, by rw [e, Matrix.mul_assoc]⟩
theorem MatrixExpression.map {R' : Type} [CommRing R'] (h : MatrixExpression H μ g g') (f : R →+* R') : MatrixExpression H μ (g.map f) (g'.map f) :=
  let ⟨b, k, c, d, e⟩ := h
  ⟨b.map f.mapMatrix, k.map f, c.map f.mapMatrix, d.map f, by rw [e, Matrix.map_mul]⟩
theorem map_ad_intertwining {R' : Type} [CommRing R'] {Lt : IntegralLieBracket n} (h : L.SurjectiveParabolicLieEndomorphism Lt g) (f : R →+* R') : L.SurjectiveParabolicLieEndomorphism Lt (g.map f) := fun y => by
  have e : ∀ x, (ad Lt R x).map f = ad Lt R' (f ∘ x) := fun x => Matrix.ext fun i j => by simp [ad, Matrix.sum_apply]
  rw [pi_eq_sum_univ' y, mulVec_sum, L.ad_sum_1, L.ad_sum_1, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := congrArg (·.map f) (h (Pi.single i 1))
  have s : f ∘ Pi.single i 1 = Pi.single i 1 := funext fun j => by simp [Pi.single_apply, apply_ite f]
  simp only [Matrix.map_mul, e, show f ∘ (g *ᵥ Pi.single i 1) = g.map f *ᵥ f ∘ Pi.single i 1 from
    funext (RingHom.map_mulVec f g _), s] at this
  rw [mulVec_smul, L.ad_smul_of_comm_ring, L.ad_smul_of_comm_ring, mul_smul_comm, smul_mul_assoc, this]
theorem is_unit_of_mem_growth_group (σ : growth_subalgebra.Std H) {F : Type} [Field F] [CharZero F] {A : Subring F} {g : transform_compatible n F} (h : g ∈ growth_subalgebra.G H Λ A) : IsUnit g :=
  IsUnit.of_mul_eq_one _ (inv_mem_and_mul_inv σ h).2.1
theorem tendsto_matrix_map_1 {R' : Type} [CommRing R'] (φ : R →+* R') (h : g ∈ growth_subalgebra.T H ⊤) : g.map φ ∈ growth_subalgebra.T H ⊤ :=
  (growth_subalgebra.cubic_splitting_bound fun ν u _ _ => Submonoid.mem_comap.2 ((growth_subalgebra.map_end_pow_apply φ ν u).symm ▸ growth_subalgebra.unit_image_mem ν trivial trivial) :
    growth_subalgebra.T H ⊤ ≤ (growth_subalgebra.T H ⊤).comap φ.mapMatrix) h
theorem matrix_expression_mul_map (σ : growth_subalgebra.Std H) {w t : transform_compatible n ℂ} (hw : w ∈ growth_subalgebra.N H Λ ⊤) (ht : t ∈ growth_subalgebra.T H ⊤) (τ : ℂ →+* ℂ) : MatrixExpression H μ w (t * w.map τ) := by
  obtain ⟨c, hc⟩ := growth_subalgebra.binary_lie_comparison_property.auxiliary_family_mono σ
  obtain ⟨-, ω, m, -⟩ := (hc c le_rfl ℂ (Nat.cast_ne_zero.2 c.factorial_ne_zero).isUnit).mem_twisted_derivation_of_mem hw
  have u := is_unit_of_mem_growth_group σ hw.1
  refine .reindex_bounded_family u ((is_unit_of_mem_growth_group σ (Λ := Λ) (growth_subalgebra.mem_group_of_mem_torus ht)).mul (u.map τ.mapMatrix)) fun i j a => ?_
  exact growth_subalgebra.binary_lie_comparison_property.Mat_100.valuation_of_directional_difference (w := ω) ((growth_subalgebra.binary_lie_comparison_property.rational_adjoint_span_of_mem ht).mul fun a b f => (congrArg τ (m a b f)).trans (map_zero τ)) (m.exi_104 (matrix_local_condition_inv u).1) i j
    fun e => by rw [sub_eq_zero.1 e] at a; exact a.false
theorem pair_exponential_eq {Z : complex_coordinate_condition n ℂ} (h : wit_100 H μ Λ Z) : IsUnit (ex H Z) := by
  have h1 : ∀ i j, ad H.L ℂ Z i j ≠ 0 → H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ := fun i j e => by
    rw [ad, Matrix.sum_apply] at e
    obtain ⟨k, -, e⟩ := Finset.exists_ne_zero_of_sum_ne_zero e
    rw [H.transfer_invariant_valuation_predicate k j i fun z => e (by simp [z]), add_dotProduct, (h k (left_ne_zero_of_mul e)).1]
    omega
  have h2 : ∀ i j, H.wt j ⬝ᵥ μ ≤ H.wt i ⬝ᵥ μ → ex H Z i j = (1 : transform_compatible n ℂ) i j := fun i j e => by
    have a : ad H.L ℂ Z i j = 0 := by_contra fun z => (h1 i j z).not_ge e
    have b : (ad H.L ℂ Z ^ 2) i j = 0 := by
      rw [sq, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun k _ => by_contra fun z =>
        ((h1 _ _ (left_ne_zero_of_mul z)).trans (h1 _ _ (right_ne_zero_of_mul z))).not_ge e
    simp [ex, a, b]
  have h3 : (ex H Z).BlockTriangular fun i => H.wt i ⬝ᵥ μ := fun i j a =>
    (h2 i j a.le).trans (one_apply_ne fun e => by rw [e] at a; exact a.false)
  rw [isUnit_iff_isUnit_det, h3.det, Finset.prod_eq_one fun a _ => ?_]
  · exact isUnit_one
  rw [show (ex H Z).toSquareBlock _ a = 1 from Matrix.ext fun i j => (h2 _ _ (j.2.trans i.2.symm).le).trans (by
    simp [Matrix.one_apply, Subtype.ext_iff]), det_one]
end
section
variable {p : ℕ} {e : Loc p} {Λ : growth_subalgebra.IntegralLieBracketBasis e.l} {b h h' : transform_compatible e.s.N e.K}
theorem automorphism_pow_preserves_valuation_ring (k : ℕ) : ∀ a ∈ e.W.toSubring, (e.σ ^ k : e.K ≃+* e.K).toRingHom a ∈ e.W.toSubring := by
  induction k with
  | zero => exact fun _ h => h
  | succ k ih => exact fun a h => pow_succ e.σ k ▸ ih _ (e.valuation_ring_endomorphism ⟨a, h⟩).2
theorem inverse_automorphism_mem_subring : ∀ a ∈ e.W.toSubring, e.σ.symm.toRingHom a ∈ e.W.toSubring := fun a h => (e.valuation_le_pow_of_mem_pow _).2 (by
  refine ((e.v.fr _).1.symm.trans (congrArg e.v.ν (e.hK.1 (e.σ.symm a)).symm)).trans_le ?_
  rw [e.σ.apply_symm_apply]
  exact (e.valuation_le_pow_of_mem_pow _).1 h)
theorem filtration_map_fixed : (e.H.exists_uniform_valuation_bound_of_is_algebraic e.μ e.ϖ).map e.σ = e.H.exists_uniform_valuation_bound_of_is_algebraic e.μ e.ϖ := (growth_subalgebra.map_end_pow_apply e.σ.toRingHom e.μ e.ϖ).trans
  (congrArg _ (Units.ext (show e.σ e.ϖ.1 = e.ϖ.1 by rw [e.hϖ, map_natCast])))
theorem core_hypotheses_twisted_iterate (hb : b ∈ growth_subalgebra.G e.H Λ ⊤) (σb : b.map e.σ = b) (x : e.SiegelGeometryCoreHypotheses Λ e.μ b h) (N : ℕ) : e.SiegelGeometryCoreHypotheses Λ e.μ b (e.twisted_mul_iterate b N h) := by
  induction N with
  | zero => exact x
  | succ N ih =>
    obtain ⟨a, k, c, k', c', d⟩ := ih
    have m := fun {g} => map_mem_growth_subalgebra (H := e.H) (Λ := Λ) (g := g) two_ne_zero.isUnit (e.σ ^ 1 : e.K ≃+* e.K).toRingHom (automorphism_pow_preserves_valuation_ring 1)
    rw [pow_one] at m
    refine ⟨mul_mem hb (map_mem_growth_subalgebra two_ne_zero.isUnit e.σ.toRingHom (fun _ _ => Subring.mem_top _) a), _, m c, _, m c', ?_⟩
    have := congrArg (·.map e.σ) d
    simp only [Matrix.map_mul, σb, filtration_map_fixed] at this
    rw [Loc.twisted_mul_iterate, Matrix.mul_inv_rev, Matrix.mul_assoc _ b⁻¹, (inv_mem_and_mul_inv e.hH.1 hb).2.2, Matrix.mul_one, Matrix.map_mul, σb,
      ← Matrix.mul_assoc]
    exact (map_inv' (is_unit_of_mem_growth_group e.hH.1 a) e.σ.toRingHom ▸ this :)
theorem exists_twisted_conjugate_integral_factor (x : e.SiegelGeometryCoreHypotheses Λ e.μ b h) : ∃ h' ∈ growth_subalgebra.G e.H Λ ⊤, e.transform_relation h h' ∧
    ∃ k ∈ growth_subalgebra.G e.H Λ e.W.toSubring, h'⁻¹ * b * h'.map e.σ = k * e.H.exists_uniform_valuation_bound_of_is_algebraic e.μ e.ϖ := by
  obtain ⟨a, k, c, k', c', d⟩ := x
  have m := map_mem_growth_subalgebra two_ne_zero.isUnit e.σ.symm.toRingHom inverse_automorphism_mem_subring (inv_mem_and_mul_inv e.hH.1 c').1
  refine ⟨_, mul_mem a (growth_subalgebra_mono_1 le_rfl le_top m), ⟨_, growth_subalgebra_mono_1 le_top le_rfl m, rfl⟩, _, mul_mem (inv_mem_and_mul_inv e.hH.1 m).1 c, ?_⟩
  rw [Matrix.map_mul, show (k'⁻¹.map e.σ.symm.toRingHom).map e.σ = k'⁻¹ from Matrix.ext fun _ _ => e.σ.apply_symm_apply _,
    Matrix.mul_inv_rev, Matrix.mul_assoc _ h⁻¹, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ k'⁻¹, d, Matrix.mul_assoc _ k',
    (inv_mem_and_mul_inv e.hH.1 c').2.1, Matrix.mul_one, Matrix.mul_assoc]
theorem Loc.transform_relation.symm (x : e.transform_relation h h') : e.transform_relation h' h := let ⟨k, a, b⟩ := x
  ⟨k⁻¹, (inv_mem_and_mul_inv e.hH.1 a).1, by rw [b, Matrix.mul_assoc, (inv_mem_and_mul_inv e.hH.1 a).2.1, Matrix.mul_one]⟩
theorem Loc.transform_relation.trans {h''} (x : e.transform_relation h h') (y : e.transform_relation h' h'') : e.transform_relation h h'' :=
  let ⟨k, a, b⟩ := x
  let ⟨k', a', b'⟩ := y
  ⟨k * k', mul_mem a a', by rw [b', b, Matrix.mul_assoc]⟩
theorem Loc.transform_relation.iterated_finite_family_bound {f : ℕ} (x : e.transform_relation h (h.map (e.σ ^ f : e.K ≃+* e.K))) (i : ℕ) :
    e.transform_relation h (h.map (e.σ ^ (f * i) : e.K ≃+* e.K)) := by
  induction i with
  | zero => exact ⟨1, one_mem _, (Matrix.mul_one h).symm⟩
  | succ i ih =>
    obtain ⟨k, a, b⟩ := x
    refine ih.trans ⟨_, map_mem_growth_subalgebra two_ne_zero.isUnit _ (automorphism_pow_preserves_valuation_ring (f * i)) a, ?_⟩
    rw [Nat.mul_succ, pow_add]
    exact (congrArg (·.map (e.σ ^ (f * i) : e.K ≃+* e.K)) b).trans Matrix.map_mul
theorem twisted_ratio_pow_mem_torus {ϱ : transform_compatible e.s.N ℂ} (u : IsUnit ϱ) {τ : ℂ ≃+* ℂ} (x : ϱ⁻¹ * ϱ.map τ ∈ growth_subalgebra.T e.H ⊤) (i : ℕ) :
    ϱ⁻¹ * ϱ.map (τ ^ i : ℂ ≃+* ℂ) ∈ growth_subalgebra.T e.H ⊤ := by
  induction i with
  | zero => exact (show ϱ⁻¹ * ϱ = 1 from (matrix_local_condition_inv u).2).symm ▸ one_mem _
  | succ i ih =>
    have := mul_mem x (tendsto_matrix_map_1 τ.toRingHom ih)
    rw [Matrix.map_mul, map_inv' u, Matrix.mul_assoc, ← Matrix.mul_assoc (ϱ.map τ),
      show ϱ.map τ * (ϱ.map τ.toRingHom)⁻¹ = 1 from (matrix_local_condition_inv (u.map τ.toRingHom.mapMatrix)).1, Matrix.one_mul] at this
    rw [pow_succ']
    exact this
theorem conjugate_diagonal_sub_one_valuation_lt_one {ϱ : transform_compatible e.s.N ℂ} (u : IsUnit ϱ) {j : transform_compatible e.s.N e.K} (t : e.root_datum_compatible ϱ j) (s : e.S ((j - 1) ^ e.s.N)) (i) :
    e.v.ν ((ϱ⁻¹ * e.C j * ϱ) i i - 1) < 1 := by
  obtain ⟨d, hd⟩ := growth_subalgebra.exists_diagonal_of_mem t.2
  let f := (exists_alg_equiv_of_fixed_values (matrix_local_condition_inv u).2 (matrix_local_condition_inv u).1).comp e.K.subtype.mapMatrix
  have h1 : e.C ((j - 1) ^ e.s.N) * ϱ = ϱ * diagonal ((d - 1) ^ e.s.N) := by
    rw [← diagonal_pow, show diagonal (d - 1) = diagonal d - 1 from (diagonal_sub d 1).symm, ← hd,
      show ϱ⁻¹ * e.C j * ϱ = f j from rfl, ← map_one f, ← map_sub, ← map_pow, show f _ = ϱ⁻¹ * e.C _ * ϱ from rfl,
      Matrix.mul_assoc, ← Matrix.mul_assoc, (matrix_local_condition_inv u).1, Matrix.one_mul]
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun k => e.w.V.valuation (ϱ k i)) ⟨i, Finset.mem_univ i⟩
  obtain ⟨k', h0⟩ := growth_subalgebra.binary_lie_comparison_property.exists_ne_zero_in_column (matrix_local_condition_inv u).1 i
  have h2 : 0 < e.w.V.valuation (ϱ k i) := ((Valuation.pos_iff _).2 h0).trans_le (hk k' (Finset.mem_univ _))
  have h3 : e.w.V.valuation ((e.C ((j - 1) ^ e.s.N) * ϱ) k i) < e.w.V.valuation (ϱ k i) := by
    rw [Matrix.mul_apply]
    refine Valuation.map_sum_lt _ h2.ne' fun l _ => ?_
    exact (e.w.V.valuation.map_mul _ _).trans_lt
      ((mul_le_mul_right (hk l (Finset.mem_univ _)) _).trans_lt (mul_lt_of_lt_one_left h2 (e.weight_lt_of_boundary_bound.2 (s k l))))
  rw [h1, mul_diagonal, map_mul, mul_lt_iff_lt_one_right h2, Pi.pow_apply, map_pow] at h3
  rw [hd, diagonal_apply_eq]
  exact e.weight_lt_of_boundary_bound.1 (not_le.1 fun a => h3.not_ge (one_le_pow₀ a))
end
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D C p}
theorem EtaleSolution.exists_fraction_of_adjoin_eq {P : WittCoordinateLift e} {c x h} (a : EtaleSolution P c x h) (g) : EtaleSolution (P.exists_fraction_of_adjoin_eq g) c x (e.C g * h) := by
  obtain ⟨a1, a2, Q, ⟨d, c, α, hk, e1, e2, spe_100⟩, k, E₀, on, finite_prime_condition_of_max_valuation_diff⟩ := a
  exact ⟨a1, a2, Q.exists_fraction_of_adjoin_eq g, ⟨d, c, α, hk, e1, e2, (Matrix.mul_assoc _ _ _).trans (congrArg _ spe_100)⟩, k, E₀, on,
    (congrArg _ finite_prime_condition_of_max_valuation_diff).trans (Matrix.mul_assoc _ _ _).symm⟩
theorem Eq.rfl' (P : WittCoordinateLift e) : Eq P P := ⟨1, Nat.coprime_one_left p, 1, orbit_approximation_even_scale, (trace_one_ne_zero_of_finite_extension _).symm, by rw [endpoint_order_one, Matrix.one_mul],
  by rw [transform_single_one, Matrix.mul_one]⟩
theorem local_matrix_data_pow_zero {P : WittCoordinateLift e} {c x h} (a : EtaleSolution P c x h) : RationalAndLocalMatrixData (e.v.σ ^ 0) P P := by
  obtain ⟨i, hy, -⟩ := a.2.1.1
  refine ⟨c, x, x, h, a, a, fun _ => rfl, P.y, fun _ => 1, 1, P.E, (C.one _ hy _ _).2 ⟨1, one_mem _, by simp [arithmeticAction_1],
    fun _ _ i j => by simp⟩, fun M _ _ => valuation_condition_iff_cartier_1.2 fun q => ?_, (Matrix.one_mul P.a).symm ▸ Eq.rfl' P⟩
  rw [show integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le (1 : transform_compatible D.n ℤ) = 1 from K.det_bound_one, endpoint_order_one]
  exact cartier_sub_self (norm_nonneg _)

omit [Fact p.Prime] in
theorem pass (good : analytic_number_field_condition_1) (grp : even_theta_relations_condition_5) (red : valuation_reduction_principle) (integral_prime_property_1 : box_prime_integrality_condition) (integral_prime_of_group_and_rationality : rational_box_prime_integrality) (scaled_ball_mean_le_integral : eliminant_differential_continuity_condition) (matrix_condition_of_ring_condition : frobenius_lift_bifiltration_condition) (exists_homogeneous_monomial_sum : singleton_height_prime_set_condition) : projective_image_with_scalar_integrality :=
    fun D C g complexity_select_option => by
  obtain ⟨cG, hG, good⟩ := good g.toHomogeneousMonomialCircuit
  obtain ⟨c1, -, grp⟩ := grp D C g complexity_select_option
  obtain ⟨c2, -, red⟩ := red D C g complexity_select_option
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, -, integral_prime_property_1⟩ := integral_prime_property_1 D C g complexity_select_option
  obtain ⟨integer_ring_criterion_of_saturation, -, integral_prime_of_group_and_rationality⟩ := integral_prime_of_group_and_rationality D C g complexity_select_option
  obtain ⟨curve_point_bound_of_auxiliary_bounds, -, scaled_ball_mean_le_integral⟩ := scaled_ball_mean_le_integral D C g complexity_select_option
  obtain ⟨valuation_extension_of_approximation, -, matrix_condition_of_ring_condition⟩ := matrix_condition_of_ring_condition D C g complexity_select_option
  obtain ⟨polynomial_reduction_of_finite_count, -, exists_homogeneous_monomial_sum⟩ := exists_homogeneous_monomial_sum D C g complexity_select_option
  obtain ⟨com_109, matrix_comparison_of_local_data⟩ : ∃ com_109, com_109 = c1 + c2 + curve_point_vanishing_of_fiber_hypotheses + integer_ring_criterion_of_saturation + curve_point_bound_of_auxiliary_bounds + valuation_extension_of_approximation + polynomial_reduction_of_finite_count + cG + 3 := ⟨_, rfl⟩
  have hk : 0 < cG * com_109 := Nat.mul_pos hG (by omega)
  have le : com_109 ≤ cG * (cG * com_109) := (Nat.le_mul_of_pos_left _ hG).trans (Nat.le_mul_of_pos_left _ hG)
  refine ⟨cG * (cG * com_109), Nat.mul_pos hG hk,
    fun p hp e eg hc c₀ Y adic_matrix_lifting_of_estimates Λ P b γ ϱ B ⟨_, ⟨h₀, hW, _, _, m0⟩, σb, h_loc_13039, exists_alg_equiv_of_fixed_values, _⟩ filtration_height_data t1 t2 hB => ?_⟩
  have exists_continuous_polynomial_divided_difference := degree_bound_mul_dvd (p := p) (c := cG) hk
  generalize cG * (cG * com_109) = c at *
  have gi := (grp p e eg (by omega)).1 _ (.inl (.inr rfl))
  obtain ⟨-, -, add_le_mul_add_div⟩ := red p e eg (by omega)
  obtain ⟨n1, power_growth_estimate_of_le_pow⟩ := integral_prime_property_1 p e eg (by omega)
  replace integral_prime_of_group_and_rationality := integral_prime_of_group_and_rationality p e eg (by omega)
  have σ := e.hH.1
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.out.one_lt
  obtain ⟨h₁, x1, sz, fx, ⟨f, pair_eq_code_of_equality, f1, f2, map_ring_bifiltration_exp_mul_exp⟩, polynomial_atlas_data, exists_simultaneous_valuation_decomposition⟩ := good p e.toLoc (congrArg LocalSubgroupData.toHomogeneousMonomialCircuit eg) (by omega) Λ b ϱ B filtration_height_data t1 t2 hB
  have hb : b ∈ growth_subalgebra.G e.H Λ ⊤ := by
    obtain ⟨-, k, a, k', a', d⟩ := filtration_height_data
    rw [inv_one, Matrix.one_mul, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one] at d
    exact d ▸ mul_mem (mul_mem (growth_subalgebra_mono_1 le_rfl le_top a) (growth_subalgebra.mem_group_of_mem_torus (growth_subalgebra.unit_image_mem _ trivial trivial))) (growth_subalgebra_mono_1 le_rfl le_top a')
  obtain ⟨Q, y⟩ := adic_matrix_lifting_of_estimates.ex (c * (B + 1)) P h₀ b h₁ m0 (let ⟨a, k, c, k', c', d⟩ := x1
    ⟨growth_subalgebra_mono_1 le_top le_rfl a, k, growth_subalgebra_mono_1 le_top le_rfl c, k', growth_subalgebra_mono_1 le_top le_rfl c', d⟩) fun i j => by
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.mul_le_mul_right (B + 1) (show cG ≤ c by omega))
      rw [hr, pow_add, Matrix.mul_apply, Finset.mul_sum]
      exact sum_mem fun k _ => by
        rw [mul_comm (h₀⁻¹ i k), mul_mul_mul_comm]
        exact mul_mem (sz k j) (mul_mem (pow_mem (natCast_mem _ p) r) (growth_subalgebra.matrix_entry_mem_1 (e.exists_rescaled_parameter_bounds (by omega)) (inv_mem_and_mul_inv σ hW).1 i k))
  obtain ⟨h'', minpoly_eq_of_monic_irreducible, s1⟩ := adic_matrix_lifting_of_estimates.mk' _ _ _ _ _ _ m0 y
  obtain ⟨h, hΛ, s2, k, exists_parity_witness, prime_bound_of_valuation_reduction⟩ := exists_twisted_conjugate_integral_factor (core_hypotheses_twisted_iterate hb σb x1 (c * (B + 1)))
  obtain ⟨Δ, rfl⟩ := scaled_ball_mean_le_integral p e eg (by omega) Λ Q h'' b h minpoly_eq_of_monic_irreducible (s1.symm.trans s2) hΛ ⟨k, exists_parity_witness, prime_bound_of_valuation_reduction⟩
  obtain ⟨w, hw, exists_simultaneous_valuation_decomposition⟩ := exists_simultaneous_valuation_decomposition (c * (B + 1))
  obtain ⟨z, mem_span_bounded_kernel_vectors, exists_common_pullback_ring, finite_of_separating_valuations⟩ := exists_simultaneous_valuation_decomposition _ hΛ s2 ⟨k, growth_subalgebra_mono_1 le_top le_rfl exists_parity_witness, prime_bound_of_valuation_reduction⟩
  have symmetric_shear_conjugation : (0 : ℝ) < cG := Nat.cast_pos.2 hG
  obtain ⟨Z, ev, g', h_le_8508, quadratic_forms_eq_sum_embeddings, on, fg⟩ := matrix_condition_of_ring_condition p e eg (by omega) Λ Q Δ z (p ^ (-1 / cG : ℝ)) mem_span_bounded_kernel_vectors (fun i =>
    le_of_pow_le_pow_left₀ hG.ne' (by positivity) (by
      rw [← Real.rpow_natCast (p ^ _), ← Real.rpow_mul p.cast_nonneg, div_mul_cancel₀ _ symmetric_shear_conjugation.ne', Real.rpow_neg_one]; exact exists_common_pullback_ring i))
    (by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le p1.le (by rw [le_div_iff₀ symmetric_shear_conjugation]; linarith [(Nat.one_le_cast (α := ℝ)).2 hG]))
    (by
      rw [← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul p.cast_nonneg]
      refine Real.rpow_lt_rpow_of_exponent_lt p1 ?_
      rw [div_mul_eq_mul_div, div_lt_iff₀ symmetric_shear_conjugation]
      linarith [(Nat.cast_lt (α := ℝ)).2 (show cG < p - 1 by omega)])
  have az := on.2.2.2.2.2
  have h_loc_6352 := is_unit_of_mem_growth_group σ t1.1
  have invariant_form_functional := is_unit_of_mem_growth_group σ on.2.2.2.2.1
  have h_loc_8808 := ((is_unit_of_mem_growth_group σ hΛ).map e.K.subtype.mapMatrix).mul (pair_exponential_eq mem_span_bounded_kernel_vectors)
  have fixed_subfield : MatrixExpression e.H e.μ (ϱ * w) (g' * Δ.k.map fun f => (ev f).1) :=
    ((MatrixExpression.reindex_bounded_family (h_loc_6352.mul (is_unit_of_mem_growth_group σ hw.1)) h_loc_8808 (by rw [← Matrix.mul_assoc]; exact finite_of_separating_valuations)).trans (MatrixExpression.reindex_bounded_family invariant_form_functional h_loc_8808 fg).symm).trans
      ⟨invariant_form_functional, _, Δ.iso.1.1.map (e.w.V.subtype.comp ev).mapMatrix, Δ.iso.2.1.map (e.w.V.subtype.comp ev), rfl⟩
  have constraint_indicator_product : ∀ η ∈ e.eventual_transform_set, ∀ c x h, EtaleSolution (Z.exists_congruent_factor η) c x h → MatrixExpression e.H e.μ h (ϱ * w) := fun η m c x h a =>
    let ⟨k, a, b, d⟩ := (add_le_mul_add_div _ _ _ _ az).2.2.2.2 η m c x h a
    MatrixExpression.trans ⟨isUnit_of_mul_isUnit_left (d ▸ fixed_subfield.u), k, is_unit_of_mem_growth_group σ a, b, d⟩ fixed_subfield.symm
  have h_loc_13736 : ∀ n : ℕ, γ ^ n ∈ e.eventual_transform_set ∧ γ ^ n ∈ exists_subgroup_matrix_decomposition D p 3 := fun n => by
    have : γ ^ n ∈ exists_subgroup_matrix_decomposition D p 3 := Nat.rec (pow_zero γ ▸ K.one_mem_matrix_set) (fun n ih => pow_succ γ n ▸ K.mul_mem_matrix_set ih h_loc_13039) n
    exact ⟨mem_integral_set_of_level_three this, this⟩
  have it : ∀ n : ℕ, ∃ Q', RationalAndLocalMatrixData (e.v.σ ^ n) Q Q' ∧ Y (c * (B + 1)) (P.exists_congruent_factor (γ ^ n)) (h₁.map (e.σ ^ n : e.K ≃+* e.K)) Q' := fun n => by
    induction n with
    | zero =>
      obtain ⟨-, _, _, a, -⟩ := minpoly_eq_of_monic_irreducible
      exact ⟨Q, local_matrix_data_pow_zero a, by rw [pow_zero, witt_lift_one_apply]; exact y⟩
    | succ n ih =>
      obtain ⟨Q', a, a'⟩ := ih
      obtain ⟨_, _, _, _, -, a2, -⟩ := id a
      have shifted_commutator_sandwich_eq_zero := integral_prime_of_group_and_rationality 1
      rw [pow_one] at shifted_commutator_sandwich_eq_zero
      obtain ⟨Q'', a3⟩ := (shifted_commutator_sandwich_eq_zero Q').1 _ _ _ a2
      refine ⟨Q'', ((integral_prime_of_group_and_rationality n Q).2 _ a).2.2.2.1 _ a3, ?_⟩
      rw [pow_succ', pow_succ', ← witt_lift_action_mul]
      exact adic_matrix_lifting_of_estimates.exists_alg_equiv_of_fixed_values _ _ _ _ _ _ a' (((shifted_commutator_sandwich_eq_zero P).2 _ exists_alg_equiv_of_fixed_values).2.1 _ (h_loc_13736 n).1) a3
  refine ⟨f * cG, h₁, Q, Z, Δ, ⟨y, x1⟩, ⟨h_le_8508, ev, g', on.1, on.2.1, fun i => (on.2.2.1 i).trans (Real.rpow_le_rpow_of_exponent_le p1.le ?_),
    Real.rpow_lt_one_of_one_lt_of_neg p1 (div_neg_of_neg_of_pos neg_one_lt_zero (Nat.cast_pos.2 (by omega))), on.2.2.2.2⟩,
    ⟨_, _, _, az, fixed_subfield.u, L.SurjectiveParabolicLieEndomorphism.mul ((exists_of_even_theta_bounds σ ℂ).product_automorphism_of_fixed_vectors on.2.2.2.2.1).2 (map_ad_intertwining Δ.iso.1.2 (e.w.V.subtype.comp ev))⟩, fun η j pp affine_row_derivative => ?_, Nat.mul_pos pair_eq_code_of_equality hG, ?_, (mul_dvd_mul f2 (dvd_mul_right _ _)).trans exists_continuous_polynomial_divided_difference, fun i => ?_⟩
  · rw [neg_div, neg_div]
    exact neg_le_neg (one_div_le_one_div_of_le symmetric_shear_conjugation (Nat.cast_le.2 (by omega)))
  · have h1 := adic_matrix_lifting_of_estimates.uniq _ _ _ _ _ _ _ (adic_matrix_lifting_of_estimates.hk _ _ _ _ η pp.1.1 y) (adic_matrix_lifting_of_estimates.fr _ _ _ _ j pp.1.2.1 y) pp.1.2.2 (fx j affine_row_derivative (conjugate_diagonal_sub_one_valuation_lt_one h_loc_6352 affine_row_derivative pp.2.2))
    have h2 := (n1 _ _ ((n1 _ _ (n1 _ _ ((n1 _ _ quadratic_forms_eq_sum_embeddings).2.2.1 η pp.1.1)).1).2.1 _ (.inl h1))).2.1 _ (.inl ((n1 _ _ quadratic_forms_eq_sum_embeddings).2.2.2.1 j))
    obtain ⟨c', x', h', a'⟩ := (add_le_mul_add_div _ _ _ _ az).1 η pp.1.1
    have h3 := (matrix_expression_mul_map (μ := e.μ) σ hw affine_row_derivative.2 (RingHom.id ℂ)).left h_loc_6352
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (matrix_local_condition_inv h_loc_6352).1, Matrix.one_mul, Matrix.mul_assoc] at h3
    have h4 := ((constraint_indicator_product η pp.1.1 _ _ _ a').trans h3).trans (fixed_subfield.left ((is_unit_of_mem_growth_group σ pp.1.2.1).map e.K.subtype.mapMatrix))
    exact (n1 _ _ h2).2.2.2.2 _ _ _ _ _ _ a' (az.exists_fraction_of_adjoin_eq j) h4.1 h4.f
  · exact (Nat.mul_le_mul f1 (show cG ≤ p by omega)).trans (pow_succ p cG ▸ Nat.pow_le_pow_right hp.out.pos (by omega))
  · have mul_vec_eq_zero_of_det_ne_zero := map_ring_bifiltration_exp_mul_exp.iterated_finite_family_bound (cG * i)
    have matrix_submodule_bound_combined := twisted_ratio_pow_mem_torus h_loc_6352 polynomial_atlas_data (f * i)
    rw [← pow_mul, mul_left_comm, ← mul_assoc f] at matrix_submodule_bound_combined
    rw [← mul_assoc] at mul_vec_eq_zero_of_det_ne_zero
    generalize f * cG * i = n at *
    obtain ⟨Q', a, a'⟩ := it n
    have h1 := adic_matrix_lifting_of_estimates.uniq _ _ _ _ _ _ _ (adic_matrix_lifting_of_estimates.hk _ _ _ _ _ (h_loc_13736 n).1 y) a' ((n1 _ _ (power_growth_estimate_of_le_pow _ _ _ m0).1).2.2.1 _ (h_loc_13736 n).1) mul_vec_eq_zero_of_det_ne_zero
    obtain ⟨Z', map_zeta_ratio_inv_action⟩ := (integral_prime_of_group_and_rationality n Z).1 _ _ _ az
    have h2 := (n1 _ _ ((n1 _ _ (n1 _ _ ((n1 _ _ quadratic_forms_eq_sum_embeddings).2.2.1 _ (h_loc_13736 n).1)).1).2.1 _ (.inl h1))).2.1 _
      (.inl ((((integral_prime_of_group_and_rationality n Q).2 _ a).1 _ _ map_zeta_ratio_inv_action).2.2 quadratic_forms_eq_sum_embeddings))
    obtain ⟨c', x', h', a1⟩ := (add_le_mul_add_div _ _ _ _ az).1 _ (h_loc_13736 n).1
    obtain ⟨c₂, x₂, x₃, h₂, a2, a3, -, y', u, u', E, m, root_system_element, d₂, cd₂, α₂, k₂, e1, e2, -⟩ := map_zeta_ratio_inv_action
    have h3 := (matrix_expression_mul_map (μ := e.μ) σ hw matrix_submodule_bound_combined (e.v.σ ^ n : ℂ ≃+* ℂ).toRingHom).left h_loc_6352
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (matrix_local_condition_inv h_loc_6352).1, Matrix.one_mul] at h3
    have h5 := ((constraint_indicator_product 1 gi.1 _ _ _ (by rw [witt_lift_one_apply]; exact a2)).map (e.v.σ ^ n : ℂ ≃+* ℂ).toRingHom).symm
    rw [Matrix.map_mul] at h5
    have h4 := ((constraint_indicator_product _ (h_loc_13736 n).1 _ _ _ a1).trans h3).trans h5
    obtain ⟨d₁, cd₁, α₁, k₁, spe_100, finite_prime_condition_of_max_valuation_diff, -⟩ := (n1 _ _ h2).2.2.2.2 _ _ _ _ _ _ a1 a3 h4.1 h4.f
    have projection_eq_of_bracket_eq_zero : 3 < p := by omega
    obtain ⟨u'', submodule_rank_bound, h_arg_12427⟩ := exists_homogeneous_monomial_sum p e eg (by omega) n _ _ _ m
    obtain rfl : u' = u'' := eq_of_all_level_congruences hp.out projection_eq_of_bracket_eq_zero fun M l => valuation_condition_iff_cartier_1.2 fun q =>
      (valuation_condition_iff_cartier_1.1 (root_system_element M l.1 l.2.2) q).symm.trans (valuation_condition_iff_cartier_1.1 (h_arg_12427 M l.1 l.2.2) q)
    have integral_polynomial_hypothesis_of_aux_conditions : skew_adjoint_of_hermitian_contraction p (α₁⁻¹ * α₂) * (u' * Z.a) = Z.a * γ ^ n := by
      rw [local_matrix_map_mul, Matrix.mul_assoc, ← show Z'.a = skew_adjoint_of_hermitian_contraction p α₂ * (u' * Z.a) from e2, finite_prime_condition_of_max_valuation_diff, ← Matrix.mul_assoc, K.pullback_factor_inv_mul k₁, Matrix.one_mul]
      rfl
    have valuation_map_eq_one_1 := K.mul_mem_matrix_set submodule_rank_bound h_le_8508
    obtain ⟨γ₀, analytic_at_of_local_condition, eval_zero_combination_eq_sq⟩ := K.exists_witness_of_equiv_pullbacks (K.weighted_pullback_comp (K.exists_left_inverse_pullback k₁) k₂) (cd₁.mul_left cd₂) three_pos (K.curve_point_vanishing_of_fiber_hypotheses projection_eq_of_bracket_eq_zero) (by
      rw [← Matrix.mul_one (skew_adjoint_of_hermitian_contraction p _), ← K.mul_inv_of_mem_fiber projection_eq_of_bracket_eq_zero valuation_map_eq_one_1.1, ← Matrix.mul_assoc, integral_polynomial_hypothesis_of_aux_conditions]
      exact K.mul_mem_matrix_set (K.mul_mem_matrix_set h_le_8508 (h_loc_13736 n).2) (K.inv_mem_matrix_set projection_eq_of_bracket_eq_zero valuation_map_eq_one_1))
    have h_loc_14860 : Z.y = arithmeticAction_1 γ₀ y' := by
      rw [← K.matrix_action_eq_arithmetic_action, ← eval_zero_combination_eq_sq, action_iff_mul_action, ← show Z'.y = integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials α₂ y' from e1, spe_100, ← action_iff_mul_action, K.inv_mul_of_weighted_pullback k₁, trace_one_ne_zero_of_finite_extension]
      rfl
    refine ⟨fun N => γ₀.1 * u N, skew_adjoint_of_hermitian_contraction p (inv_height_bound_iff_mul_mem γ₀) * u', C.mul _ (RingEquiv.refl ℂ) _ _ _ _ (fun _ => γ₀.1) m
      ((C.one _ (C.wf _ _ _ _ m).2.1 _ _).2 ⟨γ₀, analytic_at_of_local_condition, h_loc_14860, fun _ _ i j => by simp⟩), fun M a a' => valuation_condition_iff_cartier_1.2 fun q => ?_,
      by rw [← eval_zero_combination_eq_sq, Matrix.mul_assoc, integral_polynomial_hypothesis_of_aux_conditions]⟩
    rw [show integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le (γ₀.1 * u M) = inv_height_bound_iff_mul_mem γ₀ * integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le (u M) from coordinate_map_mul_vec _ _, local_matrix_map_mul]
    exact (cartier_sub_self (norm_nonneg _)).coeff_mul_sub_extremes_mem (valuation_condition_iff_cartier_1.1 (root_system_element M a a') q) (norm_nonneg _) (K.cartier_operator_of_transform _) root_system_element.int

end finite_scale_index.RankedValueSpace
