import P.EquivariantDomainMap_M96860
import P.ExistsCompatibleLevelOperators_M83538
import P.IntegralFieldRealization_M17284
import P.MRingComplexityFiltration_M36148
import P.TrdegOfIndependentCoordinatePolynomial_M99357
import P.ExistsGeometricBoundOfGenerators_M57893

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.has_prescribed_valuation_exponents
open Matrix Finset IsHypersurfacePresentation finite_scale_index.L Complex
open integral_matrix_polynomial_bound (Frame AnalyticLocalSection Over WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses)
open RankedValueSpace (RationalMatrixAlgebraConditions transform_compatible_at SelfAdjointLieProjection ControlledFiberMap differential_family_bound dist_le_of_observable_family_close RingBifiltration valuation_transform_condition differential_transform_compatible)

variable {D : IsHypersurfacePresentation} {y : complex_coordinate_condition D.n ℝ}
section
variable {s : integral_matrix_polynomial_bound.ValuativeRankOneBounds} {E : Matrix (Fin s.N) (Fin D.n) ℂ}
def transfer_derivation_bounds (s : integral_matrix_polynomial_bound.ValuativeRankOneBounds) (E : Matrix (Fin s.N) (Fin D.n) ℂ) (y : complex_coordinate_condition D.n ℝ) : transform_compatible s.N ℂ := ad s.L ℂ (E *ᵥ (I • block_mem_lie_algebra_iff y))
theorem coordinate_eq_zero_of_single_mem_span {u v : complex_coordinate_condition s.N ℂ} (h : ∀ a b, (s.w a : ℕ) + s.w b = 2 → u a = 0 ∨ v b = 0) : u ⬝ᵥ scaled_mul_mem_filtration s.L ℂ *ᵥ v = 0 := by
  simp only [dotProduct, mulVec, mul_sum]
  refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
  by_cases c : (s.w a : ℕ) + s.w b = 2
  · rcases h a b c with z | z <;> simp [z]
  have : (s.L.c a * s.L.c b).trace = 0 := sum_eq_zero fun i _ => mul_apply.trans (sum_eq_zero fun j _ => by_contra fun z => by
    have := s.transfer_invariant_valuation_predicate a j i (left_ne_zero_of_mul z)
    have := s.transfer_invariant_valuation_predicate b i j (right_ne_zero_of_mul z)
    omega)
  simp [scaled_mul_mem_filtration, this]
variable (F : Frame s y E)
include F
theorem lie_bracket_intertwining (v : complex_coordinate_condition s.N ℂ) : ∃ z, E *ᵥ z = v :=
  (Submodule.eq_top_of_finrank_eq (S := LinearMap.range E.mulVecLin) (F.1.trans (by simp))).ge trivial
theorem analytic_growth_of_local_bounds {A B : transform_compatible s.N ℂ} (h : A * E = B * E) : A = B := ext_of_mulVec_single fun i => by
  obtain ⟨z, e⟩ := lie_bracket_intertwining F (Pi.single i 1)
  rw [← e, mulVec_mulVec, h, mulVec_mulVec]
theorem snd_eq_projection_zeta (z : complex_coordinate_condition D.n ℂ) : transfer_derivation_bounds s E y *ᵥ E *ᵥ z = E *ᵥ ad D.L ℂ (I • block_mem_lie_algebra_iff y) *ᵥ z := by rw [mulVec_mulVec, transfer_derivation_bounds, ← F.2.1, mulVec_mulVec]
theorem row {a : Fin s.N} (h : s.w a = 0) (z : complex_coordinate_condition D.n ℂ) : (E *ᵥ D.pm y *ᵥ z) a = (E *ᵥ z) a :=
  (dotProduct_mulVec (E a) _ z).trans (congrArg (· ⬝ᵥ z) ((F.2.2.2.2 a).2 h))
variable (hy : y ∈ D.X)
include hy
theorem low {a : Fin s.N} (h : s.w a = 0) (v : complex_coordinate_condition s.N ℂ) : (transfer_derivation_bounds s E y *ᵥ v) a = v a := by
  obtain ⟨z, rfl⟩ := lie_bracket_intertwining F v
  have : D.pm y * ad D.L ℂ (I • block_mem_lie_algebra_iff y) = D.pm y := by
    rw [ad_smul_of_comm_ring, pm, complex_structure_intertwine, smul_mul_assoc, sub_mul, smul_mul_smul_comm, I_mul_I, mul_smul_comm, ← pow_succ, ad_cube_eq_neg (local_approximation_bound.mem_homogeneous_system hy),
      ← pow_two, smul_neg, sub_neg_eq_add, neg_one_smul, neg_add_eq_sub]
  rw [snd_eq_projection_zeta F, ← row F h, mulVec_mulVec z, this, row F h]
theorem eq_zero_of_weight_eq_zero {Z : complex_coordinate_condition s.N ℂ} (f : Mri_100 s.w (ad s.L ℂ Z)) {a : Fin s.N} (h : s.w a = 0) : Z a = 0 := by
  rw [← low F hy h Z, transfer_derivation_bounds, ad_mul_vec_eq_neg_swap, Pi.neg_apply, neg_eq_zero]
  refine sum_eq_zero (s := univ) fun c _ => mul_eq_zero.2 ((eq_or_ne (s.w c) 0).symm.imp (fun x => f a c (h ▸ x.bot_lt)) fun x => ?_)
  rw [← row F x, pm, complex_structure_intertwine, pow_two]
  simp [mulVec_smul, smul_mulVec, sub_mulVec, ← mulVec_mulVec, ad_mul_vec_self_1]
theorem parabolic_conjugation_integrality (k : (scaled_mul_mem_filtration s.L ℚ).det ≠ 0) : MonodromySubspaceConditions s.w (transfer_derivation_bounds s E y) := fun i j l => by
  have nd : ∀ u : complex_coordinate_condition s.N ℂ, (∀ v, u ⬝ᵥ scaled_mul_mem_filtration s.L ℂ *ᵥ v = 0) → u = 0 := fun u h => eq_zero_of_vecMul_eq_zero (M := scaled_mul_mem_filtration s.L ℂ)
    (fun z => k (Rat.cast_injective (α := ℂ) (((Rat.castHom ℂ).map_det _).trans ((congrArg det (Matrix.ext fun _ _ =>
      Rat.cast_intCast _)).trans (z.trans Rat.cast_zero.symm)))))
    (funext fun a => (dotProduct_single_one _ a).symm.trans ((dotProduct_mulVec _ _ _).symm.trans (h (Pi.single a 1))))
  have sk := ad_skew_adjoint (L := s.L) (E *ᵥ (I • block_mem_lie_algebra_iff y))
  change ∀ u v, (transfer_derivation_bounds s E y *ᵥ u) ⬝ᵥ _ = -(u ⬝ᵥ scaled_mul_mem_filtration s.L ℂ *ᵥ transfer_derivation_bounds s E y *ᵥ v) at sk
  have mid : ∀ v a, s.w a ≠ 2 → (transfer_derivation_bounds s E y *ᵥ transfer_derivation_bounds s E y *ᵥ v - transfer_derivation_bounds s E y *ᵥ v) a = 0 := fun v a h => by
    obtain ⟨z, rfl⟩ := lie_bracket_intertwining F v
    have : ad D.L ℂ (I • block_mem_lie_algebra_iff y) * ad D.L ℂ (I • block_mem_lie_algebra_iff y) - ad D.L ℂ (I • block_mem_lie_algebra_iff y) = (2 : ℂ) • D.exi_101 y := by
      rw [ad_smul_of_comm_ring, exi_101, complex_structure_intertwine, smul_mul_smul_comm, I_mul_I, smul_neg, smul_inv_smul₀ two_ne_zero, pow_two, neg_one_smul, neg_add_rev,
        sub_eq_add_neg]
    rw [snd_eq_projection_zeta F, snd_eq_projection_zeta F, ← mulVec_sub, mulVec_mulVec z, ← sub_mulVec, this, smul_mulVec, mulVec_smul, Pi.smul_apply]
    exact smul_eq_zero_of_right _ ((dotProduct_mulVec (E a) _ z).trans (by rw [(F.2.2.2.2 a).1 h, zero_dotProduct]))
  have e : ∀ a, (s.w a : ℕ) ≠ s.w j → (Pi.single j 1 : complex_coordinate_condition s.N ℂ) a = 0 := fun a x => Pi.single_eq_of_ne (fun z => x (by rw [z])) 1
  rw [show transfer_derivation_bounds s E y i j = (transfer_derivation_bounds s E y *ᵥ Pi.single j 1) i by simp]
  by_cases c : s.w i = 0
  · rw [low F hy c, c]; simp [Pi.single_apply]
  by_cases c' : s.w j = 2
  · rw [eq_neg_of_add_eq_zero_left (nd (transfer_derivation_bounds s E y *ᵥ Pi.single j 1 + Pi.single j 1) fun v => by
      rw [add_dotProduct, sk, neg_add_eq_sub, ← dotProduct_sub, ← mulVec_sub]
      exact coordinate_eq_zero_of_single_mem_span fun a b x => (eq_or_ne (s.w b) 0).symm.imp (fun z => e a (by omega)) fun z => sub_eq_zero.2 (low F hy z v).symm),
      Pi.neg_apply, Pi.single_apply]
    split_ifs with x
    · rw [x, c']; norm_num
    · exact neg_zero
  have u := mid (Pi.single j 1) i (by omega)
  rw [eq_neg_of_add_eq_zero_left (nd (transfer_derivation_bounds s E y *ᵥ transfer_derivation_bounds s E y *ᵥ Pi.single j 1 + transfer_derivation_bounds s E y *ᵥ Pi.single j 1) fun v => by
    rw [add_dotProduct, sk, sk, sk, neg_neg, ← sub_eq_add_neg, ← dotProduct_sub, ← mulVec_sub]
    exact coordinate_eq_zero_of_single_mem_span fun a b x => (eq_or_ne (s.w b) 2).imp (fun z => e a (by omega)) (mid v b)), Pi.sub_apply, Pi.neg_apply] at u
  rw [show (s.w i : ℕ) = 1 by omega, Nat.cast_one, sub_self, ite_self]
  linear_combination -u / 2
end

variable {C : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] (e : RationalMatrixAlgebraConditions D C p) {R : Type} [CommRing R]
abbrev ad_mul_vec_decomposition : Ideal e.W := Ideal.span {(p : e.W)}
structure IrreducibleChartCriterion : Prop where
  exists_polynomial_split_frame : RankedValueSpace.polynomial_valuation_condition_13
  exists_bounded_degree_coefficients : RankedValueSpace.automorphic_norm_condition_1
  c2 : F.card_common_zeros_le_of_not_dvd
  ok : ∀ M, ∀ a ∈ e.𝒜 M, (∃ φ, integral_matrix_polynomial_bound.Lift a φ) ∧ ∀ φ, integral_matrix_polynomial_bound.Lift a φ → ∀ x G, transform_compatible_at e a e.valuation_ring_endomorphism x G → ControlledFiberMap p e.H (e.exi_103 a φ) e.valuation_ring_endomorphism x G
  fb : ∀ M, ∀ a ∈ e.𝒜 M, ∀ φ, integral_matrix_polynomial_bound.Lift a φ → ∀ x, ∃ G, ControlledFiberMap p e.H (e.exi_103 a φ) e.valuation_ring_endomorphism x G
  wn : ∀ M, ∀ a ∈ e.𝒜 M, ∀ φ, integral_matrix_polynomial_bound.Lift a φ → ∀ x G, ControlledFiberMap p e.H (e.exi_103 a φ) e.valuation_ring_endomorphism x G → differential_family_bound p e.H e.μ ⊤ G
  ty : ∀ M, ∀ a ∈ e.𝒜 M, ∀ φ, integral_matrix_polynomial_bound.Lift a φ → ∀ x x' Y, SelfAdjointLieProjection e.H (e.exi_103 a φ) (ad_mul_vec_decomposition e) x x' Y →
    growth_subalgebra.coordinate_integrality_condition_1 (ad_mul_vec_decomposition e) Y 1 ∧ (RingBifiltration e.H e.μ Y → x' = x)
  nat : ∀ M M', ∀ a ∈ e.𝒜 M, ∀ b ∈ e.𝒜 M', ∀ φ φ' η Γ, integral_matrix_polynomial_bound.Lift a φ → integral_matrix_polynomial_bound.Lift b φ' → integral_matrix_polynomial_bound.Flat a b η Γ → ∀ x x' Y Y',
    SelfAdjointLieProjection e.H (e.exi_103 a φ) (ad_mul_vec_decomposition e) x x' Y → SelfAdjointLieProjection e.H (e.exi_103 b φ') (ad_mul_vec_decomposition e) (x.comp η) (x'.comp η) Y' → Y' * Γ.map x = Γ.map x' * Y
theorem bounded_polynomial_field_transfer (exists_polynomial_split_frame : RankedValueSpace.polynomial_valuation_condition_13) (exists_bounded_degree_coefficients : RankedValueSpace.automorphic_norm_condition_1) (c2 : F.card_common_zeros_le_of_not_dvd) (ok : RankedValueSpace.prime_integrality_condition_1) (ty : RankedValueSpace.ranked_value_intermediate_field_condition) (nat : RankedValueSpace.padic_intertwiner_criterion) (fb : RankedValueSpace.ComplexMatrixHypotheses) (exists_congruent_lift_of_small_coordinates : RankedValueSpace.is_admissible_selector) :
    RankedValueSpace.uniform_matrix_algebra_condition fun e _ => IrreducibleChartCriterion e := fun D C g S => by
  obtain ⟨c₀, -, h0⟩ := ok D C g S
  obtain ⟨c₁, -, h1⟩ := ty _ _ _ g.hH.1
  obtain ⟨c₂, -, h2⟩ := nat _ _ _ g.hH.1
  obtain ⟨c₃, -, h3⟩ := fb _ _ _ g.hH.1
  obtain ⟨c₄, -, h4⟩ := exists_congruent_lift_of_small_coordinates _ _ _ g.hH.1
  refine ⟨c₀ + c₁ + c₂ + c₃ + c₄ + 4, by omega, fun p _ e x l => ?_⟩
  replace h0 := h0 p e x (by omega)
  subst x
  obtain ⟨-, pad, -, affine_lie_morphism_of_torsion_fixed, -⟩ := exists_bounded_degree_coefficients.2 p e.toLoc
  have mu : ∀ i, |e.H.wt i ⬝ᵥ e.μ| ≤ 1 := fun i => abs_le.2 (by have := e.hH.2.2 i; omega)
  have hp := e.v.hp.1
  have pd : RankedValueSpace.BoundedMatrixComparison p (ad_mul_vec_decomposition e) p := ⟨pad.1, pad.1, pad.2, Ideal.mem_span_singleton_self _, Ideal.mem_span_singleton_self _,
    exists_adic_divided_powers hp (by omega) pad.2⟩
  refine ⟨exists_polynomial_split_frame, exists_bounded_degree_coefficients, c2, fun M a m => ⟨(h0 M a m).1, fun φ f x G ⟨ψ, k, u⟩ => ((h0 M a m).2 ψ k).2 φ f _ _ x G pad affine_lie_morphism_of_torsion_fixed u⟩,
    fun M a m φ f x => (h3 ⊤ p e.μ hp (by omega) mu _ _ _ ((h0 M a m).2 φ f).1 _ _ x pad affine_lie_morphism_of_torsion_fixed).1.exists,
    fun M a m φ f x G u => ((h3 ⊤ p e.μ hp (by omega) mu _ _ _ ((h0 M a m).2 φ f).1 _ _ x pad affine_lie_morphism_of_torsion_fixed).2 G u).1,
    fun M a m φ f x x' Y t => ?_, fun M M' a m b m' φ φ' η Γ f f' fl x x' Y Y' t t' =>
      h2 ⊤ p e.μ hp (by omega) mu _ _ _ ((h0 M a m).2 φ f).1 _ _ _ _ ⊤ η Γ ((h0 M' b m').2 φ' f').1 (fun i => ?_) _ _ x x' Y Y' pd t.1 t t'⟩
  · have T := fun x x' => h1 ⊤ p e.μ hp (by omega) mu _ _ _ ((h0 M a m).2 φ f).1 _ _ _ x x' pd
    have dyadic_quadratic_valuation_bound : dist_le_of_observable_family_close (ad_mul_vec_decomposition e) x x := fun r => sub_self (x r) ▸ zero_mem _
    obtain ⟨⟨Y₁, u, w⟩, z⟩ := T x x dyadic_quadratic_valuation_bound
    obtain rfl : Y₁ = 1 := (z _ u).1.1.1.mul_left_cancel ((w _ ((z _ u).2.2.2 x _ dyadic_quadratic_valuation_bound u)).trans (mul_one _).symm)
    have ex : RankedValueSpace.ex e.H ((p : e.W) • (0 : complex_coordinate_condition e.s.N e.W)) = 1 := by simp [RankedValueSpace.ex, ad_zero_2]
    exact ⟨((T x x' t.1).2 Y t).2.1, fun fl => ((h4 ⊤ p e.μ hp (by omega) mu _ _ _ ((h0 M a m).2 φ f).1 _ _ _ x pd).1 0
      fun i z => (z rfl).elim).unique ⟨t.1, Y, t, ((congrArg (Y * ·) ex).trans (mul_one Y)).symm ▸ fl⟩
        ⟨dyadic_quadratic_valuation_bound, 1, u, ((one_mul _).trans ex).symm ▸ fun i j l => one_apply_ne fun z => l.ne (by rw [z])⟩⟩
  · have := fl i
    rw [← e.hH.2.1] at this
    simpa only [differential_transform_compatible, RationalMatrixAlgebraConditions.exi_103, RingHom.id_apply, a.dt, ite_smul, one_smul, zero_smul, sum_ite_eq, mem_univ, if_true] using this

theorem dual_filtration_iff {G : transform_compatible e.s.N R} : RingBifiltration e.H e.μ G ↔ Mri_100 e.s.w G := forall₂_congr fun i j => imp_congr_left (by
  have := e.hH.2.2 i; have := e.hH.2.2 j; omega)
theorem is_unit_iff_one_le_valuation_1 {z : e.w.V} : IsUnit z ↔ 1 ≤ e.v.ν z := ⟨fun h => by
  obtain ⟨b, x⟩ := h.exists_right_inv
  have := congrArg (fun t : e.w.V => e.v.ν t) x
  simp only [MulMemClass.coe_mul, OneMemClass.coe_one, map_mul, map_one] at this
  exact this.ge.trans (mul_le_of_le_one_right (e.v.ν.nonneg _) ((e.valuation_le_pow_of_mem_pow _).1 b.2)), fun h => .of_mul_eq_one
    ⟨z.1⁻¹, (e.valuation_le_pow_of_mem_pow _).2 (map_inv₀ e.v.ν z.1 ▸ inv_le_one_of_one_le₀ h)⟩ (Subtype.ext (mul_inv_cancel₀ (e.v.ν.pos_iff.1 (one_pos.trans_le h))))⟩
theorem valuation_rat_lt_one {z : ℂ} : e.w.V.valuation z < 1 ↔ e.v.ν z < 1 := by
  rcases eq_or_ne z 0 with rfl | x
  · simp
  rw [← not_le, ← not_le, ← inv_le_one₀ (e.v.ν.pos x), ← inv_le_one₀ ((Valuation.pos_iff _).2 x), ← map_inv₀, ← map_inv₀,
    ValuationSubring.valuation_le_one_iff, e.valuation_le_pow_of_mem_pow]
theorem etale_coordinates_of_unit_jacobian (exists_polynomial_split_frame : RankedValueSpace.polynomial_valuation_condition_13) (exists_bounded_degree_coefficients : RankedValueSpace.automorphic_norm_condition_1) {M : ℕ} (a : AnalyticLocalSection e.w C e.s M) (x : a.R →+* e.w.V) (f : Fin e.s.m → a.R)
    (blo_104 : IsUnit (x (of fun i j => a.d i (f j)).det)) (hf : ∀ j, x (f j) ∈ e.ι.range) : ∃ ξ : a.R →+* e.W, e.ι.comp ξ = x := by
  obtain ⟨⟨-, h, homogeneous_relation_matrix⟩, pad, -, -, -, -, derivation_residue_set, -⟩ := exists_bounded_degree_coefficients.2 p e.toLoc
  have inj : Function.Injective e.ι := fun a b h => Subtype.ext (Subtype.ext (congrArg (fun t : e.w.V => t.1) h))
  have mm : ∀ z : e.w.V, z ∈ IsLocalRing.maximalIdeal _ ↔ e.v.ν z < 1 := fun z => (is_unit_iff_one_le_valuation_1 e).not.trans not_le
  have un : ∀ a, IsUnit (e.ι a) → IsUnit a := fun a h => by
    replace h : 1 ≤ e.v.ν a.1 := (is_unit_iff_one_le_valuation_1 e).1 h
    exact .of_mul_eq_one ⟨a.1⁻¹, (e.valuation_le_pow_of_mem_pow _).2 ((map_inv₀ e.v.ν a.1.1).trans_le (inv_le_one_of_one_le₀ h))⟩
      (Subtype.ext (mul_inv_cancel₀ fun z => by rw [z] at h; norm_num at h))
  obtain ⟨f₀, exists_unique_adic_variable_lift, -⟩ := a.exists_unique_adic_variable_lift
  obtain ⟨s, exists_common_period_mod_ideal⟩ := exists_finite_generators_mod_prime exists_unique_adic_variable_lift
  obtain ⟨_, ⟨S, rfl⟩, l, H⟩ := local_residue_presentation (exists_polynomial_split_frame p _ _ a.t ⟨a.aeval_mem_span_of_quotient_span, a.tendsto_of_completion_fixed⟩ a.exists_unique_adic_variable_lift) a.dt e.ι pad.2 (fun z => by
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact (derivation_residue_set z).imp fun b k => (Ideal.Quotient.eq.2 ((mm _).2 k)).symm)
    ((Ideal.ext fun b => Ideal.Quotient.eq_zero_iff_mem.trans (not_congr ⟨un b, fun u => u.map e.ι⟩)).trans
      (homogeneous_relation_matrix.trans (congrArg (Ideal.span {·}) (Subtype.ext e.hϖ)))) un exists_common_period_mod_ideal blo_104 hf
  obtain ⟨ρ, h_loc_7310, family_projection_1, hρ⟩ : ∃ ρ : ℝ, ρ < 1 ∧ 0 ≤ ρ ∧ ∀ z ∈ S, e.v.ν z.1 ≤ ρ := by
    obtain ⟨z, m, k⟩ := (S.image (fun z => e.v.ν z.1) ∪ {0}).exists_max_image id (by simp)
    refine ⟨z, ?_, k 0 (by simp), fun y h => k _ (mem_union_left _ (mem_image_of_mem _ h))⟩
    rcases mem_union.1 m with m | m
    · obtain ⟨y, h, rfl⟩ := mem_image.1 m
      exact (mm y).1 (l (Ideal.subset_span h))
    · exact mem_singleton.1 m ▸ one_pos
  have ad : ∀ (r : ℝ) (y z : e.w.V), e.v.ν y.1 ≤ r → e.v.ν z.1 ≤ r → e.v.ν (y + z).1 ≤ r := fun r y z a b =>
    (e.v.nonarchimedean_sum_le_one_mul _ _).trans (max_le a b)
  have P : ∀ n, ∀ z ∈ Ideal.span (S : Set e.w.V) ^ n, e.v.ν z.1 ≤ ρ ^ n := fun n => by
    induction n with
    | zero => exact fun z _ => (e.valuation_le_pow_of_mem_pow _).1 z.2
    | succ n ih =>
      refine fun z m => Submodule.mul_induction_on (C := fun z => e.v.ν z.1 ≤ ρ ^ (n + 1)) (pow_succ (Ideal.span (S : Set e.w.V)) n ▸ m)
        (fun y a z b => ?_) (ad _)
      refine (map_mul e.v.ν y.1 z.1).trans_le (pow_succ ρ n ▸ mul_le_mul (ih y a) ?_ (e.v.ν.nonneg _) (pow_nonneg family_projection_1 n))
      exact Submodule.span_induction (p := fun z _ => e.v.ν z.1 ≤ ρ) hρ (e.v.ν.map_zero.trans_le family_projection_1) (fun y z _ _ => ad _ y z)
        (fun c z _ k => ((map_mul e.v.ν c.1 z.1).trans_le (mul_le_of_le_one_left (e.v.ν.nonneg _) ((e.valuation_le_pow_of_mem_pow _).1 c.2))).trans k) b
  have K : ∀ r, (x r).1 ∈ e.K := fun r => (e.hK.2 _).2 fun ε k => by
    obtain ⟨n, u⟩ := exists_pow_lt_of_lt_one k h_loc_7310
    obtain ⟨b, w⟩ := H n r
    obtain ⟨c, m, z⟩ := (e.hK.2 _).1 b.1.2 ε k
    exact ⟨c, m, sub_add_sub_cancel (x r).1 b.1.1 c ▸ Top.AbsoluteValueExtension.abs_add_lt e.v.nonarchimedean_sum_le_one_mul ((P n _ w).trans_lt u) z⟩
  exact ⟨((e.w.V.subtype.comp x).codRestrict e.K K).codRestrict e.W fun r => (x r).2, rfl⟩
theorem nilpotent_matrix_lifting (exists_polynomial_split_frame : RankedValueSpace.polynomial_valuation_condition_13) (exists_bounded_degree_coefficients : RankedValueSpace.automorphic_norm_condition_1) : factors_through_of_is_unit_jacobian := fun _ _ _ _ => ⟨1, one_pos, fun _ _ e _ _ _ a _ => etale_coordinates_of_unit_jacobian e exists_polynomial_split_frame exists_bounded_degree_coefficients a⟩

end finite_scale_index.has_prescribed_valuation_exponents
