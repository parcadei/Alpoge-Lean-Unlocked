import P.ArithmeticAction_M86749
import P.ProjectionEqOfBracketEqZero_M34072
import P.IntegralBaseOfPositiveLevel_M95768
import P.WedgeDerivativePullbackSmul_M76441
import P.AlgebraicIndependentOfAdjoinEqTop_M38827

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.indexed_polynomial_row.R
open Matrix Module NumberField finite_scale_index.L finite_scale_index.fib_100 finite_scale_index.E SiegelGeometry.scalar_extension_condition_1
open multivariate_polynomial_analytic_hypothesis (Pad_200 Ari_100 SiegelGeneratorStep)
open scoped IntermediateField

abbrev BoundedAnalyticChart (k : Equ_100) : Subgroup (ℂ ≃+* ℂ) := fixingSubgroup (ℂ ≃+* ℂ) (k : Set ℂ)
theorem mem_stabilizer_iff_1 {k : Equ_100} {σ : ℂ ≃+* ℂ} : σ ∈ BoundedAnalyticChart k ↔ ∀ a ∈ k, σ a = a := mem_fixingSubgroup_iff _
open Polynomial in
theorem exists_finite_dimensional_coordinate_algebra (f1 : MatrixSubmoduleGeometry.constraint_indicator_product) {k k₂ : Equ_100} [FiniteDimensional ℚ k] [FiniteDimensional ℚ k₂] {H : Subgroup (BoundedAnalyticChart k)} (i : H.index ≠ 0)
    (h : ∀ g : BoundedAnalyticChart k, g.1 ∈ BoundedAnalyticChart k₂ → g ∈ H) : ∃ k' : Equ_100, FiniteDimensional ℚ k' ∧ k ≤ k' ∧
      finrank ℚ k' ≤ finrank ℚ k * H.index ∧ ∀ g : BoundedAnalyticChart k, g.1 ∈ BoundedAnalyticChart k' → g ∈ H := by
  classical
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element ℚ k₂
  have h1 : ∀ g : BoundedAnalyticChart k, g.1 θ = θ → g ∈ H := fun g e => h g (mem_stabilizer_iff_1.2 fun a u => DFunLike.congr_fun
    ((Field.primitive_element_iff_algHom_eq_of_eval' ℚ ℂ (fun _ => IsAlgClosed.splits _) θ).1 hθ
      (a₁ := g.1.toRingHom.toRatAlgHom.comp k₂.val) (a₂ := k₂.val) e) ⟨a, u⟩)
  obtain ⟨O, hO⟩ : ∃ O : Finset ℂ, ∀ z, z ∈ O ↔ ∃ g ∈ H, g.1 θ = z := Set.Finite.exists_finset
    ((Set.finite_range fun φ : k₂ →ₐ[ℚ] ℂ => φ θ).subset fun _ ⟨g, _, e⟩ => ⟨g.1.toRingHom.toRatAlgHom.comp k₂.val, e⟩)
  have h2 : ∀ σ : ℂ ≃+* ℂ, (∏ z ∈ O, (X - C z)).map σ.toRingHom = ∏ z ∈ O, (X - C (σ z)) := fun σ => by simp [Polynomial.map_prod]
  have h3 : ∀ g ∈ H, ∀ j, g.1 ((∏ z ∈ O, (X - C z)).coeff j) = (∏ z ∈ O, (X - C z)).coeff j := fun g u j =>
    (coeff_map g.1.toRingHom j).symm.trans (congrArg (coeff · j) ((h2 g.1).trans (Finset.prod_nbij' g.1 g⁻¹.1
      (fun z v => ((hO z).1 v).elim fun g' w => (hO _).2 ⟨g * g', H.mul_mem u w.1, congrArg g.1 w.2⟩)
      (fun z v => ((hO z).1 v).elim fun g' w => (hO _).2 ⟨g⁻¹ * g', H.mul_mem (H.inv_mem u) w.1, congrArg g⁻¹.1 w.2⟩)
      (fun z _ => g.1.symm_apply_apply z) (fun z _ => g.1.apply_symm_apply z) fun _ _ => rfl)))
  haveI := H.fintypeOfIndexNeZero i
  obtain ⟨k', a1, a2, a3, le_one_sub_inv_mul⟩ := f1 k (∏ z ∈ O, (X - C z)).support (fun j => (∏ z ∈ O, (X - C z)).coeff j)
    (Finset.univ.image fun (q : BoundedAnalyticChart k ⧸ H) j => q.out.1 ((∏ z ∈ O, (X - C z)).coeff j)) fun σ u => by
      obtain ⟨g, e⟩ := QuotientGroup.mk_out_eq_mul H ⟨σ, mem_stabilizer_iff_1.2 u⟩
      exact Finset.mem_image.2 ⟨_, Finset.mem_univ _, funext fun j => by rw [e]; exact congrArg σ (h3 g.1 g.2 j)⟩
  refine ⟨k', a1, a2, a3.trans (Nat.mul_le_mul_left _ (Finset.card_image_le.trans_eq Nat.card_eq_fintype_card.symm)), fun g u => ?_⟩
  have h4 : (∏ z ∈ O, (X - C z)).map g.1.toRingHom = ∏ z ∈ O, (X - C z) := Polynomial.ext fun j => (coeff_map _ j).trans
    (mem_stabilizer_iff_1.1 u _ ((em _).elim (fun v => le_one_sub_inv_mul ⟨j, v⟩) fun v => notMem_support_iff.1 v ▸ zero_mem k'))
  have h5 := congrArg (eval (g.1 θ)) ((h2 g.1).symm.trans h4)
  rw [eval_prod, eval_prod, Finset.prod_eq_zero ((hO θ).2 ⟨1, H.one_mem, rfl⟩) (by simp), eq_comm, Finset.prod_eq_zero_iff] at h5
  obtain ⟨_, v, e⟩ := h5
  obtain ⟨g', w, rfl⟩ := (hO _).1 v
  rw [eval_sub, eval_X, eval_C, sub_eq_zero] at e
  exact (H.mul_mem_cancel_left (H.inv_mem w)).1 (h1 _ ((congrArg g'⁻¹.1 e).trans (g'.1.symm_apply_apply _)))

variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {y : complex_coordinate_condition D.n ℝ} {k : Equ_100}
theorem exists_embedding_transcendental_image (c2 : F.card_common_zeros_le_of_not_dvd) (h : y ∈ D.X) {β : matrix_transformation_group D.n} (b : β ∈ D.norm_kronecker_eq_mul 3) (e : arithmeticAction_1 β y = y) : β = 1 := by
  have w : D.analytic_sequence_of_auxiliary_hypotheses ⊥ y = {y} := Set.eq_singleton_iff_unique_mem.2 ⟨local_approximation_bound.mem_analytic_sequence_of_transform h, fun x u => sub_eq_zero.1
    ((mul_vec_mem_of_generators (W := ⊥)).2 (fun a v => (Submodule.mem_bot ℚ).1 v ▸ funext fun _ => Rat.cast_zero) u.2)⟩
  have := (c2 D ⊥ y β b ⟨local_approximation_bound.bot_lie_subspace_properties h, fun _ _ _ => bot_le⟩ (by rw [w, Set.image_singleton, e])).2
  exact Units.ext (ext_iff_mulVec.2 fun a => integer_matrix_map_injective ((int_mul_vec_cast_rat _ a).trans ((this _ (mem_matrix_centralizer_iff.2 fun x u => by
    rw [(Submodule.mem_bot ℚ).1 u, ad_zero_2, zero_mulVec])).trans (congrArg prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (one_mulVec a).symm))))
theorem eventually_analytic_orbit_relation (m0 : integer_exponent_data) {σ y' u u'} (a : C.GaloisLevelCompatibility σ y y u) (b : C.GaloisLevelCompatibility σ y y' u') :
    ∃ β ∈ D.norm_kronecker_eq_mul 3, y' = arithmeticAction_1 β y ∧ ∀ N, 0 < N → ConjugatePeriodLattice N (u' N) (β.1 * u N) := by
  simpa using (m0 D (graded_matrix_ring C) σ y y u a).2.1 1 (one_mem _) y' u' ((local_approximation_bound.one_matrix_action y).symm ▸ b)
theorem lift_unique_of_jacobian (c2 : F.card_common_zeros_le_of_not_dvd) (m0 : integer_exponent_data) {σ u u'} (a : C.GaloisLevelCompatibility σ y y u) (b : C.GaloisLevelCompatibility σ y y u') (N : ℕ) (p : 0 < N) : ConjugatePeriodLattice N (u' N) (u N) := by
  obtain ⟨β, evr_100, blm_100, def_100⟩ := eventually_analytic_orbit_relation m0 a b
  simpa [exists_embedding_transcendental_image c2 (C.wf _ _ _ _ a).1 evr_100 blm_100.symm] using def_100 N p
theorem generated_le_of_subset {M M' : ℕ} (d : M ∣ M') : D.norm_kronecker_eq_mul M' ≤ D.norm_kronecker_eq_mul M := Subgroup.closure_mono fun _ h => ⟨h.1, conjugate_period_lattice_of_dvd_1 d h.2⟩
theorem exists_finite_valuation_neighborhood (lv : F.CanonicalHeights_1) (c2 : F.card_common_zeros_le_of_not_dvd) (m0 : integer_exponent_data) (integral_base_of_positive_level : multivariate_polynomial_condition_29) (h : C.GeneratedFunctionAlgebra k y) {M : ℕ} (p : 0 < M) (d : 3 ∣ M) : ∃ k₂ : Equ_100,
    FiniteDimensional ℚ k₂ ∧ ∀ σ ∈ BoundedAnalyticChart k₂, ∀ u, C.GaloisLevelCompatibility σ y y u → ConjugatePeriodLattice M (u M) 1 := by
  obtain ⟨B, z⟩ := C.base M p d
  haveI := h.2.1
  haveI := IntermediateField.adjoin.finiteDimensional z.isIntegral
  have a1 : ∀ σ : ℂ ≃+* ℂ, σ (C.ζ M) = C.ζ M → ∀ u, C.GaloisLevelCompatibility σ y y u → ∃ β ∈ D.norm_kronecker_eq_mul 3, arithmeticAction_1 β y ∈ D.X ∧ ConjugatePeriodLattice M (β.1 * u M) 1 ∧
      SiegelGeometry.HomogeneousEliminationData (fun i => σ (C.θ M y i)) (C.θ M (arithmeticAction_1 β y)) := fun σ e u m => by
    obtain ⟨y', u', m', c⟩ := (C.ex M σ p d e).1 y h.1
    obtain ⟨β, evr_100, rfl, def_100⟩ := eventually_analytic_orbit_relation m0 m m'
    exact ⟨β, evr_100, (C.wf _ _ _ _ m').2.1, conjugate_period_lattice_trans (is_symm_congr (def_100 M p)) c, ((C.ex M σ p d e).2 _ _ _ m' c).2.2⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (B.model.ne y h.1)
  have a2 : ∀ i, IsIntegral ℚ (C.θ M y i / C.θ M y j) := fun i => by
    haveI : Countable (matrix_transformation_group D.n) := (Units.val_injective (α := transform_compatible D.n ℤ)).countable (β := Fin D.n → Fin D.n → ℤ)
    refine isIntegral_trans (A := ↥(k ⊔ ℚ⟮C.ζ M⟯)) _ (IsAlgebraic.isIntegral ((SiegelGeometry.F.height_bound_reduction SiegelGeometry.F.siegel_zilber_pink_height_bound_1 (k ⊔ ℚ⟮C.ζ M⟯).toSubfield
      N.IntermediateFieldIntegrality_2.lie_102).2.1 _ ((Set.countable_range fun β => C.θ M (arithmeticAction_1 β y) i / C.θ M (arithmeticAction_1 β y) j).mono ?_)))
    rintro _ ⟨σ, s, rfl⟩
    obtain ⟨u, m⟩ := (integral_base_of_positive_level D C k y h).2.1 σ fun a v => s a (le_sup_left (α := Equ_100) v)
    obtain ⟨β, -, -, -, b⟩ := a1 σ (s _ (le_sup_right (α := Equ_100) (IntermediateField.mem_adjoin_simple_self ℚ _))) u m
    exact ⟨β, (descends_to_subfield.ratio_eq_of_homogeneous_elimination_1 b i j).trans (map_div₀ σ _ _).symm⟩
  refine ⟨.adjoin ℚ (insert (C.ζ M) (Set.range fun i => C.θ M y i / C.θ M y j)), IntermediateField.finiteDimensional_adjoin
    (Set.forall_mem_insert.2 ⟨z.isIntegral, Set.forall_mem_range.2 a2⟩), fun σ s u m => ?_⟩
  replace s := fun a v => mem_stabilizer_iff_1.1 s a (IntermediateField.subset_adjoin ℚ _ v)
  obtain ⟨β, evr_100, blm_100, def_100, t, t0, par_102⟩ := a1 σ (s _ (.inl rfl)) u m
  obtain ⟨γ, c1, h_loc_22604⟩ := (B.sep y h.1 _ blm_100).1 ⟨t * σ (C.θ M y j) / C.θ M y j, div_ne_zero (mul_ne_zero t0 (σ.map_ne_zero_iff.2 hj)) hj,
    par_102.trans (funext fun i => by
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, div_mul_comm, ← s (C.θ M y i / C.θ M y j) (.inr ⟨i, rfl⟩),
        mul_left_comm, ← map_mul, div_mul_cancel₀ _ hj])⟩
  obtain rfl : γ = β := inv_mul_eq_one.1 (exists_embedding_transcendental_image c2 h.1 (mul_mem (inv_mem (generated_le_of_subset d c1)) evr_100) (by
    rw [local_approximation_bound.matrix_mul_action_eq_comp_apply, h_loc_22604, ← local_approximation_bound.matrix_mul_action_eq_comp_apply, inv_mul_cancel, local_approximation_bound.one_matrix_action]))
  exact conjugate_period_lattice_trans (one_mul (u M) ▸ is_symm_congr (conjugate_period_lattice_mul (((lv D M).1 γ).1 c1).2 conjugate_period_lattice_refl) :) def_100
theorem rep (c2 : F.card_common_zeros_le_of_not_dvd) (m0 : integer_exponent_data) (integral_base_of_positive_level : multivariate_polynomial_condition_29) (tendsto_padic_of_pow_dvd_sub : polynomial_approximation_condition) (h : C.GeneratedFunctionAlgebra k y) :
    ∃ ρ : BoundedAnalyticChart k → ℕ → transform_compatible D.n ℤ, (∀ g, C.GaloisLevelCompatibility g.1 y y (ρ g)) ∧ SubmoduleLimitModel D ρ := by
  choose ρ m using fun g : BoundedAnalyticChart k => (integral_base_of_positive_level D C k y h).2.1 g.1 (mem_stabilizer_iff_1.1 g.2)
  exact ⟨ρ, m, fun g => have w := C.wf _ _ _ _ (m g); ⟨w.2.2.1, fun N p => ⟨lift_unique_of_jacobian c2 m0 (u := fun _ => 1) ((C.one y h.1 _ _).2
    ⟨1, one_mem _, (local_approximation_bound.one_matrix_action y).symm, fun _ _ => conjugate_period_lattice_refl⟩) (m 1) N p, fun N' d => w.2.2.2.1 N' N p d,
    fun g' => lift_unique_of_jacobian c2 m0 (C.mul _ _ _ _ _ _ _ (m g') (m g)) (m (g * g')) N p, fun a => (w.2.2.2.2 N p a).1,
    fun z c => tendsto_padic_of_pow_dvd_sub D C _ _ _ _ (m g) z (fun x => ext_iff_mulVec.2 fun b => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, (c x trivial).2 b trivial]) N p⟩⟩⟩
theorem valuation_le_one_of_aut {k' : Equ_100} (h : C.GeneratedFunctionAlgebra k y) (l : k ≤ k') (f : FiniteDimensional ℚ k') : C.GeneratedFunctionAlgebra k' y :=
  ⟨h.1, f, l h.2.2.1, fun i j => l (h.2.2.2 i j)⟩
theorem norm_embedding_le_mul_height_of_ne_zero {k' : Equ_100} {η η' : ℝ} (h : C.arithmetic_point_condition k y η) (l : k ≤ k') (e : η ≤ η') : C.arithmetic_point_condition k' y η' :=
  ⟨h.1.trans e, h.2.imp fun _ h => ⟨h.1, fun i => ⟨l (h.2 i).1, (h.2 i).2.1, fun σ => ((h.2 i).2.2 σ).trans (Real.exp_le_exp.2 e)⟩⟩⟩
theorem witt_level_representation_bound {p E E' M M' : ℕ} {v : Pad_200 p} {x : complex_coordinate_condition D.n ℝ} (h : SiegelGeneratorStep C v E M' x y) (l : E ≤ E') (d : M ∣ M') :
    SiegelGeneratorStep C v E' M x y := fun κ m f a b => by
  obtain ⟨α, j, a1, a2, a3, ⟨i, A, le_one_sub_inv_mul⟩, iterate_two_pow_le_ack⟩ := h κ m f ⟨a.1, a.2.1, fun γ u => a.2.2 γ (generated_le_of_subset d u)⟩ b
  obtain ⟨c, rfl⟩ := d
  have : (0 : ℝ) < E := Nat.cast_pos.2 ((pow_pos v.hp.1.pos j).trans_le a2)
  refine ⟨α, j, a1, a2.trans l, a3, ⟨i, (c : ℤ) • A, le_one_sub_inv_mul.trans (Matrix.ext fun _ _ => by
    simp only [multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le, Matrix.smul_apply, map_apply, smul_eq_mul]; push_cast; ring)⟩, iterate_two_pow_le_ack.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 v.hp.1.pos) (by gcongr))
      (pow_nonneg (Real.iSup_nonneg fun _ => v.ν.nonneg _) κ))⟩
variable (S : DerivationEmbeddingInvariance)
theorem minimal_prime_eq_ker_aeval (f1 : MatrixSubmoduleGeometry.constraint_indicator_product) (lv : F.CanonicalHeights_1) (c2 : F.card_common_zeros_le_of_not_dvd) (m0 : integer_exponent_data) (integral_base_of_positive_level : multivariate_polynomial_condition_29) (tendsto_padic_of_pow_dvd_sub : polynomial_approximation_condition) {M Y : ℕ} {𝒢 : ConvexEquivariantParametrization D M} {η : ℝ}
    (h : (S.C D).GeneratedFunctionAlgebra k y) (h' : (S.C D).arithmetic_point_condition k y η) (p : 0 < M) (d : 3 ∣ M) (g : ∀ ρ : BoundedAnalyticChart k → _, (∀ g, (S.C D).GaloisLevelCompatibility g.1 y y (ρ g)) →
      SubmoduleLimitModel D ρ → ∃ G₁ : Subgroup (BoundedAnalyticChart k), G₁.index ≠ 0 ∧ G₁.index ≤ Y ∧ ∀ g ∈ G₁, (ρ g (M ^ 3)).map (Int.cast : ℤ → ZMod (M ^ 3)) ∈ 𝒢) :
    ∃ k' : Equ_100, FiniteDimensional ℚ k' ∧ finrank ℚ k' ≤ finrank ℚ k * Y ∧ ∀ (k'' : Equ_100) (X : ℝ), FiniteDimensional ℚ k'' → k' ≤ k'' →
      η ≤ X → finrank ℚ k'' ≤ X → CentralFixedElement S M 𝒢 k'' X y := by
  obtain ⟨ρ, m, r⟩ := rep c2 m0 integral_base_of_positive_level tendsto_padic_of_pow_dvd_sub h
  obtain ⟨G₁, g1, g2, lift_compatibility_of_intertwining⟩ := g ρ m r
  have projection_eq_of_bracket_eq_zero := pow_pos p 3
  obtain ⟨k₂, _, o⟩ := exists_finite_valuation_neighborhood lv c2 m0 integral_base_of_positive_level h projection_eq_of_bracket_eq_zero (d.trans (dvd_pow_self M three_ne_zero))
  let φ : BoundedAnalyticChart k →* transform_compatible D.n (ZMod (M ^ 3)) := ⟨⟨fun g => (ρ g (M ^ 3)).map (Int.castRingHom _), (local_conjugacy_of_period_lattice.1 ((r 1).2 _ projection_eq_of_bracket_eq_zero).1).trans
    (Matrix.map_one _ (map_zero _) (map_one _))⟩, fun g g' => (local_conjugacy_of_period_lattice.1 (((r g).2 _ projection_eq_of_bracket_eq_zero).2.2.1 g')).trans Matrix.map_mul⟩
  have i := Subgroup.index_dvd_of_le (le_sup_left : G₁ ≤ G₁ ⊔ φ.ker)
  haveI := h.2.1
  obtain ⟨k', a1, a2, a3, le_one_sub_inv_mul⟩ := exists_finite_dimensional_coordinate_algebra f1 (k₂ := k₂) (ne_zero_of_dvd_ne_zero g1 i) fun g u => Subgroup.mem_sup_right
    ((local_conjugacy_of_period_lattice.1 (o _ u _ (m g))).trans (Matrix.map_one _ (map_zero _) (map_one _)))
  refine ⟨k', a1, a3.trans (Nat.mul_le_mul_left _ ((Nat.le_of_dvd g1.bot_lt i).trans g2)), fun k'' X f l e e' =>
    ⟨valuation_le_one_of_aut h (a2.trans l) f, norm_embedding_le_mul_height_of_ne_zero h' (a2.trans l) e, e', fun u ⟨σ, s, w⟩ => ?_⟩⟩
  obtain ⟨a, u1, b, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := Subgroup.mem_sup_of_normal_right.1 (le_one_sub_inv_mul ⟨σ, mem_stabilizer_iff_1.2 fun a v => s a (l (a2 v))⟩
    (mem_stabilizer_iff_1.2 fun a v => s a (l v)))
  have := congrArg φ triple_sub_one_mul_eq_zero
  rw [map_mul, mem_subfield_of_algebraic_sequence, mul_one] at this
  exact Set.mem_of_eq_of_mem ((local_conjugacy_of_period_lattice.1 (lift_unique_of_jacobian c2 m0 (m ⟨σ, _⟩) w _ projection_eq_of_bracket_eq_zero)).trans this.symm) (lift_compatibility_of_intertwining a u1)
variable {S} {U 𝔱 : RootCorootAxioms D.n} {t x δ} {E E' : ℕ}
theorem _root_.finite_scale_index.indexed_polynomial_row.Gal_100.le (h : Gal_100 D y U t E x 𝔱 δ) (l : E ≤ E') : Gal_100 D y U t E' x 𝔱 δ :=
  ⟨h.tor, ⟨h.reg.1, h.reg.2.1.imp fun _ u => ⟨u.1.trans l, u.2⟩, h.reg.2.2⟩, h.sub⟩
theorem centralizes_of_mem_fixed_subspace (c : D.exists_common_valuation_denominator 𝔱 = 𝔱) {z} (u : z ∈ derivation_residue_set 𝔱) : ∀ a ∈ 𝔱, centralizes_rational_vector D z a := fun a v =>
  mem_centralizer_iff_ad_mul_vec_eq_zero.1 (c.symm ▸ rational_cast_mem_real_span v : cartier_operator_of_perfect_field a ∈ derivation_residue_set (D.exists_common_valuation_denominator 𝔱)) z u
theorem _root_.finite_scale_index.indexed_polynomial_row.Gal_100.symplectic_similitude_product_transport (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (h : Gal_100 D y U t E x 𝔱 δ) : ∀ z ∈ D.X, W.aeval_eq_zero_iff_of_prime_relation δ z = z ↔ z = x := by
  have a : ∀ z, W.aeval_eq_zero_iff_of_prime_relation δ z = z ↔ z ∈ derivation_residue_set 𝔱 := fun z => ⟨fun e => mem_real_span_of_rational_duals.2 fun φ => (h.tor.2.2 _).2 ((linear_map_comp_rat_mul_vec φ δ z).symm.trans
    (congrArg _ e)), fun u => (mul_vec_mem_of_generators (W := LinearMap.eqLocus (exists_positive_trace_ratio δ).mulVecLin LinearMap.id)).2 (fun b v =>
      (lifted_matrix_mul_vec δ b).trans (congrArg cartier_operator_of_perfect_field ((h.tor.2.2 b).1 v))) u⟩
  have b : ∀ z ∈ derivation_residue_set 𝔱, fib_100.ComplexVectorPairData D 𝔱 0 z := fun z u => ⟨aeval_complex_zero_iff ▸ zero_mem _, fun c v _ => centralizes_of_mem_fixed_subspace h.tor.2.1 u c v⟩
  exact fun z u => (a z).trans ⟨fun v => InvariantSubmodule.complex_vector_pair_unique polynomial_continuity_2 (lie_compatible_of_small_range h.tor.1) ⟨u, sub_mem v h.tor.1.2.2⟩ (b z v) (b x h.tor.1.2.2),
    fun e => e ▸ h.tor.1.2.2⟩
theorem exists_coprime_common_cube_multiple {q : ℕ} (h : q.Coprime 3) (B : ℕ) : ∃ M₀, 0 < M₀ ∧ 3 ∣ M₀ ∧ M₀.Coprime q ∧ ∀ M ≤ B, 0 < M → M.Coprime q → M ^ 3 ∣ M₀ :=
  ⟨3 * ∏ M ∈ (Finset.Icc 1 B).filter (·.Coprime q), M ^ 3, Nat.mul_pos three_pos (Finset.prod_pos fun _ u =>
    pow_pos (Finset.mem_Icc.1 (Finset.mem_filter.1 u).1).1 3), dvd_mul_right _ _, h.symm.mul_left (Nat.Coprime.prod_left fun _ u =>
      (Finset.mem_filter.1 u).2.pow_left 3), fun _ a b c => (Finset.dvd_prod_of_mem _ (Finset.mem_filter.2
        ⟨Finset.mem_Icc.2 ⟨b, a⟩, c⟩)).mul_left 3⟩

theorem theta_valuation_of_approximation (f1 : MatrixSubmoduleGeometry.constraint_indicator_product) (lv : F.CanonicalHeights_1) (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (c2 : F.card_common_zeros_le_of_not_dvd) (m0 : integer_exponent_data) (integral_base_of_positive_level : multivariate_polynomial_condition_29) (t1 : polynomial_family_property_1) (local_condition_of_not_dvd : polynomial_analyticity_condition_1)
    (tendsto_padic_of_pow_dvd_sub : polynomial_approximation_condition) (S : DerivationEmbeddingInvariance) : number_field_local_bound_4 S := by
  intro iso canonical_theta_relation core minimal_engel_le_of_mem D U₀ D' h_arg_12012 s1 cr s2
  obtain ⟨n, core⟩ := core D D' cr
  obtain ⟨block_matrix_complexity_bound, minimal_engel_le_of_mem⟩ := minimal_engel_le_of_mem D cr n
  obtain ⟨pre_100, iso⟩ := iso D cr
  obtain ⟨c, core⟩ := core ((2 * pre_100 + 4) * block_matrix_complexity_bound)
  obtain ⟨coordinate_field_const, canonical_theta_relation⟩ := canonical_theta_relation (n + 1) D U₀ D' h_arg_12012 s1 cr s2
  haveI : NumberField (⊥ : Equ_100) := ⟨⟩
  obtain ⟨c₁, evr_100⟩ : Int_100 fun W => (3 * (W + (NumberField.discr (⊥ : Equ_100)).natAbs)) ^ coordinate_field_const := by pb
  obtain ⟨c₂, blm_100⟩ : Int_100 fun W => (3 * ((W + W ^ c₁ + 2) ^ c + W * W ^ c₁ + W)) ^ coordinate_field_const := by pb
  obtain ⟨c₃, def_100⟩ : Int_100 fun W => (W + W ^ c₁ + W ^ c₂ + 2) ^ c + W ^ c₁ * W ^ c₂ := by pb
  obtain ⟨c₄, par_102⟩ : Int_100 fun W => W ^ c₃ * (3 * W ^ c₃ + W) ^ c₃ := by pb
  refine ⟨2 * c₄, fun y hy y' hy' k η U U' t B β e e' ψ ist_101 h1 ite_101 h2 gp ex exi_145 exists_ring_maps_with_nilpotent_images transcendence_basis_specialization_step => ?_⟩
  specialize canonical_theta_relation y hy y' hy' k η U U' t B β e e' ψ ist_101 h1 ite_101 h2 gp ex exi_145 exists_ring_maps_with_nilpotent_images transcendence_basis_specialization_step
  have x0 : ∀ W : ℕ, finrank ℚ k + η + B + 2 ≤ W → finrank ℚ k ≤ W ∧ B ≤ W ∧ 2 ≤ W ∧ η ≤ W := fun W w => by
    have := h1.1
    have : (0 : ℝ) ≤ B := B.cast_nonneg
    have : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
    exact ⟨Nat.cast_le.1 (show (_ : ℝ) ≤ _ by linarith), Nat.cast_le.1 (show (_ : ℝ) ≤ _ by linarith),
      Nat.cast_le.1 (show ((2 : ℕ) : ℝ) ≤ _ by push_cast; linarith), by linarith⟩
  have deformed_anticommutator : (2 : ℝ) ≤ finrank ℚ k + η + B + 2 := le_add_of_nonneg_left (by have := h1.1; positivity)
  beta_reduce at canonical_theta_relation ⊢
  generalize (finrank ℚ k + η + B + 2 : ℝ) = X at canonical_theta_relation x0 deformed_anticommutator
  have norm_sq_mul_pow_le_sum_of_squares : ∀ (d : ℤ) (r W W' a : ℕ), X ≤ W → W ≤ W' → d.natAbs ≤ W' → r ≤ W' →
      (a : ℝ) ≤ (X + Real.log |(d : ℝ)| + Real.log r) ^ coordinate_field_const → a ≤ (3 * W') ^ coordinate_field_const := fun d r W W' a tez_100 twm_100 analytic_tensor_entry invariant_period_coefficient h => by
    rw [← Int.cast_abs, ← Nat.cast_natAbs] at h
    rw [← Nat.cast_le (α := ℝ)] at twm_100 analytic_tensor_entry invariant_period_coefficient ⊢
    have := Real.log_le_self (Nat.cast_nonneg d.natAbs)
    have := Real.log_le_self (Nat.cast_nonneg r)
    exact h.trans ((pow_le_pow_left₀ (by positivity) (by push_cast; linarith) coordinate_field_const).trans_eq (Nat.cast_pow _ _).symm)
  have fx : ∀ {z} {V : RootCorootAxioms D.n} {σ u}, (∀ a ∈ V, centralizes_rational_vector D z a) → (S.C D).GaloisLevelCompatibility σ z z u → admissible_matrix_sequence V u := fun h m N p a v i =>
    t1 D _ _ _ _ m a (h _ v) N i p
  have pair : ∀ W r : ℕ, X ≤ W → r ≤ W → 0 < r → 3 ∣ r → ∃ q N, q.Coprime r ∧ N + q ≤ W ^ c₃ ∧ chart_valuation_level_condition ψ q N := fun W r tez_100 twm_100 tendsto_inv_pow_at_top_zero add_le_mul_add_div => by
    obtain ⟨analytic_tensor_entry, invariant_period_coefficient, h_le_6298, exponent_table⟩ := x0 W tez_100
    obtain ⟨p, v, E₁, P, p1, p2, projection_eq_of_bracket_eq_zero⟩ := canonical_theta_relation ⊥ r (by simp) tendsto_inv_pow_at_top_zero
    replace p2 := (norm_sq_mul_pow_le_sum_of_squares _ r W _ (p + E₁) tez_100 le_self_add le_add_self (twm_100.trans le_self_add) (by exact_mod_cast p2)).trans (evr_100 W h_le_6298)
    obtain ⟨K, _, shifted_commutator_sandwich_eq_zero, mul_106⟩ := core y y' U U' t W β e e' ψ P ⟨⟨gp.eventually_common_zero_condition.1, gp.eventually_common_zero_condition.2.imp fun _ u => ⟨u.1.trans invariant_period_coefficient, u.2⟩⟩, gp.block_perturbation_estimate.1,
      fun i => (gp.block_perturbation_estimate.2.1 i).trans (Int.ofNat_le.2 invariant_period_coefficient), gp.block_perturbation_estimate.2.2⟩ ex (exi_145.imp fun _ u => ⟨u.1.trans invariant_period_coefficient, u.2⟩) exists_ring_maps_with_nilpotent_images
    have c1 := v.hp.1.coprime_iff_not_dvd.2 p1
    obtain ⟨x, 𝔱, δ, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, -⟩ := projection_eq_of_bracket_eq_zero 3 ⟨three_pos, dvd_rfl, (c1.coprime_dvd_right add_le_mul_add_div).symm⟩
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := (mul_106 p E₁ x 𝔱 δ v.hp.1 bracket_quadratic_form_le definable_formula_exists_arrays eva_104).1.trans (Nat.pow_le_pow_left (show _ ≤ W + W ^ c₁ + 2 by omega) c)
    obtain ⟨p', v', E₂, P', transpose_mul_form_eq_form_mul, closed_pair_orbit_bound, mul_vec_mem⟩ := canonical_theta_relation K (r * p) (shifted_commutator_sandwich_eq_zero.trans n.le_succ) (Nat.mul_pos tendsto_inv_pow_at_top_zero v.hp.1.pos)
    replace closed_pair_orbit_bound := (norm_sq_mul_pow_le_sum_of_squares _ _ W _ (p' + E₂) tez_100 le_add_self (ad_mul_vec_eq_inclusion_mul_ad_mul_projection.trans (le_self_add.trans le_self_add)) ((Nat.mul_le_mul twm_100
      (le_self_add.trans p2)).trans (le_add_self.trans le_self_add)) (by exact_mod_cast closed_pair_orbit_bound)).trans (blm_100 W h_le_6298)
    have curve_point_vanishing_of_fiber_hypotheses := c1.mul_left (v'.hp.1.coprime_iff_not_dvd.2 transpose_mul_form_eq_form_mul).coprime_mul_right_right
    have ne : p ≠ p' := fun e => transpose_mul_form_eq_form_mul (e ▸ dvd_mul_left p r)
    have padic_value_prime_zpow := isLeast_csInf (s := {N | chart_valuation_level_condition ψ (p * p') N}) (exists_local_bound_of_lie_factor_iso lie_normalizer_reduction_1 gp.eventually_common_zero_condition.1.1 ex.1 exists_ring_maps_with_nilpotent_images _)
    generalize sInf {N | chart_valuation_level_condition ψ (p * p') N} = N at padic_value_prime_zpow
    obtain ⟨M₀, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2⟩ := exists_coprime_common_cube_multiple (curve_point_vanishing_of_fiber_hypotheses.coprime_dvd_right add_le_mul_add_div) (N ^ c)
    obtain ⟨x, 𝔱, δ, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, -, definable_exists_finite_coefficient_data, -⟩ := projection_eq_of_bracket_eq_zero M₀ ⟨m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply.coprime_mul_right_right⟩
    obtain ⟨x', h_arg_1795, δ', -, normal_level_polynomial_bound, definable_determinant_product_equations, h_loc_15742, -, definable_exists_det_product⟩ := mul_vec_mem M₀ ⟨m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply.coprime_mul_left_right⟩
    replace definable_formula_exists_arrays := definable_formula_exists_arrays.le (E' := E₁ + E₂) le_self_add
    replace normal_level_polynomial_bound := normal_level_polynomial_bound.le (E' := E₁ + E₂) le_add_self
    refine ⟨p * p', N, curve_point_vanishing_of_fiber_hypotheses, le_trans (Nat.add_le_add ?_ (Nat.mul_le_mul (le_self_add.trans p2) (le_self_add.trans closed_pair_orbit_bound))) (def_100 W h_le_6298), padic_value_prime_zpow.1⟩
    obtain h | ⟨D₁, Γ, M, A, 𝒢, Y, d, R, g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, polynomial_bound_of_joint_filtration, determinant_bounds_of_local_subgroups, continuous_polynomial_of_lie_reduction, matrix_bound_of_auxiliary_estimates, local_valuation_bound_holds_2⟩ := (mul_106 p _ x 𝔱 δ v.hp.1 bracket_quadratic_form_le definable_formula_exists_arrays
      (eva_104.imp fun _ u => ⟨u.1.trans le_self_add, u.2⟩)).2 p' x' h_arg_1795 δ' N v'.hp.1 ne (curve_point_vanishing_of_fiber_hypotheses.coprime_dvd_right add_le_mul_add_div) normal_level_polynomial_bound
        (definable_determinant_product_equations.imp fun _ u => ⟨u.1.trans le_add_self, u.2⟩) h_loc_15742 padic_value_prime_zpow
    · exact h.trans (Nat.pow_le_pow_left (by omega) c)
    have mixed_anticommutator_eq_scaled_delta : ∀ a i, a ≤ Y ^ i → i ≤ 2 * pre_100 + 4 → (a : ℝ) ≤ Y ^ (2 * pre_100 + 4) := fun a i u w => by
      exact_mod_cast u.trans (Nat.pow_le_pow_right (by omega) w)
    have sp : ∀ {x h_arg_2064 δ}, Gal_100 D y U t (E₁ + E₂) x h_arg_2064 δ → h_arg_2064 = 𝔱 ∨ h_arg_2064 = h_arg_1795 → ∃ k' : Equ_100, FiniteDimensional ℚ k' ∧
        finrank ℚ k' ≤ Y ^ (pre_100 + 1) ∧ ∀ k'' : Equ_100, FiniteDimensional ℚ k'' → k' ≤ k'' → (finrank ℚ k'' : ℝ) ≤ Y ^ (2 * pre_100 + 4) →
          CentralFixedElement S M 𝒢 k'' (Y ^ (2 * pre_100 + 4)) x := fun T o => by
      obtain ⟨N', n1, power_growth_estimate_of_le_pow⟩ := T.reg.2.1
      obtain ⟨k₁, a1, a2, a3⟩ := iso _ _ N' T.reg.1 power_growth_estimate_of_le_pow T.tor.1.1 (T.symplectic_similitude_product_transport polynomial_continuity_2)
      have le_one_sub_inv_mul := Nat.pow_le_pow_left (show N' + 2 ≤ Y by omega) pre_100
      obtain ⟨k', iterate_two_pow_le_ack, iterate_ack_le_higher_ack, a7⟩ := minimal_prime_eq_ker_aeval S f1 lv c2 m0 integral_base_of_positive_level tendsto_padic_of_pow_dvd_sub a1 a3 g1.2.2.1.1 g1.2.2.1.2.1 fun ρ m r => local_valuation_bound_holds_2 _ ρ (fun _ _ => 0) r
        (o.elim (fun e => .inl fun g => e ▸ fx (centralizes_of_mem_fixed_subspace T.tor.2.1 T.tor.1.2.2) (m g))
          fun e => .inr (.inl fun g => e ▸ fx (centralizes_of_mem_fixed_subspace T.tor.2.1 T.tor.1.2.2) (m g)))
      exact ⟨k', iterate_two_pow_le_ack, iterate_ack_le_higher_ack.trans (Nat.mul_le_mul_right Y (a2.trans le_one_sub_inv_mul)), fun k'' f l =>
        a7 k'' _ f l (by exact_mod_cast mixed_anticommutator_eq_scaled_delta _ _ le_one_sub_inv_mul (by omega))⟩
    obtain ⟨k₁, _, a1, a2⟩ := sp definable_formula_exists_arrays (.inl rfl)
    obtain ⟨k₂, _, a3, le_one_sub_inv_mul⟩ := sp normal_level_polynomial_bound (.inr rfl)
    obtain ⟨ρ', m', r'⟩ := rep c2 m0 integral_base_of_positive_level tendsto_padic_of_pow_dvd_sub ite_101
    obtain ⟨k₃, _, iterate_two_pow_le_ack, iterate_ack_le_higher_ack⟩ := minimal_prime_eq_ker_aeval S f1 lv c2 m0 integral_base_of_positive_level tendsto_padic_of_pow_dvd_sub ist_101 h1 g1.2.2.1.1 g1.2.2.1.2.1 fun ρ m r => local_valuation_bound_holds_2 _ ρ ρ' r (.inr (.inr ⟨r', fun g =>
      ⟨local_condition_of_not_dvd D _ _ _ _ U (m g) gp.eventually_common_zero_condition.1.1, fx (fun a u => gp.block_perturbation_estimate.1.2 a u.1 ((ad_mul_vec_eq_neg_swap _ _).trans (neg_eq_zero.2 u.2))) (m g),
        transcendence_basis_specialization_step _ _ _ (mem_stabilizer_iff_1.1 g.2) (m g) (m' g)⟩⟩))
    have a7 := mixed_anticommutator_eq_scaled_delta _ _ ((IntermediateField.finrank_sup_le (k₁ ⊔ k₂) k₃).trans ((Nat.mul_le_mul ((IntermediateField.finrank_sup_le
      k₁ k₂).trans (Nat.mul_le_mul a1 a3)) (iterate_two_pow_le_ack.trans (Nat.mul_le_mul_right Y (show _ ≤ Y by omega)))).trans_eq (by ring))) le_rfl
    have iterate_ack_six_le_ack_eight := mixed_anticommutator_eq_scaled_delta Y 1 (pow_one Y).ge (by omega)
    have hierarchy_le_of_domain_vector := number_field_polynomial_data_2 M level_subgroup_of_matrix_and_polynomial g1.2.2.1.1 lift_compatibility_of_intertwining
    obtain ⟨f1, f2, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine, bracket_eq_zero_of_fixed, bracket_map_of_fixed_vector, ι, Y', trace_matrix_mul_vec_eq_zero, measure_bound_at_eight, measure_condition_nine⟩ := g1
    have := minimal_engel_le_of_mem D₁ _ Γ M A 𝒢 (k₁ ⊔ k₂ ⊔ k₃) x y x' p p' v v' _ Y d R ⟨f1, f2, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine.trans iterate_ack_six_le_ack_eight, bracket_eq_zero_of_fixed.trans iterate_ack_six_le_ack_eight, bracket_map_of_fixed_vector.trans iterate_ack_six_le_ack_eight, ι, Y', trace_matrix_mul_vec_eq_zero,
      measure_bound_at_eight.trans iterate_ack_six_le_ack_eight, measure_condition_nine⟩ g2 (a2 _ inferInstance (le_sup_left.trans le_sup_left) a7) (iterate_ack_le_higher_ack _ _ inferInstance le_sup_right
        (exponent_table.trans (mixed_anticommutator_eq_scaled_delta W 1 (by rw [pow_one]; omega) (by omega))) a7) (le_one_sub_inv_mul _ inferInstance (le_sup_right.trans le_sup_left) a7) ne lift_compatibility_of_intertwining
      (by exact_mod_cast mixed_anticommutator_eq_scaled_delta (E₁ + E₂ + Y + p + p') 2 (by nlinarith) (by omega)) (witt_level_representation_bound definable_exists_finite_coefficient_data le_self_add hierarchy_le_of_domain_vector)
      (witt_level_representation_bound definable_exists_det_product le_add_self hierarchy_le_of_domain_vector) continuous_polynomial_of_lie_reduction matrix_bound_of_auxiliary_estimates
    rw [← pow_mul] at this
    exact absurd (by exact_mod_cast this) determinant_bounds_of_local_subgroups.not_ge
  obtain ⟨W, tez_100, twm_100, analytic_tensor_entry⟩ : ∃ W : ℕ, X ≤ W ∧ 3 ≤ W ∧ W ≤ X ^ 2 := by
    have := Nat.ceil_lt_add_one (zero_le_two.trans deformed_anticommutator)
    have := Nat.le_ceil X
    exact ⟨⌈X⌉₊ + 1, by push_cast; linarith, Nat.succ_le_succ (Nat.cast_le.1 (deformed_anticommutator.trans this :)), by push_cast; nlinarith⟩
  obtain ⟨q, N, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, j, definable_exists_finite_coefficient_data⟩ := pair W 3 tez_100 twm_100 three_pos dvd_rfl
  obtain ⟨q', N', normal_level_polynomial_bound, definable_determinant_product_equations, h_loc_15742, j', definable_exists_det_product⟩ := pair (3 * W ^ c₃ + W) (3 * q) (tez_100.trans (Nat.cast_le.2 le_add_self)) (by omega)
    (Nat.mul_pos three_pos (Nat.pos_of_ne_zero fun e => by simp [e] at bracket_quadratic_form_le)) (dvd_mul_right _ _)
  obtain ⟨a, b, h⟩ := Nat.Coprime.cast (R := ℤ) (normal_level_polynomial_bound.coprime_mul_left_right.pow j' j)
  refine ⟨N * N', ⟨Nat.mul_pos eva_104 h_loc_15742, 0, fun i l => ?_⟩, ?_⟩
  · convert ((definable_exists_det_product i l).smul (a * N)).add ((definable_exists_finite_coefficient_data i l).smul (b * N')) using 1
    have := congrArg (Int.cast (R := ℂ)) h
    simp only [Matrix.smul_apply, smul_eq_mul, zsmul_eq_mul]
    push_cast at this ⊢
    linear_combination -(N * N' * ψ i l) * this
  · rw [pow_mul]
    refine le_trans ?_ (pow_le_pow_left₀ W.cast_nonneg analytic_tensor_entry c₄)
    exact_mod_cast (Nat.mul_le_mul (le_self_add.trans definable_formula_exists_arrays) (le_self_add.trans definable_determinant_product_equations)).trans (par_102 W (by omega))

end finite_scale_index.indexed_polynomial_row.R
