import P.PolynomialFiltrationCondition_M73633
import P.UniformArithmeticBounds_M18775
import P.CoordinateExtensionality_M29533
import P.ExistsUniformTraceBound_M21989
import P.AlgebraicIndependentOfAdjoinEqTop_M79938

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.G
open finite_scale_index finite_scale_index.RationalBoxApproximation finite_scale_index.fib_100 finite_scale_index.fib_100.BoundedMatrixComparison Matrix MvPolynomial Set PolynomialMethods.U.CoordinateComplexityBounds
open PolynomialMatrix_4 (is_relative_polynomial_zero_locus CommonFormallyEtaleHypersurfaceChart)
open SiegelGeometry (HomogeneousEliminationData)
open SiegelGeometry.F (exists_valuation_comparison_family FilteredMatrixExpansion)
variable {D D' E : IsHypersurfacePresentation} {M R d δ : ℕ} {K : IntermediateField ℚ ℂ} {κ : Type} [Fintype κ]

section
omit [Fintype κ]
variable {x y z : κ → ℂ}
theorem polarization_symm (h : HomogeneousEliminationData x y) : HomogeneousEliminationData y x := let ⟨s, a, e⟩ := h; ⟨s⁻¹, inv_ne_zero a, by rw [e, inv_smul_smul₀ a]⟩
theorem div_eq_of_homogeneous_elimination_1 (h : HomogeneousEliminationData x y) (h' : HomogeneousEliminationData y z) : HomogeneousEliminationData x z :=
  let ⟨s, a, e⟩ := h; let ⟨t, b, e'⟩ := h'; ⟨t * s, mul_ne_zero b a, by rw [e', e, mul_smul]⟩
theorem theta_elimination_iff {c} (a : x c ≠ 0) (frame_residual : y ≠ 0) : HomogeneousEliminationData x y ↔ ∀ i, eval y (X i - C (x i / x c) * X c) = 0 := by
  simp only [map_sub, map_mul, eval_X, eval_C, sub_eq_zero]
  refine ⟨fun ⟨s, _, e⟩ i => by simp only [e, Pi.smul_apply, smul_eq_mul]; field_simp, fun h => ?_⟩
  have e : y = (y c / x c) • x := funext fun i => by rw [h i, Pi.smul_apply, smul_eq_mul]; ring
  exact ⟨_, fun b => frame_residual (by rw [e, b, zero_smul]), e⟩
theorem sum_smul_mul_prod_distrib {S : Subfield ℂ} {a : ℂ} (h : a ∈ S) (i c : κ) : CommonFormallyEtaleHypersurfaceChart S 1 (X i - C a * X c) := by
  classical
  have k : ∀ (i : κ) m, (X i : MvPolynomial κ ℂ).coeff m ∈ S := fun i m => by
    rw [X, coeff_monomial]
    split_ifs
    exacts [one_mem _, zero_mem _]
  exact ⟨⟨1, le_rfl, (isHomogeneous_X ℂ i).sub (isHomogeneous_C_mul_X a c)⟩, fun m => by
    rw [coeff_sub, coeff_C_mul]; exact sub_mem (k i m) (mul_mem h (k c m))⟩
end
theorem mem_of_homogeneous_elimination {B : Type} {Y V : Set B} {θ : B → κ → ℂ} {S : Set ℂ} (h : is_relative_polynomial_zero_locus Y θ S δ V) {σ : ℂ ≃+* ℂ} (f : ∀ z ∈ S, σ z = z)
    {a b} (u : a ∈ V) (w : b ∈ Y) (p : HomogeneousEliminationData (fun i => σ (θ a i)) (θ b)) : b ∈ V := by
  obtain ⟨T, t, rfl⟩ := h
  obtain ⟨s, -, e⟩ := p
  refine ⟨w, fun P m => ?_⟩
  obtain ⟨⟨k, -, q⟩, c⟩ := t P m
  have := (map_eval σ.toRingHom _ P).symm.trans ((congrArg _ (u.2 P m)).trans (map_zero _))
  rw [show map σ.toRingHom P = P from MvPolynomial.ext _ _ fun n => (coeff_map _ _ _).trans (f _ (c n))] at this
  rw [e]
  exact (ev_algebra_map_mul q s _).trans (mul_eq_zero_of_right _ this)
theorem countable_of_number_field_bound (h : complex_intermediate_field_bound d K) : Countable K.toSubfield ∧ 0 < d := by
  obtain ⟨m, t, L, -, h1, h2, rfl⟩ := h
  have : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max
    (IntermediateField.adjoin ℚ (range t)) L).trans (max_le ((IntermediateField.cardinalMk_adjoin_le _ _).trans
      (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl)) le_rfl))
  exact ⟨this, Module.finrank_pos.trans_le h2⟩
theorem exists_number_field_containing_dependents (fl : PolynomialMethods.K.power_series_valuation_hypothesis) (b : ContainsSpecialLinear_1 R) (h : complex_intermediate_field_bound d K) : ∃ K', complex_intermediate_field_bound (d * A 1 R) K' ∧ K ≤ K' ∧ ∀ z, is_dependent_over_set R z → z ∈ K' := by
  obtain ⟨-, -, ζ, ⟨P, p0, p1, -, p2⟩, i, e, -⟩ := fl R {z | is_dependent_over_set R z} b fun _ => id
  obtain ⟨m, t, L, a1, a2, a3, rfl⟩ := h
  have j : IsIntegral (IntermediateField.adjoin ℚ (range t)) ζ := i.tower_top
  have := IntermediateField.adjoin.finiteDimensional j
  exact ⟨_, ⟨m, t, L ⊔ IntermediateField.adjoin _ {ζ}, a1, IntermediateField.finiteDimensional_sup _ _,
    (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul a3 ((IntermediateField.adjoin.finrank j).trans_le
      ((Polynomial.natDegree_le_of_dvd (minpoly.dvd _ ζ ((Polynomial.aeval_map_algebraMap _ ζ P).trans p2))
        (Polynomial.map_ne_zero_iff (RingHom.injective_int _) |>.2 p0)).trans (Polynomial.natDegree_map_le.trans p1)))), rfl⟩,
    fun _ u => le_sup_left (a := L) u, fun z u => (IntermediateField.adjoin_simple_le_iff
      (K := (L ⊔ IntermediateField.adjoin _ {ζ}).restrictScalars ℚ)).2 (le_sup_right (a := L) (IntermediateField.mem_adjoin_simple_self _ ζ)) (e.ge (IntermediateField.subset_adjoin ℚ _ u))⟩
theorem add_two_pow_le_pow {x y n m a : ℕ} (h_le_4472 : 3 ≤ y) (h : x ≤ y ^ n) (l : m ≤ a) : (x + 2) ^ m ≤ y ^ ((n + 1) * a) := by
  have := Nat.one_le_pow n y (by omega)
  rw [pow_mul]
  exact (Nat.pow_le_pow_left (by rw [pow_succ]; nlinarith) m).trans (Nat.pow_le_pow_right (Nat.pow_pos (by omega)) l)
theorem polynomial_family_of_level_orbit {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} {𝒯} (lv : F.CanonicalHeights_1) (B : D.Base M θ 𝒯) {p} (u : p ∈ D.X) : is_relative_polynomial_zero_locus D.X θ univ 1 (mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) {p}) := by
  obtain ⟨c, a⟩ := Function.ne_iff.1 (B.model.ne p u)
  refine ⟨_, forall_mem_range.2 fun i => sum_smul_mul_prod_distrib (S := ⊤) (a := θ p i / θ p c) trivial i c, Set.ext fun y => ⟨?_, fun w =>
    ((B.sep p u y w.1).1 ((theta_elimination_iff a (B.model.ne y w.1)).2 (forall_mem_range.1 w.2))).imp fun _ k => ⟨k.1, p, rfl, k.2⟩⟩⟩
  rintro ⟨γ, g, _, rfl, rfl⟩
  have w := matrix_action_mem_of_maps_le lv g u
  exact ⟨w, forall_mem_range.2 ((theta_elimination_iff a (B.model.ne _ w)).1 ((B.sep _ u _ w).2 ⟨γ, g, rfl⟩))⟩
theorem polynomial_bound_of_level_orbit (lv : F.CanonicalHeights_1) (fr : weighted_irreducibility_automorphism_condition) (ho : analytic_differential_condition_7) {r : ℕ} {θ : Fin r → DifferentialGeneratingSystem D.L D.y₀ → ℂ} {ζ} (m : ProjectiveImageCriterion D.L D.y₀ θ M R ζ) {p}
    (h : Over D.L D.y₀ θ K p) : height_region_condition D.L D.y₀ θ K (1 : ℕ) (mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) {p}) := by
  obtain ⟨e, e0, e1, e2, -⟩ := PadicComplexRealization.coordinate_extensionality (Γ := D.norm_kronecker_eq_mul M) lv fr ho fun _ u => mem_unit_bound_of_transformation lv (algebraic_adjoin_of_dimension_gap lv u)
  obtain ⟨k, -, -, f, -⟩ := m.form
  choose φ f1 f2 using fun i => e2 _ k (f i)
  have q : ∀ y ∈ D.X, ∀ x, x ∈ con_100 D.L D.y₀ θ {y} ↔ HomogeneousEliminationData (fun i => φ i y) x := fun y u x =>
    have o : ∀ G, IntegralDifferentialBasis D.L D.y₀ y G → HomogeneousEliminationData (fun i => θ i G) fun i => φ i y := fun G g =>
      ⟨_, pow_ne_zero k (e0 y G g), funext fun i => (f2 i y G g).symm.trans (mul_comm _ _)⟩
    ⟨fun ⟨_, a, G, g, s⟩ => div_eq_of_homogeneous_elimination_1 (polarization_symm (o G (a ▸ g))) s, fun s => (e1 y u).elim fun G g => ⟨y, rfl, G, g, div_eq_of_homogeneous_elimination_1 (o G g) s⟩⟩
  have r : ∀ x : Fin r → ℂ, HomogeneousEliminationData x x := fun x => ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  have n : ∀ y ∈ D.X, ∀ x ∈ con_100 D.L D.y₀ θ {y}, x ≠ 0 := fun y u x ⟨_, a, b⟩ z => m.ne ⟨_, a ▸ u, z ▸ b⟩
  have n' := fun y u => n y u _ ((q y u _).2 (r _))
  obtain ⟨c, a⟩ := Function.ne_iff.1 (n' p h.1)
  replace a := fun {y} => theta_elimination_iff (x := fun i => φ i p) (y := y) a
  refine ⟨_, forall_mem_range.2 fun i => let t := sum_smul_mul_prod_distrib (S := K.toSubfield) (h.2 _ ((q p h.1 _).2 (r _)) i c) i c
    ⟨Nat.cast_le.2 (t.1.elim fun _ w => w.2.totalDegree_le.trans w.1), t.2⟩, Set.ext fun y => ⟨?_, fun w => ?_⟩⟩
  · rintro ⟨γ, g, _, rfl, rfl⟩
    have w := matrix_action_mem_of_maps_le lv g h.1
    have o := funext fun i => (f1 i).2.1 γ g _ h.1
    exact ⟨w, forall_mem_range.2 fun i x t => (a (n _ w x t)).1 (div_eq_of_homogeneous_elimination_1 ⟨_, fun z => n' _ w (o.trans
      (funext fun i => mul_eq_zero_of_left z _)), o⟩ ((q _ w x).1 t)) i⟩
  · have o := (a (n' y w.1)).2 fun i => w.2 _ ⟨i, rfl⟩ _ ((q y w.1 _).2 (r _))
    exact (m.sep p h.1 y w.1 (Set.ext fun x => (q p h.1 x).trans (Iff.trans ⟨div_eq_of_homogeneous_elimination_1 (polarization_symm o), div_eq_of_homogeneous_elimination_1 o⟩
      (q y w.1 x).symm))).imp fun _ t => ⟨t.1, p, rfl, t.2⟩
theorem exists_intermediate_degree_dvd (n1 : SiegelGeometry.F.exists_symplectic_action_with_shift) (exists_bounded_integer_kernel_generators : SiegelGeometry.F.zilber_pink_height_conjecture) (lv : F.CanonicalHeights_1) (symplectic_comparison_of_auxiliary_bounds : bounded_relation_of_valuation_cover) (zero_free_polydisc_iff_ring_bifiltration : analytic_differential_condition_15) (fr : dehomogenization_coeff_spec_1) (al : alg_of_size_of_invariant_siegel_quot) (ms : finite_index_condition) {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} {𝒯}
    (l : Ari_100 M R) (sd : HeightGrowthBounds D R) (B : D.Base M θ 𝒯) {ζ c k} (h : PolynomialMethods.F.complex_matrix_bound_1 D M θ ζ c k) (f : complex_intermediate_field_bound d K) (z : ζ ∈ K) {p}
    (v : is_relative_polynomial_zero_locus D.X θ K δ (mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) {p})) : ∃ γ ∈ D.norm_kronecker_eq_mul M, finite_index_span_condition (D.subobject_of_weighted_submodule (arithmeticAction_1 γ p)) (((c δ 1 * d) ^ k + 2) ^ A 9 R) := by
  have g : D.norm_kronecker_eq_mul M ≤ D.norm_kronecker_eq_mul 1 := fun _ u => mem_unit_bound_of_transformation lv (algebraic_adjoin_of_dimension_gap lv u)
  have cl := fun W => (fr D _ g W).trans ((zero_free_polydisc_iff_ring_bifiltration D _ g).2.1 W)
  have w := (cl _).2 ((symplectic_comparison_of_auxiliary_bounds D M _ θ 𝒯 l.1 l.2.1 B _).1 (closed_and_bounded_of_bounded_family v).1)
  have o : p ∈ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) {p} := subset_group_saturation _ _ rfl
  have i : ∀ Y, mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) Y = Y → p ∈ Y → mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) {p} ⊆ Y := fun Y a b _ ⟨γ, u, _, s, t⟩ => t ▸ saturation_eq_self_iff.1 a γ u _ (s ▸ b)
  obtain ⟨-, _, -, -, h⟩ := (h _ le_rfl g _ w).2 δ d 1 K one_pos f z v
  obtain ⟨-, _, s, T, t1, t2, rfl⟩ := h _ ⟨⟨w, ⟨p, o⟩, fun Y Z a b u => (u o).imp (i Y ((cl Y).1 a).2) (i Z ((cl Z).1 b).2)⟩,
    subset_rfl, fun _ _ a b => (a.2 b).elim⟩
  obtain ⟨γ, u, x, m, rfl⟩ := s.1.2 o
  have a : D.SmallRangeSequence _ x := ⟨m.1, t2, m.2⟩
  have b := L.small_range_sequence_of_det m.1
  refine ⟨_, inv_mem u, (inverse_action_action γ x).symm ▸ ms D R sd.1 sd.2.1 _ x _ a ?_ (Submodule.span_mono (forall_mem_image.2 fun y j =>
    ⟨Submodule.subset_span ⟨y, j, rfl⟩, y, rfl, fun i => by exact_mod_cast t1 y j i⟩))⟩
  rw [← (al D M _ θ 𝒯 l.1 l.2.1 B _ x (L.lie_compatible_of_small_range a)).2, IsHypersurfacePresentation.sd, ← (al D M _ θ 𝒯 l.1 l.2.1 B _ x (L.lie_compatible_of_small_range b)).2, ← (small_range_sequence_spec a).2,
    ← (small_range_sequence_spec b).2]
  exact (n1 _ _ _ (exists_bounded_integer_kernel_generators _ _ _ θ 𝒯 B.model).1).2.2.2.1 _ _ (s.2 ⟨⟨_, b.2.1, ⟨x, b.1, b.2.2⟩, rfl⟩,
    i _ (relation_closure_subset le_rfl _) ⟨γ, u, x, ⟨b.1, b.2.2⟩, rfl⟩⟩)
theorem exists_theta_orbit_separator (f : Fin D.n → Fin E.n) (exists_integral_commutator_expansion : ∀ x y, (fun a => (ad E.L ℚ x *ᵥ y) (f a)) = ad D.L ℚ (fun a => x (f a)) *ᵥ fun a => y (f a))
    (m : ∀ z ∈ E.X, (fun a => z (f a)) ∈ D.X) (b : ContainsSpecialLinear_1 R) : ∃ α, IteratedIdealBounds R α ∧ ThetaOrbitSeparation E D α 0 ∧ ∀ z, exists_positive_trace_ratio α *ᵥ z + 0 = fun a => z (f a) := by
  have k : ∀ z : complex_coordinate_condition E.n ℚ, (of fun a k => if f a = k then 1 else 0) *ᵥ z = fun a => z (f a) := fun z => funext fun a => by
    simp [mulVec, dotProduct]
  have k' : ∀ z, exists_positive_trace_ratio (of fun a k => if f a = k then 1 else 0) *ᵥ z + 0 = fun a => z (f a) := fun z => funext fun a => by
    simp [exists_positive_trace_ratio, mulVec, dotProduct, apply_ite (Rat.cast : ℚ → ℝ)]
  refine ⟨_, fun a k => dependent_of_idempotent b (by simp only [of_apply]; split_ifs <;> simp), ⟨fun x => ext_iff_mulVec.2 fun y => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, k, k, k, exists_integral_commutator_expansion], ⟨by simp [ad], Submodule.span_eq_bot.2 fun _ ⟨_, _, x, u, o⟩ => ?_⟩,
    fun z u => k' z ▸ m z u⟩, k'⟩
  rw [o, (Submodule.mem_bot ℚ).1 ((sInf_le ⟨(local_approximation_bound.bot_lie_subspace_properties (exists_valuation_adapted_coordinates D)).2.1, zero_mem _⟩ : D.subobject_of_weighted_submodule 0 ≤ ⊥) u), mulVec_zero]
theorem exists_doubled_height_presentation (h : HeightGrowthBounds D R) : ∃ (E : IsHypersurfacePresentation) (e : Fin D.n ⊕ Fin D.n ≃ Fin E.n), analytic_polynomial_principle e ∧ HeightGrowthBounds E (R + R) := by
  have a := height_growth_bounds_mono_1 h (le_self_add (b := R))
  refine ⟨BoundedIntegralSolution.map_polynomial_coefficients_2 D D, BoundedIntegralSolution.eval_product_coeff_relation _ _, ⟨fun _ _ x x' => BoundedIntegralSolution.ad_paired_coordinates x x', BoundedIntegralSolution.mem_product_domain_iff, rfl⟩, a.1, ⟨add_le_add h.2.1.1 h.2.1.1, fun i j k => ?_⟩,
    fun ⟨i, _⟩ => ?_⟩ <;> obtain ⟨i, rfl⟩ := (BoundedIntegralSolution.eval_product_coeff_relation D.n D.n).surjective i
  · obtain ⟨j, rfl⟩ := (BoundedIntegralSolution.eval_product_coeff_relation D.n D.n).surjective j
    obtain ⟨k, rfl⟩ := (BoundedIntegralSolution.eval_product_coeff_relation D.n D.n).surjective k
    have z : |(0 : ℤ)| ≤ (R + R : ℕ) := Int.natCast_nonneg _
    change |BoundedIntegralSolution.bound_succ_of_transfer (α := transform_compatible (D.n + D.n) ℤ) _ _ _ _ _| ≤ _
    rw [BoundedIntegralSolution.transfer_eval_product_index]
    rcases i with i | i <;> refine (congrArg abs (BoundedIntegralSolution.block_diagonal_apply _ j k)).trans_le ?_ <;> rcases j with j | j <;> rcases k with k | k <;>
      first | exact z | exact a.2.1.2 i j k
  · change is_dependent_over_set _ (BoundedIntegralSolution.bound_succ_of_transfer _ _ (BoundedIntegralSolution.eval_product_coeff_relation D.n D.n i))
    rw [BoundedIntegralSolution.transfer_eval_product_index]
    rcases i with i | i <;> exact a.2.2 (i, ())
theorem den (lv : F.CanonicalHeights_1) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) (invariant_eq_prod_one_sub_sq : graded_vanishing_filtration_bound_1) {e : Fin D.n ⊕ Fin D.n ≃ Fin E.n} (h : analytic_polynomial_principle e) (sd : HeightGrowthBounds E R) {x} {φ : transform_compatible D.n ℚ}
    (p : ∀ a ∈ D.subobject_of_weighted_submodule x, ∀ b ∈ D.subobject_of_weighted_submodule x, φ *ᵥ (ad D.L ℚ a *ᵥ b) = ad D.L ℚ (φ *ᵥ a) *ᵥ (φ *ᵥ b)) (z : bound_succ_of_transfer e x (exists_positive_trace_ratio φ *ᵥ x) ∈ E.X) {α β Y}
    (g : exi_114 e α β ∈ E.norm_kronecker_eq_mul M) (t : finite_index_span_condition (E.subobject_of_weighted_submodule (arithmeticAction_1 (exi_114 e α β) (bound_succ_of_transfer e x (exists_positive_trace_ratio φ *ᵥ x)))) Y) :
    ∃ N : ℕ, 0 < N ∧ N ≤ (Y + 2) ^ A 9 R ∧ ∀ a, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ D.subobject_of_weighted_submodule x → ∃ b, (N : ℚ) • φ *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b := by
  have i := L.small_range_sequence_of_det ((mem_product_domain_iff h _ _).1 z).1
  have q : ∀ ψ : ℝ →ₗ[ℚ] ℚ, bound_succ_of_transfer e (ψ ∘ x) (φ *ᵥ (ψ ∘ x)) = ψ ∘ bound_succ_of_transfer e x (exists_positive_trace_ratio φ *ᵥ x) := fun ψ =>
    (congrArg (bound_succ_of_transfer e _) (L.linear_map_comp_rat_mul_vec ψ φ x).symm).trans (map_transfer_eq_transfer_map x _ ψ).symm
  have r := fun a w a' w' => (congrArg (bound_succ_of_transfer e (ad D.L ℚ a *ᵥ a')) (p a w a' w')).trans (ad_pair_apply h _ _ _ _).symm
  rw [← local_approximation_bound.action_matrix_mul_vec, (lie_compatible_arithmetic_action E E _ _ _ ((lv E 1).2 _ (algebraic_adjoin_of_dimension_gap lv g)) (local_approximation_bound.bot_lie_subspace_properties z)).2.2.2.1] at t
  have shifted_commutator_sandwich_eq_zero : E.subobject_of_weighted_submodule (bound_succ_of_transfer e x (exists_positive_trace_ratio φ *ᵥ x)) ≤ (D.subobject_of_weighted_submodule x).map ((append_linear_map ℚ e).comp (LinearMap.id.prod φ.mulVecLin)) := sInf_le ⟨by
    rintro _ ⟨a, w, rfl⟩ _ ⟨a', w', rfl⟩
    exact ⟨_, i.2.1 a w a' w', r a w a' w'⟩, L.mem_real_span_of_rational_duals.2 fun ψ => ⟨_, L.mem_real_span_of_rational_duals.1 i.2.2 ψ, q ψ⟩⟩
  have com_109 : D.subobject_of_weighted_submodule x ≤ D.subobject_of_weighted_submodule x ⊓ (E.subobject_of_weighted_submodule (bound_succ_of_transfer e x (exists_positive_trace_ratio φ *ᵥ x))).comap ((append_linear_map ℚ e).comp (LinearMap.id.prod φ.mulVecLin)) := sInf_le
    ⟨fun a w a' w' => ⟨i.2.1 a w.1 a' w'.1, (congrArg (· ∈ E.subobject_of_weighted_submodule _) (r a w.1 a' w'.1)).mpr ((L.small_range_sequence_of_det z).2.1 _ w.2 _ w'.2)⟩,
      L.mem_real_span_of_rational_duals.2 fun ψ => ⟨L.mem_real_span_of_rational_duals.1 i.2.2 ψ, (congrArg (· ∈ E.subobject_of_weighted_submodule _) (q ψ)).mpr (L.mem_real_span_of_rational_duals.1 (L.small_range_sequence_of_det z).2.2 ψ)⟩⟩
  have mul_106 : ∀ a b, inv_height_bound_iff_mul_mem (exi_114 e α β) *ᵥ bound_succ_of_transfer e a b = bound_succ_of_transfer e (inv_height_bound_iff_mul_mem α *ᵥ a) (inv_height_bound_iff_mul_mem β *ᵥ b) := fun a b => by rw [inv_height_bound_iff_mul_mem, integral_matrix_pair_condition_2, block_mul_vec_pair]; rfl
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ∀ (γ : matrix_transformation_group D.n) a, inv_height_bound_iff_mul_mem γ⁻¹ *ᵥ inv_height_bound_iff_mul_mem γ *ᵥ a = a := fun γ a => by
    rw [mulVec_mulVec, show inv_height_bound_iff_mul_mem γ⁻¹ * inv_height_bound_iff_mul_mem γ = 1 from (Matrix.map_mul (f := Int.castRingHom ℚ)).symm.trans (by
      rw [Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]), one_mulVec]
  obtain ⟨N, n0, n1, power_growth_estimate_of_le_pow⟩ := invariant_eq_prod_one_sub_sq D D E e h R sd.1 sd.2.1.1 _ _ t fun b ⟨w, tez_100, twm_100⟩ => by
    obtain ⟨a, -, rfl⟩ := shifted_commutator_sandwich_eq_zero tez_100
    obtain ⟨mixed_anticommutator_eq_scaled_delta, y2⟩ := (pair_eq_pair_iff_1 _ _ _ _).1 ((mul_106 a (φ *ᵥ a)).symm.trans twm_100)
    rw [← y2, ← ad_mul_vec_eq_inclusion_mul_ad_mul_projection α a, mixed_anticommutator_eq_scaled_delta, mulVec_zero, mulVec_zero, mulVec_zero]
  refine ⟨N, n0, n1, fun a w => ?_⟩
  obtain ⟨f, h_le_4472⟩ := power_growth_estimate_of_le_pow (α.1 *ᵥ a) (inv_height_bound_iff_mul_mem β *ᵥ φ *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) ⟨_, (com_109 w).2, (mul_106 (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) _).trans (congrArg (bound_succ_of_transfer e · _) (local_approximation_bound.int_mul_vec_cast_rat _ a).symm)⟩
  exact ⟨β⁻¹.1 *ᵥ f, by rw [local_approximation_bound.int_mul_vec_cast_rat, ← h_le_4472, mulVec_smul]; exact congrArg _ (ad_mul_vec_eq_inclusion_mul_ad_mul_projection β _).symm⟩

end PolynomialMethods.G
