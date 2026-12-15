import P.ValuationComparisonOfConjugation_M97337
import P.LocalBoundMatrixImage_M52210
import P.WittCoordinateLift_M47687
import P.InvolutionPreservingRepresentation_M84514

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
namespace finite_scale_index.IntegralExtensions.OrthogonalIdempotentDecomposition
open Matrix MvPolynomial Filter IsLocalRing
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials AnalyticLocalSection IntegerRingDomain PadicComplexValuation ValuativeRankOneBounds Lift)
attribute [local instance 10000] Ring.toIntAlgebra
variable {p : ℕ} [hp : Fact p.Prime] (u : bounded_lattice_pairs_of_mem p)

theorem analytic_composition_bound : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.out.one_lt)
theorem prime_pow_dvd_iff_valuation_le {x : u.W} {n : ℕ} : (p : u.W) ^ n ∣ x ↔ u.v.ν x ≤ (p : ℝ)⁻¹ ^ n := by
  have p0 : (0 : ℝ) < (p : ℝ)⁻¹ ^ n := pow_pos (inv_pos.2 (Nat.cast_pos.2 u.v.hp.1.pos)) n
  have e : u.v.ν (p ^ n) = (p : ℝ)⁻¹ ^ n := by rw [map_pow, u.v.hp.2]
  refine ⟨fun ⟨y, k⟩ => ?_, fun h => ⟨⟨x / p ^ n, (u.hW _).2 ⟨div_mem ((u.hW x).1 x.2).1 (pow_mem (natCast_mem _ p) n), by
    rwa [map_div₀, e, div_le_one p0]⟩⟩, Subtype.ext (mul_div_cancel₀ x.1 (pow_ne_zero n (Nat.cast_ne_zero.2 u.v.hp.1.ne_zero))).symm⟩⟩
  rw [show x.1 = p ^ n * y from congrArg Subtype.val k, map_mul, e]
  exact mul_le_of_le_one_right p0.le ((u.hW y).1 y.2).2
theorem prime_adic_complete : IsAdicComplete (Ideal.span {(p : u.W)}) u.W := by
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 p.cast_nonneg) (analytic_composition_bound (p := p))
  simp only [power_series_map_of_derivations, prime_pow_dvd_iff_valuation_le, sub_zero, AddSubgroupClass.coe_sub]
  refine ⟨fun x h => Subtype.ext (u.v.ν.eq_zero.1 ((ge_of_tendsto' t h).antisymm (u.v.ν.nonneg _))), fun f h => ?_⟩
  obtain ⟨a, l, k⟩ := u.tendsto_of_completion_fixed (fun n => f n) (squeeze_zero (fun _ => u.v.ν.nonneg _) (fun n => (u.v.ν.map_sub _ _).trans_le
    (h n.le_succ)) t)
  have b : ∀ n, u.v.ν (f n - a) ≤ (p : ℝ)⁻¹ ^ n := fun n => (ge_of_tendsto (l.const_add _) ((eventually_ge_atTop n).mono fun m e =>
    (u.v.ν.sub_le _ (f m) a).trans (add_le_add (h e) le_rfl))).trans_eq (add_zero _)
  refine ⟨⟨a, (u.hW a).2 ⟨k fun i => ((u.hW _).1 (f i).2).1, ?_⟩⟩, b⟩
  rw [← sub_add_cancel a (f 0)]
  exact (u.v.nonarchimedean_sum_le_one_mul _ _).trans (max_le ((u.v.ν.map_sub _ _).trans_le ((b 0).trans_eq (pow_zero _))) ((u.hW _).1 (f 0).2).2)
theorem tez_100 {x : u.W} : (p : u.W) ∣ x ↔ u.v.ν x < 1 := by
  rw [← pow_one (p : u.W), prime_pow_dvd_iff_valuation_le, pow_one]
  exact ⟨fun h => h.trans_lt analytic_composition_bound, u.derivation_of_leibniz_1.1 _ ((u.hW x).1 x.2).1⟩
def valuation_eval_hom_1 : ℤ_[p] →+* u.W := (u.j.comp PadicInt.Coe.ringHom).codRestrict u.W fun a =>
  (u.hW _).2 ⟨(u.hj _).1, (u.hj _).2.trans_le a.2⟩
variable {u} {u' : bounded_lattice_pairs_of_mem p} {w : PadicComplexValuation p}
def tuple_closure_hom (e : TupleClosureAxioms u w) : u.W →+* w.V := u.W.subtype.codRestrict w.V fun a => (e _).2 ((u.hW _).1 a.2).2
theorem quotient_equiv_residue_field (e : TupleClosureAxioms u w) : Nonempty ((u.W ⧸ Ideal.span {(p : u.W)}) ≃+* ResidueField w.V) := by
  refine ⟨(Ideal.quotEquivOfEq (Ideal.ext fun x => ?_)).trans
    (RingHom.quotientKerEquivOfSurjective (f := (residue w.V).comp (tuple_closure_hom e)) fun r => ?_)⟩
  · exact Ideal.mem_span_singleton.trans ((tez_100 u).trans ((A.weight_lt_of_boundary_bound e).symm.trans (submodule_bound_of_compatible_valuations (tuple_closure_hom e x))))
  · obtain ⟨a, rfl⟩ := residue_surjective r
    obtain ⟨b, m, l⟩ := u.derivation_of_leibniz_1.2 a ((e _).1 a.2)
    have t : b ∈ u.W := (u.hW b).2 ⟨m, (e _).1 (by simpa using sub_mem a.2 ((e _).2 l.le))⟩
    exact ⟨⟨b, t⟩, (sub_eq_zero.1 ((map_sub _ _ _).symm.trans ((submodule_bound_of_compatible_valuations (a - tuple_closure_hom e ⟨b, t⟩)).1 ((A.weight_lt_of_boundary_bound e).2 l)))).symm⟩
def valuation_ring_equiv {τ : InvariantTensorStabilizer} (h : OrderedFamilyIso u u' τ) : u.W ≃+* u'.W := τ.restrict u.W u'.W fun x => by rw [u.hW, u'.hW, h.1, h.2]
theorem ordered_family_iso_of_stabilizer {σ : InvariantTensorStabilizer} (h : σ ∈ u.G ∅) : OrderedFamilyIso u u σ :=
  ⟨h.1, fun a => ⟨fun m => σ.injective (h.2.1 _ m) ▸ m, fun m => (h.2.1 a m).symm ▸ m⟩⟩
def valuation_orbit_relation (u u' : bounded_lattice_pairs_of_mem p) : Prop := ∀ b, IsAlgebraic ℚ (u.j b) → u'.j b = u.j b
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily}
theorem exists_compatible_local_transform (fn : galois_level_hom_compatibility) {d α τ y y₁ y₂} {a a' : transform_compatible D.n ℤ_[p]} (hk : WeightedPullbackData D D d α) (i : preserves_hypersurface D α) (m : CompatibleLevelCorrespondences C τ y y₁ a)
    (m' : CompatibleLevelCorrespondences C τ (trdeg_of_independent_coordinate_polynomials α y) y₂ a') (un : IsUnit (matrix_condition_quadratic_update a)) (k : preserves_hypersurface D (matrix_condition_quadratic_update a)) (k' : preserves_hypersurface D (matrix_condition_quadratic_update a')) :
    ∃ β, WeightedPullbackData D D d β ∧ preserves_hypersurface D β ∧ y₂ = trdeg_of_independent_coordinate_polynomials β y₁ := by
  obtain ⟨d0, h, α', h', e, -, den⟩ := hk
  obtain ⟨v, m, c⟩ := m
  obtain ⟨v', m', c'⟩ := m'
  obtain ⟨β, b, ⟨n, A, B, n0, l1, exists_square_decomposition_of_quartic, l⟩, q⟩ := fn D D C C τ α y y₁ y₂ v v' h m m'
  have t : α'.map (Rat.cast : ℚ → ℝ) *ᵥ trdeg_of_independent_coordinate_polynomials α y = y := by
    rw [trdeg_of_independent_coordinate_polynomials, mulVec_mulVec, ← Rat.coe_castHom, ← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]
  obtain ⟨β', b', ⟨n', A', B', h_loc_22588, h_loc_21460, h_loc_14838, l'⟩, -⟩ := fn D D C C τ α' _ y₂ y₁ v' v h' m' (t.symm ▸ m)
  have r := matrix_congruence_of_universal_divisibility n0 l1 exists_square_decomposition_of_quartic l c c'
  have r' := matrix_congruence_of_universal_divisibility h_loc_22588 h_loc_21460 h_loc_14838 l' c' c
  have o : β' * β = 1 := Matrix.map_injective (algebraMap ℚ ℚ_[p]).injective (un.mul_right_cancel (by
    show (β' * β).map _ * a.map _ = (1 : transform_compatible D.n ℚ).map _ * a.map _
    rw [Matrix.map_mul, mul_assoc, ← r, ← mul_assoc, ← r', mul_assoc, ← Matrix.map_mul, e,
      Matrix.map_one _ (map_zero _) (map_one _), mul_one, one_mul]))
  obtain ⟨I, -, hI⟩ := C.inv _ _ _ _ m
  obtain ⟨I', -, hI'⟩ := C.inv _ _ _ _ m'
  exact ⟨β, ⟨d0, b, β', b', o, mul_eq_one_comm.1 o, fun i j => ⟨scaled_compatibility_congruence n0 l1 exists_square_decomposition_of_quartic (l n n0) (hI n n0) (fun i j => (den i j).1) i j,
    scaled_compatibility_congruence h_loc_22588 h_loc_21460 h_loc_14838 (l' n' h_loc_22588) (hI' n' h_loc_22588) (fun i j => (den j i).2) j i⟩⟩,
    fun Q hQ => GeneratedFunctionAlgebra.level_correspondence_compatibility_1 un (k Q hQ) (k' Q hQ) (i Q hQ) r, q⟩
variable (C) (S : bounded_lattice_pairs_of_mem p → (InvariantTensorStabilizer → transform_compatible D.n ℤ_[p]) → transform_compatible D.n ℂ) (Q : MvPolynomial (Fin D.n) ℚ)
structure BoundedCoefficientFamily (z : ℂ) : Prop where
  al : IsAlgebraic ℚ z
  symplectic_comparison_of_auxiliary_bounds : ∀ F : Subfield ℂ, z ∈ F → C.ζ 3 ∈ F
  bifiltration_and_deriv_compatibility_of_over : ∀ (τ : InvariantTensorStabilizer) y y' v, τ z = z → C.GaloisLevelCompatibility τ y y' v → ∃ a : transform_compatible D.n ℤ_[p], CompatibleLevelCorrespondences C τ y y' a ∧ IsUnit (matrix_condition_quadratic_update a) ∧ preserves_hypersurface D (matrix_condition_quadratic_update a)
  ex : ∀ (u : bounded_lattice_pairs_of_mem p) y, cartier_image_condition C u.K y → ∃! θ, Val C S u y θ
  m1 : ∀ (u u' : bounded_lattice_pairs_of_mem p) τ y y' θ θ' (a : transform_compatible D.n ℤ_[p]), OrderedFamilyIso u u' τ → CompatibleLevelCorrespondences C τ y y' a → preserves_hypersurface D (matrix_condition_quadratic_update a) → Val C S u y θ → Val C S u' y' θ' →
    aeval θ' Q = τ (aeval θ Q)
  dot_product_singleton_words : ∀ (u : bounded_lattice_pairs_of_mem p) j α y θ θ', WeightedPullbackData D D (p ^ j) α → preserves_hypersurface D α → Val C S u y θ → Val C S u (trdeg_of_independent_coordinate_polynomials α y) θ' → aeval θ' Q = aeval θ Q
  ad_cube_apply_eq_ad_apply : ∀ (u : bounded_lattice_pairs_of_mem p) y θ i (η : ℝ), Val C S u y θ → C.θ 3 y i ≠ 0 → 0 < η → ∃ ε : ℝ, 0 < ε ∧ ∀ y' θ', Val C S u y' θ' →
    (∀ j, u.v.ν (C.θ 3 y' j / C.θ 3 y' i - C.θ 3 y j / C.θ 3 y i) < ε) → u.v.ν (aeval θ' Q - aeval θ Q) < η
  affine_relation_system_and : ∀ (u : bounded_lattice_pairs_of_mem p) a, ((∀ σ ∈ u.G ∅, σ a = a) → a ∈ u.K) ∧ (a ∈ u.K → u.v.σ a = a → a ∈ u.j.range)
def NormalizedMultiplicativeWeight (u : bounded_lattice_pairs_of_mem p) (v : Fin (C.r 3) → ℂ) (q : ℂ) : Prop := ∃ y θ, WittCoordinateLift C y v ∧ Val C S u y θ ∧ q = aeval θ Q
variable {C S Q} {z : ℂ}
theorem BoundedCoefficientFamily.pm (X : BoundedCoefficientFamily C S Q z) {τ : InvariantTensorStabilizer} (h : τ z = z) {y y' v v'} (a : WittCoordinateLift C y v) (a' : WittCoordinateLift C y' v') (e : ∀ j, τ (v j) = v' j) :
    ∃ a : transform_compatible D.n ℤ_[p], CompatibleLevelCorrespondences C τ y y' a ∧ IsUnit (matrix_condition_quadratic_update a) ∧ preserves_hypersurface D (matrix_condition_quadratic_update a) :=
  (a.sum_abs_log_finite_places_le a' (X.symplectic_comparison_of_auxiliary_bounds (RingHom.eqLocusField τ.toRingHom (RingHom.id ℂ)) h) e).elim fun v => X.bifiltration_and_deriv_compatibility_of_over τ y y' v h
theorem BoundedCoefficientFamily.aeval_preserves_congruence (X : BoundedCoefficientFamily C S Q z) {τ : InvariantTensorStabilizer} (i : OrderedFamilyIso u u' τ) (h : τ z = z) {v v' q q'} (e : ∀ j, τ (v j) = v' j) (a : NormalizedMultiplicativeWeight C S Q u v q)
    (a' : NormalizedMultiplicativeWeight C S Q u' v' q') : q' = τ q := by
  obtain ⟨y, θ, a, b, rfl⟩ := a
  obtain ⟨y', θ', a', b', rfl⟩ := a'
  obtain ⟨g, m, -, k⟩ := X.pm h a a' e
  exact X.m1 u u' τ y y' θ θ' g i m k b b'
theorem BoundedCoefficientFamily.val (X : BoundedCoefficientFamily C S Q z) (h : z ∈ u.K) {y v} (a : WittCoordinateLift C y v) (e : ∀ j, v j ∈ u.K) : ∃ θ, Val C S u y θ :=
  (X.ex u y ⟨a.1, X.symplectic_comparison_of_auxiliary_bounds _ h, fun i j => by
    have := a.hol_100 j i
    rw [definable_coordinate_bounds] at this
    rw [this]; exact div_mem (e i) (e j)⟩).exists
variable {s : ValuativeRankOneBounds} {K : IntermediateField ℚ ℂ} {N : ℕ} {𝒢 : Set (IntegerRingDomain C s K N)} {𝔱 : RootCorootAxioms D.n} {𝒜 : Set (AnalyticLocalSection w C s 3)}
  (A : GradedAnalyticSystem 𝒢 𝔱 𝒜) (exists_uniform_valuation_bound_of_is_algebraic : TupleClosureAxioms u w) (hK : ∀ a ∈ K, a ∈ u.j.range) {b : AnalyticLocalSection w C s 3} (hb : b ∈ 𝒜) {g : IntegerRingDomain C s K N} {ι : g.R →+* b.R}
  (exists_uniform_exponent_for_matrix_coefficients : local_section_compatible b g ι)
include A exists_uniform_valuation_bound_of_is_algebraic hK hb exists_uniform_exponent_for_matrix_coefficients
theorem GradedAnalyticSystem.homogeneous_system_of_integral_extension (integral_projection_criterion : valuation_orbit_relation u u') (x : b.R →+* u'.W) : ∃ y E, g.power_series_evaluation_condition (u'.W.subtype.comp (x.comp ι)) y E := (g.all _).2 fun a => by
  obtain ⟨β, e⟩ := hK _ (a : K).2
  have v : ∀ ξ : b.R →+* w.V, (ξ (ι (g.o a)) : ℂ) = u.j β := fun ξ => by
    obtain ⟨y, E, o⟩ := A.all b hb ξ
    exact ((g.all _).1 ⟨y, exists_uniform_exponent_for_matrix_coefficients ξ y E o⟩ a).trans e.symm
  haveI := A.dom b hb
  obtain ⟨ξ, -⟩ := A.torsion_vanishing_of_degree_bound hb (r := 1) fun h => one_ne_zero ((map_one _).symm.trans (period_domain_galois_compatibility.2 h))
  let α : ℤ_[p] := ⟨β, (u.hj β).2.symm.trans_le ((congrArg u.v.ν (v ξ)).symm.trans_le ((exists_uniform_valuation_bound_of_is_algebraic _).1 (ξ _).2))⟩
  have := algebraic_relation_of_cofinite_specializations (prime_adic_complete u') (valuation_eval_hom_1 u') (α := α) (r := ι (g.o a)) (fun n => A.prime_pow_dvd_of_all_evaluations hb n fun ξ => by
    have t := map_dvd ((tuple_closure_hom exists_uniform_valuation_bound_of_is_algebraic).comp (valuation_eval_hom_1 u)) (Ideal.mem_span_singleton.1 (α.appr_spec n))
    rw [map_pow, map_natCast, map_sub, map_natCast, dvd_sub_comm] at t
    rwa [map_sub, map_natCast, show ξ (ι (g.o a)) = (tuple_closure_hom exists_uniform_valuation_bound_of_is_algebraic).comp (valuation_eval_hom_1 u) α from Subtype.ext (v ξ)]) x
  have al : IsAlgebraic ℚ ((a : K) : ℂ) := ((a.isIntegral_coe.tower_top (A := ℚ)).isAlgebraic).algHom K.val
  exact (congrArg Subtype.val this).trans ((integral_projection_criterion β (e.symm ▸ al)).trans e)
variable (aut : SiegelGeometry.F.zilber_pink_height_bound_13) (integral_polynomial_of_ranked_valuation : valuation_specialization_condition_1) (fn : galois_level_hom_compatibility) {α : ℤ_[p]} (X : BoundedCoefficientFamily C S Q (u.j α)) {φ : b.R →+* b.R} {δ : transform_compatible D.n ℚ} {n : ℕ}
  (affine_lie_morphism_of_torsion_fixed : Lift b φ) (hk : WeightedPullbackData D D (p ^ n) δ) (h_loc_13021 : preserves_hypersurface D δ)
  (sum_109 : ∀ x y E, b.power_series_evaluation_condition x y E → ∃ γ ∈ D.norm_kronecker_eq_mul 3, ∃ E', b.power_series_evaluation_condition (x.comp φ) (trdeg_of_independent_coordinate_polynomials δ (arithmeticAction_1 γ y)) E')
include aut integral_polynomial_of_ranked_valuation fn X hk h_loc_13021 sum_109
omit hK in
theorem GradedAnalyticSystem.normalized_weight_parameter_eq (integral_projection_criterion : valuation_orbit_relation u u') (x : b.R →+* u'.W) (weighted_polynomial_degree : ∀ r, (p : u'.W) ∣ x r → (p : b.R) ∣ r) {q q'}
    (a : NormalizedMultiplicativeWeight C S Q u' (fun l => x (ι (g.f l))) q) (a' : NormalizedMultiplicativeWeight C S Q u' (fun l => x (φ (ι (g.f l)))) q') : q' = q := by
  obtain ⟨y, θ, a, v, rfl⟩ := a
  obtain ⟨y', θ', a', v', rfl⟩ := a'
  haveI := A.dom b hb
  haveI := finite_scale_index.PadicIntertwinerCompatibility.G.valuation_ring_is_discrete u
  obtain ⟨l1, exists_square_decomposition_of_quartic⟩ := integral_polynomial_of_ranked_valuation p u w exists_uniform_valuation_bound_of_is_algebraic _ b.R b.t ⟨b.aeval_mem_span_of_quotient_span, b.tendsto_of_completion_fixed⟩ (A.dom b hb) b.exists_unique_adic_variable_lift
  obtain ⟨ξ, -⟩ := A.torsion_vanishing_of_degree_bound hb (r := 1) fun h => one_ne_zero ((map_one _).symm.trans (period_domain_galois_compatibility.2 h))
  obtain ⟨ξ, m, -⟩ := l1 ((residue w.V).comp ξ)
  obtain ⟨F, -, hF⟩ := exists_square_decomposition_of_quartic ((w.V.subtype.comp ξ).codRestrict u.W fun r => (u.hW _).2 ⟨m r, (exists_uniform_valuation_bound_of_is_algebraic _).1 (ξ r).2⟩)
  obtain ⟨r₀, h₀⟩ := exists_primitive_element_of_finite_family b.tendsto_of_completion_fixed α
  let r : Option (Fin (C.r 3) ⊕ Fin (C.r 3)) → b.R := fun o => o.elim r₀ (Sum.elim (fun l => ι (g.f l)) fun l => φ (ι (g.f l)))
  obtain ⟨ξ, h⟩ := adic_complete_witt_lift ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).1 (finite_scale_index.PadicIntertwinerCompatibility.G.prime_power_associated u).1) (prime_adic_complete u) (valuation_eval_hom_1 u)
    (fun _ _ e => Subtype.ext (u.j.injective (congrArg Subtype.val e))) b.tendsto_of_completion_fixed F hF fun P : MvPolynomial _ ℤ => aeval r P
  obtain ⟨τ, t⟩ := exists_complex_automorphism_of_eval_kernel (fun L c => (aut L c).1) r (u.W.subtype.comp ξ) (u'.W.subtype.comp x) (fun P e => h P (Subtype.ext e))
    (Subtype.val_injective.comp ((injective_iff_map_eq_zero x).2 fun r e => by_contra fun n => by
      obtain ⟨k, r', rfl, d⟩ := factorial_mem_prime_of_log_norm_bound b.tendsto_of_completion_fixed n
      rw [map_mul, map_pow, map_natCast, mul_eq_zero, or_iff_right (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero))] at e
      exact d (weighted_polynomial_degree _ (e.symm ▸ dvd_zero _))))
  have tendsto_padic_of_pow_dvd_sub : τ (u.j α) = u.j α := (congrArg (fun a : u.W => τ a) (algebraic_relation_of_cofinite_specializations (prime_adic_complete u) (valuation_eval_hom_1 u) h₀ ξ)).symm.trans ((t none).trans
    ((congrArg Subtype.val (algebraic_relation_of_cofinite_specializations (prime_adic_complete u') (valuation_eval_hom_1 u') h₀ x)).trans (integral_projection_criterion _ X.al)))
  obtain ⟨y₀, E, o⟩ := A.all b hb ((tuple_closure_hom exists_uniform_valuation_bound_of_is_algebraic).comp ξ)
  obtain ⟨γ, hγ, E', o'⟩ := sum_109 _ _ _ o
  obtain ⟨c, m, un, k⟩ := X.pm tendsto_padic_of_pow_dvd_sub ((exists_finite_valuation_cover_2 exists_uniform_exponent_for_matrix_coefficients.scalar_tower_polynomial_comparison o).arithmeticAction_1 hγ) a fun l => t (some (.inl l))
  obtain ⟨c', m', -, k'⟩ := X.pm tendsto_padic_of_pow_dvd_sub (exists_finite_valuation_cover_2 exists_uniform_exponent_for_matrix_coefficients.scalar_tower_polynomial_comparison o') a' fun l => t (some (.inr l))
  obtain ⟨β, h1, h2, rfl⟩ := exists_compatible_local_transform fn hk h_loc_13021 m m' un k k'
  exact X.dot_product_singleton_words u' n β y θ θ' h1 h2 v v'
include affine_lie_morphism_of_torsion_fixed
theorem GradedAnalyticSystem.analytic_growth_of_local_bounds (integral_projection_criterion : valuation_orbit_relation u u') (x₀ : b.R →+* u'.W) (weighted_polynomial_degree : ∀ r, (p : u'.W) ∣ x₀ r → (p : b.R) ∣ r) : ∃ q : ℚ_[p],
    ∀ x : b.R →+* u'.W, (∀ f, (p : u'.W) ∣ x f - x₀ f) → ∀ q', NormalizedMultiplicativeWeight C S Q u' (fun l => x (ι (g.f l))) q' ↔ q' = u'.j q := by
  have coordinate_mul_j_mem_adjoin : u'.j α = u.j α := integral_projection_criterion _ X.al
  have h_le_8508 : u.j α ∈ u'.K := coordinate_mul_j_mem_adjoin ▸ (u'.hj _).1
  have eigenvalue_valuation_eq_of_integral_left_mul : ∀ x : b.R →+* u'.W, ∃ q, NormalizedMultiplicativeWeight C S Q u' (fun l => x (ι (g.f l))) q := fun x => by
    obtain ⟨y, E, o⟩ := A.homogeneous_system_of_integral_extension exists_uniform_valuation_bound_of_is_algebraic hK hb exists_uniform_exponent_for_matrix_coefficients integral_projection_criterion x
    obtain ⟨θ, v⟩ := X.val h_le_8508 (exists_generic_point_of_irreducible o) fun j => ((u'.hW _).1 (x _).2).1
    exact ⟨_, y, θ, exists_generic_point_of_irreducible o, v, rfl⟩
  have one : ∀ x : b.R →+* u'.W, (x (ι (g.f g.i)) : ℂ) = 1 := fun x => by
    obtain ⟨y, E, o⟩ := A.homogeneous_system_of_integral_extension exists_uniform_valuation_bound_of_is_algebraic hK hb exists_uniform_exponent_for_matrix_coefficients integral_projection_criterion x
    exact ((evaluation_implies_chart_coordinates o).2.2 _).trans (div_self (evaluation_implies_chart_coordinates o).2.1)
  choose a ha using eigenvalue_valuation_eq_of_integral_left_mul
  have h_loc_19442 : OrderedFamilyIso u' u' u'.v.σ := ⟨fun a => (u'.v.fr a).1, u'.ranked_height_criterion⟩
  have irreducibility_scalar : u'.v.σ (u.j α) = u.j α := coordinate_mul_j_mem_adjoin ▸ IntegralExtensions.A.valuation_preserving_map_padic_embedding u' u' u'.v.σ.toRingHom h_loc_19442.1 _
  obtain ⟨c1, c2⟩ := OrthogonalIdempotentDecomposition.analytic_growth_of_local_bounds (prime_adic_complete u') (valuation_ring_equiv h_loc_19442) (fun a => (tez_100 u').2 ((u'.v.fr a).2 ((u'.hW _).1 a.2).2)) φ
    (fun f => Ideal.mem_span_singleton.1 (affine_lie_morphism_of_torsion_fixed f)) u'.v.ν u'.v.σ h_loc_19442.1 a x₀ (fun x h => (X.aeval_preserves_congruence h_loc_19442 irreducibility_scalar
      (fun l => congrArg Subtype.val ((valuation_ring_equiv h_loc_19442).apply_symm_apply (x (φ (ι (g.f l))))))
      (ha (((valuation_ring_equiv h_loc_19442).symm.toRingHom.comp x).comp φ)) (ha (x.comp φ))).symm.trans
      (A.normalized_weight_parameter_eq exists_uniform_valuation_bound_of_is_algebraic hb exists_uniform_exponent_for_matrix_coefficients aut integral_polynomial_of_ranked_valuation fn X hk h_loc_13021 sum_109 integral_projection_criterion x (fun r d => weighted_polynomial_degree r (by simpa using d.sub (h r))) (ha x) (ha (x.comp φ))))
    fun x η h => by
      obtain ⟨y, θ, pt, v, e⟩ := ha x
      obtain ⟨ε, e0, H⟩ := X.ad_cube_apply_eq_ad_apply u' y θ g.i η v (fun n => by simpa [definable_coordinate_bounds, n, one] using pt.hol_100 g.i g.i) h
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one e0 (analytic_composition_bound (p := p))
      refine ⟨N, fun x' d => ?_⟩
      obtain ⟨y', θ', exists_specialization_aeval_ne_zero, v', e'⟩ := ha x'
      rw [e, e']
      refine H y' θ' v' fun j => ?_
      have t := pt.hol_100 g.i j
      have t' := exists_specialization_aeval_ne_zero.hol_100 g.i j
      simp only [definable_coordinate_bounds, one, div_one] at t t'
      rw [t, t']
      exact ((prime_pow_dvd_iff_valuation_le u').1 (d _)).trans_lt hN
  obtain ⟨q, hq⟩ := (X.affine_relation_system_and u' _).2 ((X.affine_relation_system_and u' _).1 fun σ h => (X.aeval_preserves_congruence (ordered_family_iso_of_stabilizer h) (h.2.1 _ h_le_8508)
    (fun l => h.2.1 _ ((u'.hW _).1 (x₀ _).2).1) (ha x₀) (ha x₀)).symm) c2
  refine ⟨q, fun x h q' => ?_⟩
  rw [hq, ← c1 x h]
  exact ⟨X.aeval_preserves_congruence (τ := RingEquiv.refl ℂ) ⟨fun _ => rfl, fun _ => Iff.rfl⟩ rfl (fun _ => rfl) (ha x), fun e => e ▸ ha x⟩
theorem GradedAnalyticSystem.exists_universal_support_polynomial (valuation_specialization_principle_holds : valuation_specialization_principle) (e : PowerSeries u.W →+* ℂ) : ∃ q : ℚ_[p], ∀ (u' : bounded_lattice_pairs_of_mem p) s' (x : b.R →+* u'.W) q', valuation_comparison_at_level u e u' s' →
    valuation_orbit_relation u u' → (∀ r, (p : u'.W) ∣ x r → (p : b.R) ∣ r) → NormalizedMultiplicativeWeight C S Q u' (fun l => x (ι (g.f l))) q' → q' = u'.j q := by
  by_cases h : ∃ (u₁ : bounded_lattice_pairs_of_mem p) (s₁ : ℂ →+* ℂ) (x₁ : b.R →+* u₁.W), valuation_comparison_at_level u e u₁ s₁ ∧ valuation_orbit_relation u u₁ ∧ ∀ r, (p : u₁.W) ∣ x₁ r → (p : b.R) ∣ r
  swap
  · exact ⟨0, fun u' s' x _ a b c => absurd ⟨u', s', x, a, b, c⟩ h⟩
  obtain ⟨u₁, s₁, x₁, g₁, a₁, i₁⟩ := h
  obtain ⟨q, hq⟩ := A.analytic_growth_of_local_bounds exists_uniform_valuation_bound_of_is_algebraic hK hb exists_uniform_exponent_for_matrix_coefficients aut integral_polynomial_of_ranked_valuation fn X affine_lie_morphism_of_torsion_fixed hk h_loc_13021 sum_109 a₁ x₁ i₁
  refine ⟨q, fun finite_index_system_data s₂ x₂ q' g₂ a₂ i₂ v => ?_⟩
  obtain ⟨_, exists_unique_adic_variable_lift, -⟩ := b.exists_unique_adic_variable_lift
  obtain ⟨m, t, ht⟩ := exists_finite_bihomogeneous_relations exists_unique_adic_variable_lift
  choose r hr using fun i => Ideal.Quotient.mk_surjective (t i)
  have key : ∀ (u' : bounded_lattice_pairs_of_mem p) (x : b.R →+* u'.W), (∀ r, (p : u'.W) ∣ x r → (p : b.R) ∣ r) → ∀ h : MvPolynomial (Fin m) ℤ,
      u'.v.ν (aeval (fun i => (x (r i) : ℂ)) h) < 1 ↔ (p : b.R) ∣ aeval r h := fun u' x i h => by
    rw [← show ((x (aeval r h) : u'.W) : ℂ) = aeval (fun i => (x (r i) : ℂ)) h from bounded_projection_integer_matrix (u'.W.subtype.comp x) r h, ← tez_100]
    exact ⟨i _, fun d => by simpa only [map_natCast] using map_dvd x d⟩
  obtain ⟨τ, iso, c⟩ := valuation_specialization_principle_holds p u e finite_index_system_data u₁ s₂ s₁ (Fin m) (fun i => x₂ (r i)) (fun i => x₁ (r i)) g₂ g₁
    (fun i => ⟨((finite_index_system_data.hW _).1 (x₂ _).2).2, ((u₁.hW _).1 (x₁ _).2).2⟩) fun h => (key finite_index_system_data x₂ i₂ h).trans (key u₁ x₁ i₁ h).symm
  let x := (valuation_ring_equiv iso).toRingHom.comp x₂
  have cg : map_mod_principal p x = map_mod_principal p x₁ := ht _ _ _ fun i => by
    rw [← hr i]
    exact Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ((tez_100 u₁ (x := x (r i) - x₁ (r i))).2 (c i)))
  have exists_uniform_theta_exponent := IntegralExtensions.A.valuation_preserving_map_padic_embedding finite_index_system_data u₁ τ.toRingHom iso.1
  have := X.aeval_preserves_congruence iso ((congrArg τ (a₂ _ X.al)).symm.trans ((exists_uniform_theta_exponent _).trans (a₁ _ X.al))) (fun _ => rfl) v
    ((hq x (fun f => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (DFunLike.congr_fun cg (quadratic_form_eq_neg_trace p _ f)))) _).2 rfl)
  exact τ.injective (this.symm.trans (exists_uniform_theta_exponent q).symm)

end finite_scale_index.IntegralExtensions.OrthogonalIdempotentDecomposition
