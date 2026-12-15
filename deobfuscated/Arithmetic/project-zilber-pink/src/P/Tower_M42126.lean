import P.ExistsBoundedCounterexampleCondition_M52569
import P.ExistsResidueMatrixWitness_M81335

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.ValuationLinearAlgebra.Q
open Matrix finite_scale_index.L finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators.PadicComplexRealization finite_scale_index.IntegralValuations
open finite_scale_index.ValuationLinearAlgebra.P hiding arithmetic_function_family_of_intertwining
open finite_scale_index.fib_100.int_102 (coordinate_map_mul_vec representation_ext)
open finite_scale_index.fib_100 (InvolutionPreservingRepresentation pairing_condition_of_abs_det_le map_ad_integral_lie_bracket conjugate_period_lattice_refl is_symm_congr conjugate_period_lattice_trans conjugate_period_lattice_mul conjugate_period_lattice_of_dvd_1 graded_matrix_ring local_matrix_mul_vec_mem generated_le_of_subset)
open finite_scale_index.integral_matrix_polynomial_bound (PadicComplexValuation WeightedPullbackData Eqv uniform_polynomial_criterion Gal_100 ContainsSpecialLinear_1 intermediate_field_of_polynomial_hypotheses trdeg_of_independent_coordinate_polynomials arithmetic_function_family_of_intertwining filtered_action_condition admissible_real_coordinates GermExpressionBound)
variable {D : IsHypersurfacePresentation} {p d M N j e : ℕ} {v : PadicComplexValuation p} {V : ValuationSubring ℂ} {C : D.LevelIndexedCoordinateFamily} {T : CompatibleLevelOperators} {o : ProjectiveRealization T D} {m : T.PadicComplexRealization} {g g' : T.G}
  {γ γ' : matrix_transformation_group D.n} {A : Subgroup T.G} {x x' : T.X} {σ : ℂ ≃+* ℂ} {u : ℕ → transform_compatible D.n ℤ} {E : transform_compatible D.n ℂ} {c y y' : complex_coordinate_condition D.n ℝ} {𝔱 : RootCorootAxioms D.n}

theorem smul_mem_sum_bound (h : o.mat g = pairing_condition_of_abs_det_le γ.1) (k : o.mat g' = pairing_condition_of_abs_det_le γ'.1) : o.mat (g * g') = pairing_condition_of_abs_det_le (γ * γ').1 := by rw [map_mul, h, k, ← coordinate_map_mul_vec]; rfl
theorem exists_commuting_isometry_fixing_base (h : o.mat g = pairing_condition_of_abs_det_le γ.1) : o.mat g⁻¹ = pairing_condition_of_abs_det_le γ⁻¹.1 :=
  left_inv_eq_right_inv (a := pairing_condition_of_abs_det_le γ.1) (by rw [← h, ← map_mul, inv_mul_cancel, map_one]) (lift_mul_inv_and_inv_mul (R := ℚ) γ).1
theorem matrix_representation_pow (h : o.mat g = pairing_condition_of_abs_det_le γ.1) (n : ℕ) : o.mat (g ^ n) = pairing_condition_of_abs_det_le (γ ^ n).1 := by
  induction n with
  | zero => rw [pow_zero, pow_zero, map_one]; exact det_bound_one.symm
  | succ n i => rw [pow_succ, pow_succ]; exact smul_mem_sum_bound i h
theorem projection_smul_eq_arithmetic_action (h : o.mat g = pairing_condition_of_abs_det_le γ.1) (x : T.X) : o.pr (g • x) = arithmeticAction_1 γ (o.pr x) := by rw [o.eqv, h, matrix_action_eq_arithmetic_action]
theorem projection_smul_2 (t : ℂˣ) (x : T.X) : o.pr (t • x) = o.pr x := ((o.im.2 _ _).2 ⟨t, rfl⟩).symm
theorem projection_mem_domain (x : T.X) : o.pr x ∈ D.X := o.im.1.le ⟨x, rfl⟩
theorem mem_level_group_iff (is : Is o 1 C M m) : g ∈ m.Γ ↔ ∃ γ ∈ D.norm_kronecker_eq_mul M, o.mat g = pairing_condition_of_abs_det_le γ.1 := by simpa using is.norm_kronecker_eq_mul g
theorem exists_group_matrix_lift (is : Is o 1 C M m) (h : γ ∈ D.norm_kronecker_eq_mul M) : ∃ g ∈ m.Γ, o.mat g = pairing_condition_of_abs_det_le γ.1 :=
  let ⟨g, e⟩ := (o.inj.2 _).2 (exists_weighted_pullback_2 h); ⟨g, (mem_level_group_iff is).2 ⟨γ, h, e⟩, e⟩
theorem orbit_approximation_even_scale (D : IsHypersurfacePresentation) : WeightedPullbackData D D 1 1 := by
  have h : D.Hom D 1 := ⟨by simp, fun y hy => by simpa using hy⟩
  exact ⟨one_pos, h, 1, h, one_mul _, one_mul _, fun i j => by simp only [one_apply]; split_ifs <;> simp⟩
theorem tower_1 (differential_system_pairing : simultaneous_projective_realization) (C : D.LevelIndexedCoordinateFamily) : ∃ (T : CompatibleLevelOperators) (o : ProjectiveRealization T D) (m : T.PadicComplexRealization), Is o 1 C 3 m :=
  let ⟨T, o, h⟩ := differential_system_pairing D 1 (fun _ => D) (fun _ => C) (fun _ => 1) (fun _ => 3) one_pos fun _ => ⟨⟨1, orbit_approximation_even_scale D⟩, three_pos, dvd_rfl⟩
  ⟨T, o, h 0⟩
theorem scalar_eq_one_of_eval_eq {t : ℂˣ} (h : ∀ i, T.ev (t • x) (m.z i) = T.ev x (m.z i)) : t = 1 := by
  obtain ⟨c, k, n⟩ := ((m.homogeneous_system_of_integral_extension _).1 ⟨x, rfl⟩).1
  obtain ⟨i, r⟩ := Finsupp.support_nonempty_iff.2 (show c ≠ 0 by rintro rfl; exact m.common_positive_degree.1.ne (by simpa using m.common_positive_degree.2 _ k))
  exact Units.ext ((mul_eq_right₀ (n i r)).1 (by simpa using (m.map_zeta_ratio_inv_action i t x).symm.trans (h i)))
theorem coprime_of_mem_filtered_action {n : ℕ} (hp : p.Prime) (h : N ∈ filtered_action_condition n p) : N.Coprime p :=
  ((Nat.Prime.coprime_iff_not_dvd hp).2 fun k => h.2 p hp k (Dvd.intro _ rfl)).symm
theorem pos_of_coprime_prime (hp : p.Prime) (h : N.Coprime p) : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; exact hp.one_lt.ne' (by simpa using h))
theorem monodromy_comparison_identity (inj : ratio_data_of_finite_fiber_images) (G : PairedRepresentationBounds m V p) {I τ} (c : valuation_relation_condition m V x I τ) (r : m.cartier_image_condition Alg_100 x) : monodromy_comparison_condition m V (p ^ 0) 1 1 AlgEquiv.refl x I τ :=
  ⟨⟨c, r⟩, ⟨fun _ _ => by simp, by simp⟩, fun i => ⟨compatible_lift_of_generators inj G c (m.coordinate_mem_of_irreducible_chart V i), fun j a => by simp [mul_comm]⟩⟩
def differential_realization_compatibility (C : D.LevelIndexedCoordinateFamily) (o : ProjectiveRealization T D) (m : T.PadicComplexRealization) (x : T.X) (σ : ℂ ≃+* ℂ) : Prop := (∀ i, σ (T.ev x (m.z i)) = T.ev x (m.z i)) ∧
  ∀ y y' u, C.GaloisLevelCompatibility σ y y' u → ∃ Ψ, AdmissibleSubobjectAction C o m 3 σ u Ψ
theorem lie_comparison_vanishing_bound (is : Is o 1 C 3 m) (r : m.cartier_image_condition Alg_100 x) : ∃ K : BoundedLieFiltration, FiniteDimensional ℚ K ∧ m.cartier_image_condition K x ∧ ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) →
    ∀ x', m.cartier_image_condition K x' → differential_realization_compatibility C o m x' σ := by
  obtain ⟨ζ, a, h⟩ := is.compatible_correspondences_of_level
  refine ⟨.adjoin ℚ (Set.range fun i : Option m.κ => i.elim ζ fun i => T.ev x (m.z i)), IntermediateField.finiteDimensional_adjoin
    (Set.forall_mem_range.2 (Option.forall.2 ⟨a.isIntegral, fun i => (mem_algebraicClosure_iff.1 (r i)).isIntegral⟩)),
    fun i => IntermediateField.subset_adjoin _ _ ⟨some i, rfl⟩, fun σ f x' k => ⟨fun i => f _ (k i), fun y y' u n => ?_⟩⟩
  simpa only [AdmissibleSubobjectAction, trace_one_ne_zero_of_finite_extension, Matrix.one_mul, Matrix.mul_one] using
    h σ y y' u (f _ (IntermediateField.subset_adjoin _ _ ⟨none, rfl⟩)) n (C.wf _ _ _ _ n).2.2.1
def CompatibleLevelCorrespondences (C : D.LevelIndexedCoordinateFamily) (o : ProjectiveRealization T D) (m : T.PadicComplexRealization) (v : PadicComplexValuation p) : Prop := ∀ σ y y' u Ψ (N : ℕ) j A, C.GaloisLevelCompatibility σ y y' u → ConjugatePeriodLattice 3 (u 3) 1 →
  AdmissibleSubobjectAction C o m 3 σ u Ψ → N.Coprime p → lie_word_compatibility v o (3 * N) j A → (∀ f, Ψ f ∈ T.exists_base_coordinates_of_galois_stable_line A ↔ f ∈ T.exists_base_coordinates_of_galois_stable_line A) ∧ ∀ d ∈ m.Γ, ∀ d' ∈ m.Γ,
    (∀ f ∈ T.exists_base_coordinates_of_galois_stable_line A, Ψ (T.ρ d f) = T.ρ d' (Ψ f)) → characters_agree_on_domain v N j (pairing_condition_of_abs_det_le (u (N * p ^ j)) * o.mat d) (o.mat d' * pairing_condition_of_abs_det_le (u (N * p ^ j)))
section
variable (P : IsScaledOrthogonalProjection D E) (i : analytic_ideal_condition_1 v E)
include P i
theorem mem_of_level_matrix_equality (l : lie_word_compatibility v o N j A) (g : T.G) : ∀ γ ∈ D.norm_kronecker_eq_mul (N * p ^ j), o.mat g = pairing_condition_of_abs_det_le γ.1 → g ∈ A := fun γ h e =>
  (l g).2 ⟨γ, ⟨generated_le_of_subset (Dvd.intro _ rfl) h, det_bound_one (n := D.n) ▸ (characters_agree_of_congruence P i (exists_entry_sub_one_eq_mul h)).2⟩, e⟩
theorem uniform_polynomial_criteria (hp : p.Prime) (is_compatible_lie_extension : 0 < N) (k : fib_100.representation_sequence_condition u) {α} :
    characters_agree_on_domain v N j α (pairing_condition_of_abs_det_le (u (N * p ^ j))) ↔ Eqv p N α (pairing_condition_of_abs_det_le (u N)) ∧ uniform_polynomial_criterion v D j α (pairing_condition_of_abs_det_le (u (p ^ j))) := by
  have z := Nat.mul_pos is_compatible_lie_extension (pow_pos hp.pos j)
  have a := equivalent_of_conjugate_lattices (l := p) (k N _ z (Dvd.intro _ rfl))
  have b := (character_difference_bound (v := v) (k (p ^ j) _ z (Dvd.intro_left _ rfl))).r i.1
  rw [characters_agree_on_domain, uniform_criterion_iff_congruent P i, uniform_criterion_iff_congruent P i]
  exact and_congr ⟨fun h => eqv_trans h (eqv_symm a), fun h => eqv_trans h a⟩
    ⟨fun h => (h.add b.exi_106).reindex_bounded_family (by noncomm_ring), fun h => (h.add b).reindex_bounded_family (by noncomm_ring)⟩
theorem induced_specialization_of_admissible_action (hp : p.Prime) (mk : CompatibleLevelCorrespondences C o m v) (f : differential_realization_compatibility C o m x σ) (n : C.GaloisLevelCompatibility σ (o.pr x) (o.pr x) u) (k : N.Coprime p)
    (l : lie_word_compatibility v o (3 * N) j A) (le : A ≤ m.Γ) {Ψ} (a : AdmissibleSubobjectAction C o m 3 σ u Ψ) : induced_specialization m σ Ψ A x := by
  obtain ⟨s, h⟩ := a.2.2 _ A (Nat.mul_pos (Nat.mul_pos three_pos (pos_of_coprime_prime hp k)) (pow_pos hp.pos j)) (mem_of_level_matrix_equality P i l) x x u n conjugate_period_lattice_refl
  obtain rfl := scalar_eq_one_of_eval_eq (t := s) fun i => by rw [← f.1, ← h _ (mem_span_of_mem_bounded le (m.mem_subgroup_space_of_mem_top i)), a.2.1]
  exact ⟨a.1, a.2.1, (mk σ _ _ u Ψ N j A n (C.wf _ _ _ _ n).2.2.1 a k l).1, by rwa [one_smul] at h⟩
theorem level_monodromy_comparison (prime_valuation_of_theta_relations : even_theta_relations_condition) (is : Is o 1 C 3 m) (G : PairedRepresentationBounds m v.V p) (cp : m.theta_family_condition v.V) (mk : CompatibleLevelCorrespondences C o m v) {s Φ I τ}
    (B : monodromy_comparison_condition m v.V (p ^ e) s g Φ x I τ) (F : section_coordinate_condition v.V (p ^ e) σ) (f : differential_realization_compatibility C o m x σ) (n : C.GaloisLevelCompatibility σ (o.pr x) (o.pr x) u) (k : N.Coprime p)
    (l : lie_word_compatibility v o (3 * N) j A) (L : Ari_100 m A) (exists_unique_adic_variable_lift : m.SplitInvariantFrame v.V A) : RationalAndLocalMatrixData v 3 (reindex_sigma_of_admissible m m g).factorial N j (o.mat g) u := fun γ h => by
  obtain ⟨Ψ, a⟩ := f.2 _ _ u n
  obtain ⟨g₀, r, q⟩ := exists_group_matrix_lift is h
  obtain ⟨d, d1, d2, d3⟩ := prime_valuation_of_theta_relations T m v.V p G e s g Φ x I τ σ Ψ A B F (induced_specialization_of_admissible_action P i G.1 mk f n k l L.2.1 a) L exists_unique_adic_variable_lift cp g₀ r
  obtain ⟨b, -, evr_100⟩ := (mem_level_group_iff is).1 d1.1
  obtain ⟨b', -, blm_100⟩ := (mem_level_group_iff is (g := g * d * g⁻¹)).1 d1.2
  obtain ⟨w, tez_100, twm_100⟩ := (l _).1 d2
  obtain rfl : b⁻¹ * γ ^ _ = w := Units.ext (representation_ext ((smul_mem_sum_bound (exists_commuting_isometry_fixing_base evr_100) (matrix_representation_pow q _)).symm.trans twm_100))
  have := (mk σ _ _ u Ψ N j A n (C.wf _ _ _ _ n).2.2.1 a k l).2 d d1.1 _ d1.2 d3
  refine ⟨b, b', ⟨generated_le_of_subset (Dvd.intro_left _ rfl) tez_100.1, tez_100.2⟩, show pairing_condition_of_abs_det_le b'.1 * _ = _ * pairing_condition_of_abs_det_le b.1 from ?_, ?_⟩
  · rw [← evr_100, ← blm_100, ← map_mul, ← map_mul, inv_mul_cancel_right]
  · rwa [evr_100, show o.mat ((MulAut.conj g).toMonoidHom d) = _ from blm_100] at this
end
theorem scaled_denominators_of_eigenbasis {ι : Type} (b : Module.Basis ι ℂ (complex_coordinate_condition D.n ℂ)) {h} (a : h ∈ exists_uniform_bound_of_small_sq_integral 𝔱) (k : ∀ i, ∃ l : ℤ, ad D.L ℂ h *ᵥ b i = (l : ℂ) • b i) :
    has_scaled_derivative_denominators 𝔱 h := ⟨Submodule.span_mono (by rintro _ ⟨x, r, rfl⟩; exact ⟨_, Submodule.subset_span ⟨x, r, rfl⟩, rfl⟩) a, fun x l x0 q => by
  classical
  choose χ k using k
  obtain ⟨i, n⟩ := not_forall.1 (mt b.forall_coord_eq_zero_iff.1 x0)
  have := LinearMap.congr_fun (b.ext (f₁ := b.coord i ∘ₗ (ad D.L ℂ h).mulVecLin) (f₂ := (χ i : ℂ) • b.coord i) fun s => by
    by_cases z : s = i <;> simp [k, z]) x
  rw [LinearMap.comp_apply, mulVecLin_apply, q, map_smul] at this
  exact ⟨χ i, mul_right_cancel₀ n this⟩⟩
theorem exists_reduction_compatible_field (G : PairedRepresentationBounds m V p) : ∃ (κ : Type) (_ : Field κ) (r : m.A V ⊤ →+* κ), ReductionCompatible r := by
  obtain ⟨-, _, _, _, -, h⟩ := G
  haveI := h.linear_dependence_of_minpoly_degree_bound
  refine ⟨FractionRing (m.A V ⊤ ⧸ m.map_aeval_eq_zero_of_ker_le V ⊤), inferInstance, (algebraMap (m.A V ⊤ ⧸ m.map_aeval_eq_zero_of_ker_le V ⊤) _).comp (Ideal.Quotient.mk _), fun a =>
    (map_eq_zero_iff _ (IsFractionRing.injective (m.A V ⊤ ⧸ m.map_aeval_eq_zero_of_ker_le V ⊤) _)).trans Ideal.Quotient.eq_zero_iff_mem, fun b => ?_⟩
  obtain ⟨a, a', -, rfl⟩ := IsFractionRing.div_surjective (A := m.A V ⊤ ⧸ m.map_aeval_eq_zero_of_ker_le V ⊤) b
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a'
  exact ⟨a, a', rfl⟩
theorem galois_orbit_change_level {h δ} (k : M ∣ N) (t : Gal_100 v 𝔱 N h δ) : Gal_100 v 𝔱 M h δ := ⟨t.1, t.2.1, equivalence_of_level_dvd k t.2.2.1, t.2.2.2⟩
theorem coefficient_ring_away_from_three : EventuallyRingHom fun p _ => p ≠ 3 := eventually_ring_hom_mono_1 (coprime_subgroup_coefficient_ring three_pos) fun p _ _ h => by rintro rfl; simp at h
theorem exists_lift_of_base_point (inj : ratio_data_of_finite_fiber_images) (integer_ring_criterion_of_saturation : exists_small_kernel_vector_3) (list_condition_of_valuation : bounded_tower_monodromy_comparison) (bounded_relation_complexity_of_section_coordinate : differential_height_family_condition) (tor : rational_box_arithmetic_condition) (t1 : orbit_data_product_and_uniqueness) (eta_100 : kernel_vector_polynomial_valuation_condition) (one : One D 𝔱) (ρ : ArithmeticProjectorData D 𝔱)
    (is : Is o 1 C 3 m) : ∃ x, o.pr x = D.y₀ ∧ m.cartier_image_condition Alg_100 x ∧ (EventuallyRingHom fun p v => PairedRepresentationBounds m v.V p ∧ m.theta_family_condition v.V ∧ m.WittCoordinateLift v.V x) ∧ holds_after_finite_extension fun p v =>
      ∃ δ, SelfAdjointLieProjection v D.y₀ 𝔱 (o.mat δ) ∧ (∀ (t : ℂˣ) I τ, valuation_relation_condition m v.V (t • x) I τ → m.cartier_image_condition Alg_100 (t • x) → ∃ s Φ, monodromy_comparison_condition m v.V p s δ Φ (t • x) I τ) ∧
        ∀ (N : ℕ) j A, N.Coprime p → lie_word_compatibility v o (3 * N) j A → Ari_100 m A → m.SplitInvariantFrame v.V A := by
  obtain ⟨K, d, x, _, d0, base_bound_of_witness, r, h⟩ := integer_ring_criterion_of_saturation D 𝔱 ρ C 3 T o m one three_pos dvd_rfl is
  have r' : m.cartier_image_condition Alg_100 x := fun i => mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic (⟨_, r i⟩ : K)).algHom K.val)
  refine ⟨x, base_bound_of_witness, r', eventually_ring_hom_mono_1 (eventually_ring_hom_of_prime_condition h) fun _ _ _ a => ⟨a.1, a.2.1, a.2.2.1⟩, holds_after_finite_extension_mono (analytic_parametrization_and (analytic_parametrization_and (weight_splitting_after_extension K)
    (tor D _ 𝔱 (3 * d) one.1 (by positivity))) (analytic_parametrization_of_finite_data (valuation_condition_and (valuation_condition_and (eventually_ring_hom_of_prime_condition h) coefficient_ring_away_from_three)
      ((eta_100 D C 3 T o m three_pos dvd_rfl is).2.2 _ 𝔱 one.1)))) ?_⟩
  rintro p v hp ⟨⟨sp, tr⟩, ⟨⟨G, -, pt, -, h⟩, projection_eq_of_bracket_eq_zero⟩, eta_100⟩
  have w : ∀ s i, ∃ l : ℤ, ad D.L ℂ (ρ.e (s, 1)) *ᵥ ρ.e i = (l : ℂ) • ρ.e i := fun s i =>
    ⟨if s = i.1 then 1 - i.2.1 else 0, by rw [ρ.wt]; split_ifs <;> simp⟩
  choose δ' h' using fun j : Fin T.n => tr _ (scaled_denominators_of_eigenbasis ρ.e (ρ.tor (ρ.J (j.cast o.can.2))) (w _))
  choose δ e using fun j => (o.inj.2 (δ' j)).2 ⟨_, (h' j).1.choose_spec⟩
  obtain rfl := funext e
  obtain ⟨κ, _, r, R⟩ := exists_reduction_compatible_field G
  obtain ⟨s, Φ, φ, f1, f2⟩ := h sp v.lt κ r δ R h'
  have b := list_condition_of_valuation T m m v.V p κ κ r r G G R R x s δ Φ φ f1 f2
  have k : ∀ L : List (Fin T.n), let a := (L.map fun j => ρ.e (ρ.J (j.cast o.can.2), 1)).sum
      (a ∈ exists_uniform_bound_of_small_sq_integral 𝔱 ∧ ∀ i, ∃ l : ℤ, ad D.L ℂ a *ᵥ ρ.e i = (l : ℂ) • ρ.e i) ∧ Gal_100 v 𝔱 3 a (o.mat (L.map δ).prod) := fun L => by
    induction L with
    | nil => exact ⟨⟨zero_mem _, fun i => ⟨0, by simp [ad_zero_2]⟩⟩, by
        rw [List.map_nil, List.map_nil, List.prod_nil, map_one, List.sum_nil]
        refine ⟨⟨0, by simpa using orbit_approximation_even_scale D⟩, fun a _ => one_mulVec a, valuation_transfer_equiv_refl, fun y k l frame_residual a b => ?_⟩
        rw [ad_zero_2, zero_mulVec, eq_comm, smul_eq_zero_iff_left frame_residual, Int.cast_eq_zero] at a
        rw [transform_single_one, one_mulVec] at b
        rw [a, ← smul_left_injective ℂ frame_residual ((one_smul ℂ y).trans b), map_one, zpow_zero]⟩
    | cons j L k =>
      simp only [List.map_cons, List.sum_cons, List.prod_cons, map_mul]
      exact ⟨⟨add_mem (ρ.tor _) k.1.1, fun i => let ⟨l, a⟩ := w (ρ.J (j.cast o.can.2)) i; let ⟨l', b⟩ := k.1.2 i
        ⟨l + l', by rw [ad_add_3, add_mulVec, a, b, Int.cast_add, add_smul]⟩⟩, ((t1 D _ 𝔱 one.1).2 p v 3 _ _ _ _ hp projection_eq_of_bracket_eq_zero
          (scaled_denominators_of_eigenbasis ρ.e (ρ.tor _) (w _)) (scaled_denominators_of_eigenbasis ρ.e k.1.1 k.1.2) (galois_orbit_change_level (Dvd.intro _ rfl) (h' j)) k.2).1⟩
  have ty : SelfAdjointLieProjection v D.y₀ 𝔱 (o.mat (List.ofFn δ).prod) := by
    have := (k (List.finRange _)).2
    rwa [← Fin.sum_univ_def, ← List.ofFn_eq_map, show ∑ i : Fin T.n, ρ.e (ρ.J (i.cast o.can.2), 1) = Complex.I • block_mem_lie_algebra_iff D.y₀ from
      ((finCongr o.can.2).sum_comp fun j => ρ.e (ρ.J j, 1)).trans ρ.finite_criterion_of_specialization.symm] at this
  refine ⟨_, ty, b, fun N j A c l L => ?_⟩
  obtain ⟨I, τ, t⟩ := (inj T m v.V p G _).1 ((one_smul ℂˣ x).symm ▸ pt : m.WittCoordinateLift v.V ((1 : ℂˣ) • x))
  obtain ⟨s', Φ', B⟩ := b 1 I τ t ((one_smul ℂˣ x).symm ▸ r')
  exact bounded_relation_complexity_of_section_coordinate T m v.V p G _ _ _ _ _ _ A B L (eta_100 N j A _ c l ty)
theorem valuation_bound_of_matrix_continuity (f670928 : analytic_matrix_data.idempotent_component_hom) (e2 : analytic_matrix_data.analytic_continuity_condition_6) : valued_field_extension_condition_2 := by
  intro _ tendsto_padic_of_pow_dvd_sub differential_system_pairing inertia_action_of_finite_order _ inj roots integer_ring_criterion_of_saturation list_condition_of_valuation bounded_relation_complexity_of_section_coordinate prime_valuation_of_theta_relations tor local_height_condition_holds_1 _ _ t1 eta_100 polynomial_valuation_reduction_2 matrix_entry_criterion D C 𝔱 one
  obtain ⟨ρ⟩ := roots D 𝔱 one
  obtain ⟨T, o, m, is⟩ := tower_1 differential_system_pairing C
  obtain ⟨x, base_bound_of_witness, r, h1, h2⟩ := exists_lift_of_base_point inj integer_ring_criterion_of_saturation list_condition_of_valuation bounded_relation_complexity_of_section_coordinate tor t1 eta_100 one ρ is
  obtain ⟨K, _, h_loc_15430, fx⟩ := lie_comparison_vanishing_bound is r
  obtain ⟨E, P, h3⟩ := proj_comp_smul_add f670928 e2 tendsto_padic_of_pow_dvd_sub D
  have h := valuation_condition_and (valuation_condition_and (valuation_condition_and h1 h3) (valuation_condition_and (local_height_condition_holds_1.1 K ‹_›) coefficient_ring_away_from_three))
    (valuation_condition_and (eta_100 D C 3 T o m three_pos dvd_rfl is).2.1 (polynomial_valuation_reduction_2 D C 3 T o m three_pos dvd_rfl is))
  choose N₀ is_compatible_lie_extension cm using fun g : T.G => matrix_entry_criterion D 3 _ three_pos dvd_rfl (reindex_sigma_of_admissible m m g).factorial_pos one.2.1
  rw [← base_bound_of_witness] at h2 ⊢
  refine ⟨eventually_ring_hom_mono_1 (valuation_condition_and h (eventually_ring_hom_of_prime_condition (eventually_mem_of_pos D.n (is_compatible_lie_extension 1)))) ?_, holds_after_finite_extension_mono (analytic_parametrization_and (analytic_parametrization_of_finite_data h) (analytic_parametrization_and h2 (weight_splitting_after_extension K))) ?_⟩
  · rintro p v hp ⟨⟨⟨⟨⟨G, cp, pt⟩, i⟩, f, projection_eq_of_bracket_eq_zero⟩, eta_100, mk⟩, al⟩ M a σ u F n
    obtain ⟨I, τ, t⟩ := (inj T m v.V p G _).1 pt
    obtain ⟨u', wf, -⟩ := (local_matrix_mul_vec_mem D (graded_matrix_ring C) σ _ _ u n).1
    obtain ⟨A, l, L, reindex_sigma_of_admissible, -⟩ := eta_100 _ 0 (coprime_of_mem_filtered_action hp (dependent_mul a al))
    have := (cm 1 p v 0 _ 0 _ u u' hp (by simp) (by simpa using orbit_approximation_even_scale D) (by rw [map_one]; exact valuation_transfer_equiv_refl) projection_eq_of_bracket_eq_zero wf (tendsto_padic_of_pow_dvd_sub D C σ _ _ u n)).1 M a.1
      (level_monodromy_comparison P i prime_valuation_of_theta_relations is G cp mk (monodromy_comparison_identity inj G t r) (by simpa using F) (fx σ (f σ (.inl F)) x h_loc_15430) n (coprime_of_mem_filtered_action hp (dependent_mul a al)) l L
        (inertia_action_of_finite_order T m v.V p G A L (reindex_sigma_of_admissible rfl (dependent_mul a al))))
    exact ⟨by simpa using this, det_bound_one (n := D.n) ▸ uniform_polynomial_criterion_zero P i⟩
  rintro p v hp ⟨⟨⟨⟨⟨G, cp, pt⟩, i⟩, f, projection_eq_of_bracket_eq_zero⟩, eta_100, mk⟩, ⟨δ, ty, b, exists_unique_adic_variable_lift⟩, sp⟩ M j a
  obtain ⟨I, τ, t⟩ := (inj T m v.V p G _).1 pt
  have key : ∀ e s g Φ k, monodromy_comparison_condition m v.V (p ^ e) s g Φ x I τ → WeightedPullbackData D D (p ^ k) (o.mat g) → Eqv p 3 (o.mat g) 1 →
      (∀ σ, section_coordinate_condition v.V (p ^ e) σ → ∀ a ∈ K, σ a = a) → admissible_parameter_pair v C (o.pr x) (p ^ e) (o.mat g) M j := fun e s g Φ k B hk ev f σ u F n => by
    obtain ⟨u', wf, -⟩ := (local_matrix_mul_vec_mem D (graded_matrix_ring C) σ _ _ u n).1
    obtain ⟨w, N₁, n1, power_growth_estimate_of_le_pow⟩ := Nat.exists_eq_pow_mul_and_not_dvd (is_compatible_lie_extension g).ne' p hp.ne_one
    have c : ∀ (N : ℕ) j, N.Coprime p → RationalAndLocalMatrixData v 3 (reindex_sigma_of_admissible m m g).factorial N j (o.mat g) u := fun N j c =>
      let ⟨A, l, L, _⟩ := eta_100 N j c; level_monodromy_comparison P i prime_valuation_of_theta_relations is G cp mk B F (fx σ (f σ F) x h_loc_15430) n c l L (exists_unique_adic_variable_lift N j A c l L)
    have := cm g p v w N₁ k _ u u' hp power_growth_estimate_of_le_pow hk ev projection_eq_of_bracket_eq_zero wf (tendsto_padic_of_pow_dvd_sub D C σ _ _ u n)
    exact (uniform_polynomial_criteria P i hp (pos_of_coprime_prime hp a) (cyclotomic_exponents_compatible n)).2 ⟨this.1 M (pos_of_coprime_prime hp a) (c _ 0 (a.mul_left ((hp.coprime_iff_not_dvd.2 n1).symm))),
      this.2 (fun j => c 1 j (Nat.coprime_one_left p)) j⟩
  have com_109 := key 0 _ _ _ 0 (monodromy_comparison_identity inj G t r) (by simpa using orbit_approximation_even_scale D) (by rw [map_one]; exact valuation_transfer_equiv_refl) fun σ F =>
    f σ (.inl (by simpa using F))
  refine ⟨by simpa using com_109, fun δ' ty' => ?_⟩
  have cc := t1 D _ 𝔱 (base_bound_of_witness ▸ one.1 : ContainsSpecialLinear_1 D (o.pr x) 𝔱)
  obtain rfl := (cc.2 p v 3 _ _ _ _ hp projection_eq_of_bracket_eq_zero cc.1 cc.1 ty ty').2 dvd_rfl rfl
  obtain ⟨s, Φ, B⟩ := b 1 I τ (by rwa [one_smul]) (by rwa [one_smul])
  simpa using key 1 s δ Φ _ (by simpa using B) ty.1.choose_spec ty.2.2.1 fun σ F => f σ (.inr ⟨sp, by simpa using F⟩)

end finite_scale_index.ValuationLinearAlgebra.Q
