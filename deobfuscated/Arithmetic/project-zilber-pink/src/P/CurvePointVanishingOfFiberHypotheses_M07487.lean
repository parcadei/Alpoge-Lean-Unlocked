import P.NumberFieldCoordinateConditions_M89191
import P.IsIntegralOfPrimeLocalTests_M52667
import P.ExistsBranchedFibersAndPullback_M45754

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.IntegralExtensionTheory.IntegralExtension_4
open finite_scale_index finite_scale_index.IsHypersurfacePresentation MvPolynomial PolynomialMethods.PadicComplexRealization
open PolynomialMatrix_4 (is_relative_polynomial_zero_locus CommonFormallyEtaleHypersurfaceChart)

open IntermediateField in
theorem exists_bounded_number_field_extension {d b : ℕ} {K : IntermediateField ℚ ℂ} (h : complex_intermediate_field_bound d K) {ζ : ℂ} (a : is_dependent_over_set b ζ) :
    0 < d ∧ ∃ K', complex_intermediate_field_bound (d * b) K' ∧ ζ ∈ K' ∧ K ≤ K' ∧ K.relrank K' ≤ b := by
  obtain ⟨m, t, L, a1, a2, a3, rfl⟩ := h
  obtain ⟨P, p0, p1, -, p2⟩ := a
  have q0 := (Polynomial.map_ne_zero_iff (algebraMap ℤ L).injective_int).2 p0
  have definable_formula_exists_arrays := (Polynomial.aeval_map_algebraMap L ζ P).trans p2
  have i : IsIntegral L ζ := IsAlgebraic.isIntegral ⟨_, q0, definable_formula_exists_arrays⟩
  have := adjoin.finiteDimensional i
  have := Module.Free.of_divisionRing L L⟮ζ⟯
  have := Module.Free.of_divisionRing (adjoin ℚ (Set.range t)) L
  have f : Module.finrank L L⟮ζ⟯ ≤ b := (adjoin.finrank i).trans_le
    ((Polynomial.natDegree_le_of_dvd (minpoly.dvd _ ζ definable_formula_exists_arrays) q0).trans (Polynomial.natDegree_map_le.trans p1))
  have le : L.restrictScalars ℚ ≤ (L⟮ζ⟯.restrictScalars (adjoin ℚ (Set.range t))).restrictScalars ℚ :=
    fun z m => L⟮ζ⟯.algebraMap_mem ⟨z, m⟩
  have fd : FiniteDimensional (adjoin ℚ (Set.range t)) L⟮ζ⟯ := Module.Finite.trans L L⟮ζ⟯
  refine ⟨Module.finrank_pos.trans_le a3, _, ⟨m, t, L⟮ζ⟯.restrictScalars _, a1, fd,
    (Module.finrank_mul_finrank (adjoin ℚ (Set.range t)) L L⟮ζ⟯).ge.trans (Nat.mul_le_mul a3 f), rfl⟩, mem_adjoin_simple_self L ζ, le, ?_⟩
  rw [relrank_eq_rank_of_le le]
  exact (Module.finrank_eq_rank L L⟮ζ⟯).ge.trans (Nat.cast_le.2 f)
theorem exists_bounded_field_containing_finset (s : Finset ℂ) : ∃ d K, complex_intermediate_field_bound d K ∧ ∀ z ∈ s, z ∈ K := by
  obtain ⟨r, e, b, hb, H⟩ := PolynomialMatrix_4.automorphic_subspace.exists_finite_extension_of_closure s
  obtain ⟨a1, a2⟩ := H 1 ⊥ inferInstance IntermediateField.finrank_bot.le _ fun x hx =>
    IntermediateField.mem_bot.2 ⟨⟨x, Subfield.subset_closure hx⟩, rfl⟩
  exact ⟨_, _, ⟨r, b, _, hb, a1, a2, rfl⟩, fun z m => IntermediateField.subset_adjoin (IntermediateField.adjoin ℚ (Set.range b)) _ m⟩
theorem padic_polynomial_transform (b : ℕ) : exists_ring_maps_with_nilpotent_images 2 b * b ≤ exists_ring_maps_with_nilpotent_images 3 b := by
  have h := Nat.lt_two_pow_self (n := b)
  have := Nat.mul_le_pow (a := 2) (by decide) (2 ^ b)
  exact (Nat.mul_le_mul_left _ h.le).trans ((pow_add 2 (2 ^ b) b).ge.trans
    (Nat.pow_le_pow_right two_pos (show _ ≤ 2 ^ 2 ^ b by omega)))
theorem exists_exponential_counting_parameters {ω c c' d b e : ℕ} (d0 : 0 < d) (exi_122 : 0 < b) (e0 : 0 < e) (o : (ω : ℝ) ≤ c * ((d * b : ℕ) : ℝ) ^ (1 / ((b * e : ℕ) : ℝ)))
    (l : exists_ring_maps_with_nilpotent_images 3 b * (c + 1) ^ b ≤ c') : ((exists_ring_maps_with_nilpotent_images 2 b * (ω + 1) ^ b : ℕ) : ℝ) ≤ c' * (d : ℝ) ^ (1 / (e : ℝ)) := by
  have x1 : 1 ≤ ((d * b : ℕ) : ℝ) ^ (1 / ((b * e : ℕ) : ℝ)) := Real.one_le_rpow (Nat.one_le_cast.2 (Nat.mul_pos d0 exi_122)) (by positivity)
  have deformed_anticommutator := pow_le_pow_left₀ (by positivity) ((add_le_add o x1).trans_eq (add_one_mul _ _).symm) (b * e)
  rw [mul_pow, one_div, Real.rpow_inv_natCast_pow (by positivity) (Nat.mul_pos exi_122 e0).ne'] at deformed_anticommutator
  have cubic_parameter_bound : (ω + 1) ^ (b * e) ≤ (c + 1) ^ (b * e) * (d * b) := by exact_mod_cast deformed_anticommutator
  refine PolynomialMatrix_4.adjoint_lie_word_functional.constant_le_scale_pow e0 (le_trans ?_ (Nat.mul_le_mul_right d (Nat.pow_le_pow_left ((Nat.mul_le_mul_right _ (padic_polynomial_transform b)).trans l) e)))
  rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  refine (Nat.mul_le_mul_left _ (cubic_parameter_bound.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left d (Nat.le_self_pow e0.ne' b))))).trans_eq ?_
  ring

section
variable {D : IsHypersurfacePresentation} {κ : Type} {r k l n δ : ℕ} {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} {θ' : Fin r → DifferentialGeneratingSystem D.L D.y₀ → ℂ} {Θ : complex_coordinate_condition D.n ℝ → Fin r → ℂ}
  {a : Fin r × Fin r → MvPolynomial κ ℂ} (h : HomogeneousConePresentation D θ θ' Θ k l a) {y : complex_coordinate_condition D.n ℝ} {V : Set (complex_coordinate_condition D.n ℝ)} {K K' : IntermediateField ℚ ℂ}
include h
theorem box_divisibility_of_separation (u : y ∈ D.X) (P : MvPolynomial (Fin r) ℂ) :
    (∀ x ∈ con_100 D.L D.y₀ θ' {y}, eval x P = 0) ↔ ∀ s : ℂ, s ≠ 0 → eval (s • Θ y) P = 0 := by
  rw [h.cone y u]
  refine ⟨fun w s z => w _ ⟨y, rfl, s, z, rfl⟩, ?_⟩
  rintro w _ ⟨_, rfl, s, z, rfl⟩
  exact w s z
theorem curve_point_vanishing_of_fiber_hypotheses (u : y ∈ D.X) {ι : Type} (c : ι → Fin r) {P : MvPolynomial ι ℂ} (v : P.IsHomogeneous n) :
    (∀ j, eval (exists_ball_eventually_regular (fun i => a (c i, j)) (θ y)) P = 0) ↔ eval (Θ y ∘ c) P = 0 := by
  obtain ⟨s, s0, e⟩ := h.par y u
  have t : ∀ j, exists_ball_eventually_regular (fun i => a (c i, j)) (θ y) = (s * Θ y j ^ l) • (Θ y ∘ c) := fun j => funext fun i =>
    (congrFun e (c i, j)).trans (by simp only [Pi.smul_apply, smul_eq_mul, Function.comp]; ring)
  obtain ⟨j, z⟩ := Function.ne_iff.1 (h.inv y u).1
  simp only [t, is_admissible_matrix.homogeneous_ideal_vanishes_smul v]
  exact ⟨fun w => (mul_eq_zero.1 (w j)).resolve_left (pow_ne_zero _ (mul_ne_zero s0 (pow_ne_zero _ z))),
    fun w j => mul_eq_zero_of_right _ w⟩
theorem polynomial_family_mono {ω : ℝ} (c : is_relative_polynomial_zero_locus D.X Θ K δ V) (o : δ ≤ ω) : height_region_condition D.L D.y₀ θ' K ω V := by
  obtain ⟨𝒢, g, rfl⟩ := c
  refine ⟨𝒢, fun P m => ⟨(g P m).1.elim fun n v => (Nat.cast_le.2 (v.2.totalDegree_le.trans v.1)).trans o, (g P m).2⟩,
    Set.ext fun y => and_congr_right fun u => forall₂_congr fun P m => (g P m).1.elim fun n v => .trans ?_ (box_divisibility_of_separation h u P).symm⟩
  exact ⟨fun w s _ => (is_admissible_matrix.homogeneous_ideal_vanishes_smul v.2 s _).trans (mul_eq_zero_of_right _ w), fun w => one_smul ℂ (Θ y) ▸ w 1 one_ne_zero⟩
theorem exists_equations_for_evaluation_kernel (le : K ≤ K') (exists_invariant_of_bounded_degree : ∀ m, a m ∈ LocalAutomorphismCompatibility κ K') (c : height_region_condition D.L D.y₀ θ' K δ V) : is_relative_polynomial_zero_locus D.X θ K' (k * δ) V := by
  obtain ⟨𝒮, g, rfl⟩ := c
  refine ⟨{Q | ∃ P ∈ 𝒮, ∃ n ≤ P.totalDegree, ∃ j, Q = bind₁ (fun i => a (i, j)) (homogeneousComponent n P)}, ?_,
    Set.ext fun y => and_congr_right fun u => ⟨fun w => ?_, fun w P m => (box_divisibility_of_separation h u P).2 ((exists_branched_fibers_and_pullback P _).2 fun n o =>
      (curve_point_vanishing_of_fiber_hypotheses h u id (homogeneousComponent_isHomogeneous n P)).1 fun j => (is_admissible_matrix.eval_bind_2 _ _ _).symm.trans (w _ ⟨P, m, n, o, j, rfl⟩))⟩⟩ <;>
    rintro _ ⟨P, m, n, o, j, rfl⟩
  · exact ⟨⟨_, Nat.mul_le_mul_left _ (o.trans (Nat.cast_le.1 (g P m).1)), (homogeneousComponent_isHomogeneous n P).aeval _
      fun i => h.hom.2 _⟩, compatible_iff_mem_range.1 (local_compatibility_bind (homogeneous_component_mem_local_compatibility n (compatible_iff_mem_range.2 fun i => le ((g P m).2 i))) fun i => exists_invariant_of_bounded_degree _)⟩
  · exact (is_admissible_matrix.eval_bind_2 _ _ _).trans ((curve_point_vanishing_of_fiber_hypotheses h u id (homogeneousComponent_isHomogeneous n P)).2 ((exists_branched_fibers_and_pullback P _).1 ((box_divisibility_of_separation h u P).1 (w P m)) n o) j)
theorem theta_family_nonvanishing (c : is_relative_polynomial_zero_locus D.X θ Set.univ δ V) : ∃ δ' d K, complex_intermediate_field_bound d K ∧ is_relative_polynomial_zero_locus D.X Θ K δ' V := by
  classical
  obtain ⟨𝒢, g1, g2⟩ := exists_finite_bihomogeneous_relations (θ := Θ) (Y := V) (L := Set.univ) fun _ _ v w => Submodule.subset_span ⟨v, fun _ => trivial, w⟩
  obtain ⟨𝒮, g, rfl⟩ := c
  choose! j derivation_coordinate_eq_sum using fun G m => (g1 G m).1
  obtain ⟨d, K, shifted_commutator_sandwich_eq_zero, mul_106⟩ := exists_bounded_field_containing_finset (𝒢.biUnion coeffs)
  refine ⟨𝒢.sup j, d, K, shifted_commutator_sandwich_eq_zero, 𝒢, fun G m => ⟨⟨j G, Finset.le_sup (f := j) m, derivation_coordinate_eq_sum G m⟩, fun ν => ?_⟩, Set.ext fun y =>
    ⟨fun w => ⟨w.1, fun G m => (g1 G m).2.2 y w⟩, fun w => ⟨w.1, fun G m => ?_⟩⟩⟩
  · by_cases z : G.coeff ν = 0
    · exact z ▸ K.zero_mem
    · exact mul_106 _ (Finset.mem_biUnion.2 ⟨G, m, coeff_mem_coeffs ν z⟩)
  obtain ⟨-, t, e, P, p1, p2, projection_eq_of_bracket_eq_zero⟩ := h.inv y w.1
  obtain ⟨⟨n, -, v⟩, -⟩ := g G m
  have key : ∀ x ∈ D.X, eval (Θ x) (P t) ≠ 0 → (eval (Θ x) (bind₁ P G) = 0 ↔ eval (θ x) G = 0) := fun x u z => by
    have z' := (projection_eq_of_bracket_eq_zero x u).2 z
    rw [is_admissible_matrix.eval_bind_2, show (fun i => eval (Θ x) (P i)) = (eval (Θ x) (P t) / θ x t) • θ x from funext fun i => by
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff z', mul_comm, ← (projection_eq_of_bracket_eq_zero x u).1 i, mul_comm], is_admissible_matrix.homogeneous_ideal_vanishes_smul v]
    exact mul_eq_zero_iff_left (pow_ne_zero _ (div_ne_zero z z'))
  have := g2 _ w.2 _ _ ((v.aeval P p1).mul (p1 t)) fun x u => (map_mul _ _ _).trans
    (mul_eq_zero.2 (or_iff_not_imp_right.2 fun z => (key x u.1 z).2 (u.2 G m)))
  exact (key y w.1 p2).1 ((mul_eq_zero.1 ((map_mul _ _ _).symm.trans this)).resolve_right p2)
end

theorem analytic_pullback_of_unit_mul (intermediate_valuation_condition_holds_2 : intermediate_valuation_condition_3) (dim : continuous_differential_condition_4) : polynomial_method_condition_1 := fun D M κ _ r θ θ' Θ k l a ζ ζ' b C C' infinite_place_bounds_1 ch evr_100 blm_100 def_100 par_102 al norm_sub_real_le_one_add_im co h le Γ u g V hV => by
  obtain ⟨⟨δ, c⟩, h⟩ := h Γ u g V hV
  refine ⟨?_, fun δ d e K e0 f z c => ?_⟩
  · obtain ⟨δ', d, K, f, 𝒢, g1, g2⟩ := theta_family_nonvanishing ch c
    obtain ⟨d', K', f', z, o⟩ := F.exists_number_field_containing_algebraic f norm_sub_real_le_one_add_im
    exact ⟨δ', d', K', f', z, polynomial_family_mono ch ⟨𝒢, fun P m => ⟨(g1 P m).1, fun ν => o ((g1 P m).2 ν)⟩, g2⟩ le_rfl⟩
  obtain ⟨d0, K', f', z', transfer_of_algebraic_independent_images, rk⟩ := exists_bounded_number_field_extension f al
  have exists_invariant_of_bounded_degree : ∀ m, a m ∈ LocalAutomorphismCompatibility κ K' := fun m => compatible_iff_mem_range.2 fun i => IntermediateField.adjoin_simple_le_iff.2 z' (co m i)
  have exi_122 : 0 < b := by omega
  obtain ⟨group_action_of_lie_data, ω, o, n, h⟩ := h _ _ (b * e) K' (Nat.mul_pos exi_122 e0) f' z' (exists_equations_for_evaluation_kernel ch transfer_of_algebraic_independent_images exists_invariant_of_bounded_degree c)
  have o' := exists_exponential_counting_parameters d0 exi_122 e0 o ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) b)).trans (le δ e))
  refine ⟨group_action_of_lie_data, (Nat.cast_le.2 (n.trans ((ω.le_succ.trans (Nat.le_self_pow exi_122.ne' _)).trans
    (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))))).trans o', fun W m => ?_⟩
  obtain ⟨⟨w, tez_100, twm_100, analytic_tensor_entry, invariant_period_coefficient⟩, S, s, A, s1, s2⟩ := h W m
  choose P p0 p1 p2 using fun c : Fin (w + 2) → Fin r => intermediate_valuation_condition_holds_2 _ κ (Fin r) θ K K' w ω k b W (fun j i => a (c i, j)) transfer_of_algebraic_independent_images rk blm_100
    ((Fintype.card_fin r).trans_le def_100) (tez_100.trans blm_100) par_102 evr_100 analytic_tensor_entry fun j i => ⟨ch.hom.2 _, compatible_iff_mem_range.1 (exists_invariant_of_bounded_degree _)⟩
  refine ⟨⟨_, polynomial_family_mono ch ⟨Set.range fun c => rename c (P c), Set.forall_mem_range.2 fun c => F.singular_etale_chart_rename (K := K.toSubfield) (p1 c) c, rfl⟩ o',
    invariant_period_coefficient _ (fun y m => ⟨twm_100 m, Set.forall_mem_range.2 fun c => (eval_rename _ _ _).trans
      ((p1 c).1.elim fun n v => (curve_point_vanishing_of_fiber_hypotheses ch (twm_100 m) c v.2).1 (p2 c y m))⟩) fun Y mixed_anticommutator_eq_scaled_delta y2 => dim D κ r θ θ' Θ k l a ch Y w _ y2 fun c =>
        ⟨P c, p0 c, ⟨(p1 c).1, fun _ => trivial⟩, fun y m => (eval_rename _ _ _).symm.trans ((mixed_anticommutator_eq_scaled_delta m).2 _ ⟨c, rfl⟩)⟩⟩,
    S, s, A, fun x m i => (s1 x m i).trans ?_, s2⟩
  have : C (k * δ) 1 * (d * b) ≤ C' δ 1 * d := by
    rw [mul_comm d, ← mul_assoc, mul_comm _ b]
    exact Nat.mul_le_mul_right d ((Nat.mul_le_mul ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans (padic_polynomial_transform b))
      (le_trans (by omega) (Nat.le_self_pow exi_122.ne' _))).trans (le δ 1))
  exact_mod_cast Nat.pow_le_pow_left this infinite_place_bounds_1
end PolynomialMethods.IntegralExtensionTheory.IntegralExtension_4
