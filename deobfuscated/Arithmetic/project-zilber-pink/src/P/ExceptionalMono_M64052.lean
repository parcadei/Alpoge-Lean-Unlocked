import Mathlib
import P.ValueDirectSumGeLogCard_M06560
import P.NumberFieldValuationConditionHolds_M35202
import P.PolynomialRelationOfIndependentSubfami_M57252
import P.ExistsBoundedStabilizerLift_M83854
import P.ConeConditionOfPrimeWindows_M71663

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_2.G

open EllipticFunctionArithmetic AnalyticFieldExtensions_1 ContinuousDifferentiability_1 MvPolynomial
open AnalyticFieldExtensions_1.Z (complex_tuple_rank_condition ValuativeRankOneBounds complexify_polynomials)
open differentiable_map_condition_3 (total_degree_aeval_le_sq)

theorem countable_and_degree_pos {D : ℕ} {K : IntermediateField ℚ ℂ} (h : complex_intermediate_field_bound D K) : Countable K ∧ 1 ≤ D := by
  obtain ⟨r, t, K₀, -, hf, hD, rfl⟩ := h
  have : Countable (EllipticFunctionArithmetic.C.NoetherianSetSystem t) := R.implicit_function_of_invertible_derivative (Set.countable_range t)
  have h1 : Countable K₀ := (Module.finBasis (EllipticFunctionArithmetic.C.NoetherianSetSystem t) K₀).equivFun.injective.countable
  exact ⟨h1, le_trans Module.finrank_pos hD⟩

theorem exceptional_mono_2 {m n : ℕ} (h : m ≤ n) : ex m ≤ ex n := matrix_diff_mono 3 (by omega)
theorem one_le_ex (n : ℕ) : 1 ≤ ex n := le_trans (by omega) (term_le_fibre_bound 3 (n + 8))
theorem ex_pow_eq_imaginary_unit {m n a b : ℕ} (h : m ≤ n) (h' : a ≤ b) : ex m ^ a ≤ ex n ^ b :=
  (Nat.pow_le_pow_left (exceptional_mono_2 h) _).trans (Nat.pow_le_pow_right (one_le_ex n) h')

variable {A B D n δ v : ℕ} {ν : ℕ → ℕ}

theorem even_power_bound (h : CubicSplittingHeightData A B ν n) {a b : ℕ} (hab : a ≤ b) :
    (4 * A * D * ν a) ^ (2 * exists_integral_lift_of_integer B) ≤ (4 * A * D * ν b) ^ (2 * exists_integral_lift_of_integer B) :=
  Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (h.mono hab)) _

theorem index_le_power_of_height_data (h : CubicSplittingHeightData A B ν n) (hD : 1 ≤ D) (a : ℕ) : a ≤ (4 * A * D * ν a) ^ (2 * exists_integral_lift_of_integer B) := by
  have h1 : 2 * exists_integral_lift_of_integer B ≠ 0 := by unfold exists_integral_lift_of_integer; positivity
  have h2 : 0 < 4 * A * D := Nat.mul_pos (Nat.mul_pos (by norm_num) h.one) hD
  exact ((h.le a).trans (Nat.le_mul_of_pos_left _ h2)).trans (Nat.le_self_pow h1 _)

theorem cubic_splitting_height_mono (h : CubicSplittingHeightData A B ν n) {m : ℕ} (hm : m ≤ n) : CubicSplittingHeightData A B ν m :=
  ⟨h.one, h.abc, h.mono, h.le, fun k hk => h.exists_uniform_valuation_bound_of_is_algebraic k (hk.trans hm)⟩

theorem period_presentation_reindex_mono {m X Y : ℕ} {e : Fin m → Fin n} (he : Function.Injective e) {x : Fin n → ℂ} (h : ComplexPeriodPresentation X (x ∘ e))
    (hX : X ≤ Y) : ComplexPeriodPresentation Y x := by
  obtain ⟨i, k, N, hN, h1, h2⟩ := h
  exact ⟨e i, e k, N, hN.trans hX, h1, fun h' => h2 (he h')⟩

theorem degree_le_of_box_approximation {K : IntermediateField ℚ ℂ} {y : Fin n → ℂ} (h : RationalBoxApproximation K δ v y) : total_degree_aeval_le_sq K y ≤ v := by
  by_contra hc
  obtain ⟨I, hI, hi, -⟩ := R.exists_integer_basis_of_coeff_bound (k := K) y
  obtain ⟨S, hS, hc⟩ := Finset.exists_subset_card_eq (s := I) (n := v + 1) (by omega)
  obtain ⟨G, g1, -, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial⟩ := h S hc
  exact g1 (R.eq_zero_of_independent_aeval hi (fun i h => hS (lift_compatibility_of_intertwining i h)) level_subgroup_of_matrix_and_polynomial)

theorem complex_polynomial_relation_transfer (phi : even_theta_relations_compatibility) {K : IntermediateField ℚ ℂ} {ξ x : Fin n → ℂ}
    (h : ∀ G : MvPolynomial (Fin n) K, aeval ξ G = 0 → aeval x G = 0) {N : ℕ} {i a : Fin n}
    (hN : complex_polynomial_relation N (ξ i) (ξ a)) : complex_polynomial_relation N (x i) (x a) := by
  have h1 : 1 ≤ N := by
    obtain ⟨τ, τ', e, -⟩ := hN
    refine Nat.pos_of_ne_zero fun h0 => τ'.ne_zero ?_
    rw [e, h0, Nat.cast_zero, zero_mul]
  obtain ⟨Φ, -, hΦ⟩ := phi N h1
  have e : ∀ y : Fin n → ℂ, aeval y (rename ![i, a] (map (algebraMap ℚ K) Φ)) = aeval ![y i, y a] Φ := fun y => by
    rw [aeval_rename, aeval_map_algebraMap, show y ∘ ![i, a] = ![y i, y a] from funext fun j => by fin_cases j <;> rfl]
  exact (hΦ _ _).1 ((e x).symm.trans (h _ ((e ξ).trans ((hΦ _ _).2 hN))))

theorem exists_extension_containing_independent_family {K : IntermediateField ℚ ℂ} (h : complex_intermediate_field_bound D K) {ι : Type} [Fintype ι] {u : ι → ℂ}
    (hu : AlgebraicIndependent K u) : ∃ K', complex_intermediate_field_bound D K' ∧ K ≤ K' ∧ ∀ i, u i ∈ K' := by
  obtain ⟨r, t, K₀, ht, hf, hD, rfl⟩ := h
  let e := Fintype.equivFin (ι ⊕ Fin r)
  have h1 : AlgebraicIndependent ℚ (Sum.elim u t) := ht.sumElim_of_tower (S := K₀.restrictScalars ℚ) (by
    rintro _ ⟨j, rfl⟩
    exact ⟨⟨t j, K₀.algebraMap_mem ⟨t j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩⟩, rfl⟩) hu
  have hm : ∀ s, Sum.elim u t s ∈ EllipticFunctionArithmetic.C.NoetherianSetSystem (Sum.elim u t ∘ e.symm) := fun s =>
    IntermediateField.subset_adjoin _ _ ⟨e s, by simp⟩
  obtain ⟨K0, a, b, c⟩ := IntegralGenerator.exists_extrema_of_bounded_zpow (F := EllipticFunctionArithmetic.C.NoetherianSetSystem t) (E := EllipticFunctionArithmetic.C.NoetherianSetSystem (Sum.elim u t ∘ e.symm))
    (IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨j, rfl⟩; exact hm (.inr j))) K₀
  exact ⟨K0.restrictScalars ℚ, ⟨_, _, K0, h1.comp _ e.symm.injective, a, b.trans hD, rfl⟩, c,
    fun i => K0.algebraMap_mem ⟨_, hm (.inl i)⟩⟩

theorem rational_box_approximation_base_change {K K' : IntermediateField ℚ ℂ} (hK : K ≤ K') {x : Fin n → ℂ} {I : Finset (Fin n)}
    (hI : AlgebraicIndependent K fun i : I => x i) (hm : ∀ i : I, x i ∈ K') (h : RationalBoxApproximation K δ (v + I.card) x) (hδ : 1 ≤ δ) :
    RationalBoxApproximation K' δ v x := by
  intro S hS
  by_cases hd : Disjoint S I
  swap
  · obtain ⟨i, h1, h2⟩ := Finset.not_disjoint_iff.1 hd
    refine ⟨X i - C ⟨x i, hm ⟨i, h2⟩⟩, fun h0 => ?_, (totalDegree_sub_C_le _ _).trans ((totalDegree_X i).le.trans hδ),
      fun j hj => ?_, by simp⟩
    · have := congrArg (aeval (fun _ => x i + 1) : MvPolynomial (Fin n) K' →ₐ[K'] ℂ) h0
      simp at this
    · have := vars_sub_subset _ hj
      simp only [vars_X, vars_C, Finset.union_empty, Finset.mem_singleton] at this
      exact this ▸ h1
  obtain ⟨G, g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial⟩ := h (S ∪ I) (by rw [Finset.card_union_of_disjoint hd]; omega)
  letI : Algebra K K' := (IntermediateField.inclusion hK).toAlgebra
  haveI : IsScalarTower K K' ℂ := .of_algebraMap_eq fun _ => rfl
  have h1 : AlgebraicIndependent K fun i : I => (⟨x i, hm i⟩ : K') :=
    AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom K K' ℂ) hI
  let g : Fin n → Fin n ⊕ I := fun i => if h : i ∈ I then .inr ⟨i, h⟩ else .inl i
  have hg : Function.Injective g := Function.LeftInverse.injective (g := Sum.elim id Subtype.val) fun i => by
    simp only [g]; split_ifs <;> rfl
  have h2 := (h1.sumElim_comp (algebraicIndependent_X (Fin n) K')).comp g hg
  generalize hf : Sum.elim X (algebraMap K' (MvPolynomial (Fin n) K') ∘ fun i : I => (⟨x i, hm i⟩ : K')) ∘ g = f at h2
  have f1 : ∀ i (h : i ∈ I), f i = C ⟨x i, hm ⟨i, h⟩⟩ := fun i h => by rw [← hf]; simp [g, h]
  have f2 : ∀ i, i ∉ I → f i = X i := fun i h => by rw [← hf]; simp [g, h]
  have e : bind₁ f (map (algebraMap K K') G) = aeval f G := by rw [← aeval_eq_bind₁, aeval_map_algebraMap]
  refine ⟨aeval f G, fun h0 => g1 (h2.eq_zero_of_aeval_eq_zero G h0), ?_, fun j hj => ?_, ?_⟩
  · refine (mem_restrictTotalDegree _ _ _).1 (R.eval_mem_graded_filtration (fun e => (restrictTotalDegree (Fin n) K' e).restrictScalars K)
      ((mem_restrictTotalDegree _ _ _).2 totalDegree_one.le)
      ((mem_restrictTotalDegree _ _ _).2 (totalDegree_one.le.trans zero_le_one))
      (fun a b p q hp hq => (mem_restrictTotalDegree _ _ _).2 ((totalDegree_mul p q).trans
        (add_le_add ((mem_restrictTotalDegree _ _ _).1 hp) ((mem_restrictTotalDegree _ _ _).1 hq))))
      f (fun i => (mem_restrictTotalDegree _ _ _).2 ?_) g2)
    by_cases hi : i ∈ I
    · rw [f1 i hi, totalDegree_C]; exact zero_le_one
    · rw [f2 i hi, totalDegree_X]
  · rw [← e] at hj
    obtain ⟨i, hi, hj⟩ := mem_vars_bind₁ _ _ hj
    by_cases hi' : i ∈ I
    · rw [f1 i hi', vars_C] at hj; simp at hj
    · rw [f2 i hi', vars_X, Finset.mem_singleton] at hj
      exact hj ▸ (Finset.mem_union.1 (lift_compatibility_of_intertwining i (vars_map _ _ hi))).resolve_right hi'
  · rw [← e, aeval_bind₁, aeval_map_algebraMap, ← level_subgroup_of_matrix_and_polynomial]
    congr 2
    funext i
    by_cases hi : i ∈ I
    · rw [f1 i hi, aeval_C]; rfl
    · rw [f2 i hi, aeval_X]

end AnalyticFieldExtensions_2.G

namespace AnalyticFieldExtensions_2

open EllipticFunctionArithmetic AnalyticFieldExtensions_1 ContinuousDifferentiability_1 MvPolynomial G AnalyticFieldExtensions_1.Z.GeometricAuxiliaryHypotheses
open AnalyticFieldExtensions_1.Z (complex_tuple_rank_condition ValuativeRankOneBounds complexify_polynomials)
open differentiable_map_condition_3 (total_degree_aeval_le_sq)

theorem core_false_of_core_true : Core True → Core False := by
  intro h A B ν n δ D r v K x hy hK hδ _ hs hr hlt
  obtain ⟨I, hc, hI, ha⟩ := R.exists_integer_basis_of_coeff_bound (k := K) x
  obtain ⟨K', h1, h2, h3⟩ := exists_extension_containing_independent_family hK hI
  obtain ⟨w, rfl⟩ : ∃ w, v = w + I.card := ⟨v - I.card, by have := degree_le_of_box_approximation hs; omega⟩
  refine h A B ν n δ D r w K' x hy h1 hδ (fun _ i => is_algebraic_paired_locus _ K' (fun z hz => ?_) (ha i))
    (rational_box_approximation_base_change h2 hI h3 hs (by omega)) hr (by omega)
  exact (IntermediateField.adjoin_le_iff (T := IntermediateField.extendScalars h2)).2
    (by rintro _ ⟨j, rfl⟩; exact h3 j) hz

theorem dedekind_arithmetic_of_core : Core False → finite_witnesses_for_derivation_defect_drop := by
  intro h A B ν n δ D K p q hy hK hδ hp hq hpq hd hlt
  have h_loc_24248 := AnalyticFieldExtensions_1.Z.AnalyticExtensions.analytic_field_extension_bound
  have h_loc_1144 := AnalyticFieldExtensions_1.Z.AnalyticExtensions.analytic_descent
  obtain ⟨T', hT⟩ := exists_ideal_lift_data p
  obtain ⟨x, hx, hr, hg⟩ := h_loc_24248 n q hq K (countable_and_degree_pos hK).1
  obtain ⟨evr_100, blm_100⟩ := h_loc_1144 n q hq x hx hg
  have hxp := zero_locus_antitone_1 hpq hx
  let e : Fin T'.card → Fin n := fun a => T'.equivFin.symm a
  have he : Function.Injective e := Subtype.val_injective.comp T'.equivFin.symm.injective
  have hm : T'.card ≤ n := by simpa using T'.card_le_univ
  have commuting_matrix_polynomial_relation : complex_dimension_condition (complex_zero_locus_of_ideal q) (sInf {r | complex_dimension_condition (complex_zero_locus_of_ideal q) r}) := Nat.sInf_mem (s := {r | complex_dimension_condition (complex_zero_locus_of_ideal q) r}) ⟨n, analytic_extension_of_complex_set _⟩
  have htd : polynomial_ideal_complexity q ≤ total_degree_aeval_le_sq K (exists_bounded_stabilizer_lift T' x) := by
    have := hr.trans (lift_zero_locus_field_condition AnalyticFieldExtensions_1.S.IntermediateFieldPolynomial.intermediate_field_integer_property_2 AnalyticFieldExtensions_1.Z.IntermediateFieldPolynomials_2.analytic_field_extensions_finite_prime_bound hT.1 hxp K)
    rw [← differentiable_map_condition_3.finite_place_chordal_distance_properties.adjoin_range_comparison] at this
    exact_mod_cast this
  have hst : RationalBoxApproximation K δ (polynomial_ideal_complexity p) (exists_bounded_stabilizer_lift T' x) := fun S hS => by
    obtain ⟨G, symmetric_shear_conjugation, g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial⟩ := hd (S.image e) (by rw [Finset.card_image_of_injective _ he, hS])
    obtain ⟨G', rfl⟩ := IntegralGenerator.exists_polynomial_lift_of_coeff_mem K level_subgroup_of_matrix_and_polynomial
    refine (R.anticommutation_image_iff he (y := x)).1 ⟨G', fun h0 => g1 (by rw [h0, map_zero]), ?_,
      fun i hi => lift_compatibility_of_intertwining (by rwa [vars_map_of_injective _ (algebraMap K ℂ).injective]),
      (aeval_map_algebraMap ℂ x G').symm.trans (hxp _ symmetric_shear_conjugation)⟩
    rwa [totalDegree, support_map_of_injective _ (algebraMap K ℂ).injective] at g2
  obtain ⟨i, k, N, hN, hR⟩ := h A B ν _ δ D _ (polynomial_ideal_complexity p) K (exists_bounded_stabilizer_lift T' x) (cubic_splitting_height_mono hy hm) hK hδ False.elim hst
    (lift_preserves_coordinate_condition hT.1 hxp ((blm_100 _).1 commuting_matrix_polynomial_relation)) (by unfold local_derivation_defect at hlt; rw [← hT.2] at hlt; omega)
  exact ⟨e i, e k, N, hN.trans (even_power_bound hy (Nat.pow_le_pow_right (by omega) (ex_pow_eq_imaginary_unit hm (by omega)))), evr_100 N _ _ hR.1,
    fun szp_100 => bounded_correspondence_on_zero_locus h_loc_24248 h_loc_1144 p hp T' hT (e i) (T'.equivFin.symm i).2 (e k) (T'.equivFin.symm k).2 N
      fun y hy => ⟨szp_100 y hy, fun h' => hR.2 (he h')⟩⟩

theorem core_of_theta_compatibility : projective_image_homogenization_principle → aeval_zero_transfer_to_complex_coordinates → tripotent_analytic_subfield_condition → even_theta_relations_compatibility → Core True := by
  intro mul_106 acc wz phi A B ν n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro δ D r v K x hy hK hδ ha hs hr hlt
  classical
  have ha := ha trivial
  have h0 : total_degree_aeval_le_sq K x ≤ 0 := differential_continuity_condition_7.indexed_substitution_condition.degree_le_card_generators x (Empty.elim) fun i => differential_continuity_condition_7.indexed_substitution_condition.mem_generated_field_iff_algebraic.2 ((ha i).tower_top _)
  have e1 : ex n ≤ ex n ^ (n + 1) := Nat.le_self_pow (by omega) _
  have e2 : δ ≤ δ ^ ex n := Nat.le_self_pow (by have := one_le_ex n; omega) _
  have spe_100 : δ ^ ex n ≤ δ ^ ex n ^ (n + 1) := Nat.pow_le_pow_right (by omega) e1
  unfold RationalBoxApproximation CanonicalAnticommutationRelations at hs
  choose! linear_independent_and_pow_smul_mem_span g1 g2 lift_compatibility_of_intertwining level_subgroup_of_matrix_and_polynomial using hs
  let IndependentResidueFamily := (Finset.univ.filter fun S : Finset (Fin n) => S.card = v + 1).image linear_independent_and_pow_smul_mem_span
  rcases mul_106 A B ν n δ D r K x IndependentResidueFamily hy hK hδ ha hr (by omega) (fun G hG => by
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hG
    exact ⟨g2 S (Finset.mem_filter.1 hS).2, level_subgroup_of_matrix_and_polynomial S (Finset.mem_filter.1 hS).2⟩) with
    ht | ⟨σ, T, FilteredCoefficientConditions, a, p, hT, h_loc_20222, hp, hacc, hj⟩
  · exact period_presentation_reindex_mono Function.injective_id ht (even_power_bound hy (e2.trans spe_100))
  obtain ⟨k, x', J, T1, I, hk, pos, hc, hG, commuting_matrix_polynomial_relation⟩ := acc n K IndependentResidueFamily T FilteredCoefficientConditions a p (countable_and_degree_pos hK).1 hp h_loc_20222.2.1
    (fun i hi => (h_loc_20222.2.2.2 i hi).1) hacc
  obtain ⟨ξ, ⟨d1, d2, d3⟩, hl, hw⟩ := wz n δ K k x' J T1 I hk pos hδ
  have sp : ∀ G : MvPolynomial (Fin n) K, aeval ξ G = 0 → aeval x G = 0 := fun G h => by
    have := commuting_matrix_polynomial_relation G (d1 G h)
    rw [hj, ← comp_aeval_apply] at this
    exact (map_eq_zero σ).1 this
  have wed_100 : total_degree_aeval_le_sq K ξ ≤ v := degree_le_of_box_approximation (δ := δ) fun S hS => ⟨linear_independent_and_pow_smul_mem_span S, g1 S hS, g2 S hS, lift_compatibility_of_intertwining S hS,
    d2 _ (g2 S hS) (hG _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hS⟩)))⟩
  by_cases hc' : ∃ i, i ∉ J ∧ ∃ b, i ≠ b ∧ ∃ N, complex_polynomial_relation N (ξ i) (ξ b)
  · obtain ⟨i, hi, b, eva_108, N, hN⟩ := hc'
    exact ⟨i, b, N, ((hl i b N hi hN).trans spe_100).trans (index_le_power_of_height_data hy (countable_and_degree_pos hK).2 _), complex_polynomial_relation_transfer phi sp hN,
      fun h => absurd h eva_108⟩
  have h1 := hw Jᶜ disjoint_compl_left fun i hi b _ eva_108 N hN => hc' ⟨i, Finset.mem_compl.1 hi, b, eva_108, N, hN⟩
  rw [Finset.card_compl, Fintype.card_fin] at h1
  have blo_104 : J.card < n := by
    obtain ⟨i, hi⟩ := pos.ne
    simpa using Finset.card_lt_univ_of_notMem (s := J) fun h => pos.ind.transcendental ⟨i, hi⟩ ((pos.mem i).1 h)
  let e : Fin J.card → Fin n := fun s => J.equivFin.symm s
  have he : Function.Injective e := Subtype.val_injective.comp J.equivFin.symm.injective
  have h_loc_24662 : ∀ s, e s ∈ J := fun s => (J.equivFin.symm s).2
  refine period_presentation_reindex_mono he (ih J.card blo_104 (δ ^ ex n) D ((J \ FilteredCoefficientConditions).image a).card (total_degree_aeval_le_sq K fun i : J => ξ i) K (x ∘ e)
    (cubic_splitting_height_mono hy blo_104.le) hK (hδ.trans e2) (fun _ i => ha _) (fun S hS => ?_) ?_ (by omega)) (even_power_bound hy ?_)
  · rcases d3 (S.image e) with hi | ⟨G, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4⟩
    · have := differential_continuity_condition_7.indexed_substitution_condition.card_independent_le_degree_bound (fun i : J => ξ i) (fun s : S.image e => ⟨s, by
        obtain ⟨s', -, h⟩ := Finset.mem_image.1 s.2
        exact h ▸ h_loc_24662 s'⟩) hi
      rw [Fintype.card_coe, Finset.card_image_of_injective _ he] at this
      omega
    · exact (R.anticommutation_image_iff he).1 ⟨G, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, sp G u4⟩
  · have : Nonempty (Fin J.card) := ⟨⟨0, by omega⟩⟩
    have hc : ∀ b ∈ (J \ FilteredCoefficientConditions).image a, ∃ s : Fin J.card, e s ∉ FilteredCoefficientConditions ∧ a (e s) = b := fun b hb => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hb
      have : e (J.equivFin ⟨i, (Finset.mem_sdiff.1 hi).1⟩) = i := by simp [e]
      exact ⟨_, this.symm ▸ (Finset.mem_sdiff.1 hi).2, congrArg a this⟩
    choose! c c1 c2 using hc
    refine (exists_finite_relation_generators _ _).2 ⟨((J \ FilteredCoefficientConditions).image a).image c, Finset.card_image_le, fun i => ?_⟩
    by_cases hi : e i ∈ FilteredCoefficientConditions
    · exact Or.inl ((h_loc_20222.1 _).1 hi)
    have hb : a (e i) ∈ (J \ FilteredCoefficientConditions).image a := Finset.mem_image_of_mem _ (Finset.mem_sdiff.2 ⟨h_loc_24662 i, hi⟩)
    obtain ⟨exists_symplectic_action_with_shift, n1⟩ := (h_loc_20222.2.2.2 _ (c1 _ hb)).2.2
    obtain ⟨N2, power_growth_estimate_of_le_pow⟩ := (h_loc_20222.2.2.2 _ hi).2.2
    rw [c2 _ hb] at n1
    exact Or.inr ⟨_, Finset.mem_image_of_mem _ hb, polynomial_relation_trans (EllipticFunctionArithmetic.J.polynomial_matrix_holds _ _ _ n1) power_growth_estimate_of_le_pow⟩
  · rw [← pow_mul, pow_succ' (ex n)]
    exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (ex_pow_eq_imaginary_unit blo_104.le blo_104))

end AnalyticFieldExtensions_2
