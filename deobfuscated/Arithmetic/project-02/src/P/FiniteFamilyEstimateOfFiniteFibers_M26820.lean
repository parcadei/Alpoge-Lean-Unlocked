import P.ThetaEqBaseMulEval_M52262
import P.ThetaEqBaseMulEval_M74856
import P.IsMeromorphicUnitAtCusp_M10354

namespace w_arith.SmoothCurve_1.SublatticeShiftAndTailConditions
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential Height witt_homogeneous_certificate SchemeFamilyOverRationals
open SmoothCurve_1.CyclicInvariantDivisor

def mordell_local_condition (Φ : SchemeFamilyOverRationals) (U : Φ.X.Opens) (S : Φ.K → Set Φ.K) (m : ℕ) : Prop := ∀ N : ℕ+, ∃ (M : ℕ) (N' : ℕ+),
  ∀ (E : Type) [Field E] [NumberField E] (φ : Φ.DifferentialMatrixModel E) (τ κ : φ.C.field), φ.IsForm_1 (κ • D E _ τ) →
    ∃ Z : Finset (φ.C.field × φ.C.field), Z.card ≤ M ∧ (∀ z ∈ Z, bounded_pair_condition_1 E τ M z) ∧ ∀ β (η : Φ.K) η', InvariantBoundaryPotential β →
      local_value_condition φ.q (β N) U (S η) → has_rational_function_value φ.q (η / Φ.c (combine_projector_height_bounds φ.q) ^ m) η' →
        ∃ z ∈ Z, η' * κ ^ m * (z.1 / z.2) ^ m ∈ β (N * N')

theorem finite_family_estimate_of_finite_fibers {Φ : SchemeFamilyOverRationals} {U : Φ.X.Opens} {S : Φ.K → Set Φ.K} {V : Φ.T.Opens} {g : Set Γ(Φ.T, V)}
    {m : ℕ} (fin : g.Finite) (h : section_family_bound Φ U S g m) : mordell_local_condition Φ U S m := by
  classical
  intro N
  obtain ⟨M, N', hM⟩ := h N
  refine ⟨M, N', fun E _ _ φ τ κ hκ => ?_⟩
  have hfin : (⋃ a ∈ g, {γ | section_has_value φ.t a γ}).Finite := fin.biUnion fun a _ =>
    Set.Subsingleton.finite fun γ ⟨_, h₁⟩ γ' ⟨_, h₂⟩ => h₁.symm.trans h₂
  obtain ⟨H, hH⟩ := (hfin.image logHeight₁).bddAbove
  obtain ⟨Z, h1, h2, h3⟩ := hM E φ τ κ (max 0 H) (le_max_left _ _) hκ fun a ha γ hγ =>
    (hH ⟨γ, Set.mem_biUnion ha hγ, rfl⟩).trans (le_max_right _ _)
  refine ⟨Z.image fun z => (z.1, z.2.1), Finset.card_image_le.trans h1, fun z hz => ?_, fun β η η' hβ hb hη => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
    exact ⟨(h2 w hw).1, (h2 w hw).2.1, (h2 w hw).2.2.1⟩
  · obtain ⟨z, hz, hf⟩ := h3 β η η' hβ hb hη
    exact ⟨_, Finset.mem_image_of_mem _ hz, hf.elim (·.2.1) (·.2.1)⟩

open GaloisLevelCompatibility in
theorem singleton_ratio_family_estimate (hK : WittHomogeneityHypotheses) (Φ : SchemeFamilyOverRationals) (P : Φ.CompatibleCoordinateModel) (U : Φ.X.Opens) (a : P.B) (m : ℕ) (h_le_5373 : U ≤ P.U)
    (hu : ∀ z ∈ U, is_unit_at z (P.ι (P.δ a))) :
    mordell_local_condition Φ U (fun η => {η * P.ι a ^ m / (P.e * P.ι (P.δ a)) ^ m}) m := by
  intro N
  obtain ⟨d, hd⟩ := hK.witt_absolute_value_bound _ _ P.δ P.delta_condition a
  refine ⟨d + 1, N, fun E _ _ φ τ κ complex_function_pairing => ?_⟩
  by_cases hU : combine_projector_height_bounds φ.q ∈ U
  swap
  · exact ⟨∅, by simp, by simp, fun β η η' _ hb _ => absurd hb.1 hU⟩
  obtain ⟨t, ρ, hres⟩ := (hK.algebra_condition_3 Φ E φ P.toFinitePadicDifferentialData).1 (h_le_5373 hU)
  obtain ⟨hgen, -⟩ := (hK.algebra_condition_3 Φ E φ P.toFinitePadicDifferentialData).2 t ρ hres
  have hV := hK.dedekind_integrality
  have h_loc_5603 := P.unit _ (h_le_5373 hU)
  obtain ⟨he, hc⟩ := div_ne_zero_iff.1 h_loc_5603.1
  obtain ⟨ε, hε⟩ := exists_value_of_mem_local_ring h_loc_5603.2.1
  have hε0 := (value_ne_zero_iff_is_unit_at hV hε).2 h_loc_5603
  have hδ := (value_ne_zero_iff_is_unit_at hV (hres.2.2 (P.δ a))).2 (hu _ hU)
  have hκ : κ ≠ 0 := fun h => complex_function_pairing.1 (by rw [h, zero_smul])
  have com_102 := theta_eq_base_mul_eval (hres.2.2 (P.δ a)) hε
  refine ⟨{(ρ a, ρ (P.δ a) * ε * κ)}, by simp, fun z hz => ?_,
    fun β η η' hβ hb hη => ⟨_, Finset.mem_singleton_self _, ?_⟩⟩
  · obtain rfl := Finset.mem_singleton.1 hz
    refine ⟨?_, mul_ne_zero (mul_ne_zero hδ hε0) hκ, (hd E _ t ρ hgen hδ).2.trans d.le_succ⟩
    refine (complex_function_pairing.2 _ _ _ _ ?_ (hres.2.2 a) com_102).trans (smul_smul _ _ _)
    rw [ApproximateInvariantBounds, mul_assoc, div_mul_cancel₀ _ hc]
    exact P.slope a
  · obtain ⟨w, hw1, exists_norm_reduction⟩ := hb.2 _ rfl
    have h1 : w * (ρ (P.δ a) * ε) ^ m = η' * ρ a ^ m := by
      refine value_unique hV (theta_eq_base_mul_eval exists_norm_reduction (theta_evaluation_formula com_102 _)) ?_
      convert theta_eq_base_mul_eval hη (theta_evaluation_formula (hres.2.2 a) m) using 1
      have := (hu _ hU).1
      rw [mul_pow, mul_pow, div_pow]
      field_simp
    have h2 : η' * κ ^ m * (ρ a / (ρ (P.δ a) * ε * κ)) ^ m = w := by
      rw [div_pow, mul_pow _ κ, ← mul_div_assoc,
        div_eq_iff (mul_ne_zero (pow_ne_zero _ (mul_ne_zero hδ hε0)) (pow_ne_zero _ hκ))]
      linear_combination (-κ ^ m) * h1
    dsimp only
    rw [h2]
    exact hβ.mono _ _ hw1

theorem exists_finite_local_ratio_sets (b : WittHomogeneityHypotheses) (R : global_valuation_bound) (p : arithmetic_valuation_condition_3) (Φ : EtaleMarkedSchemeFamily) :
    ∃ (ν : ℕ) (U : Fin ν → Φ.X.Opens), ⨆ j, U j = ⊤ ∧ ∀ j, IsAffineOpen (U j) ∧ ∀ m, ∃ S,
      mordell_local_condition Φ.toSchemeFamilyOverRationals (U j) S m ∧
        ∀ η, (S η).Finite ∧ ∀ z ∈ U j, η / Φ.log_abs_eq_neg_weight_mul_ord z ^ m ∈ localRing_1 z → S η ⊆ localRing_1 z := by
  obtain ⟨ν, U, P, a, hU, h⟩ := R Φ
  refine ⟨ν, U, hU, fun j => ⟨(h j).1, fun m => ?_⟩⟩
  obtain ⟨-, le, u, c⟩ := h j
  have r : ∀ z ∈ U j, ∀ s, (P j).ι s ∈ localRing_1 z := fun z hz s => ((b.witt_integrality Φ.X).2.2 _ (P j).mem s z (le hz)).1
  have key : ∀ η, ∀ z ∈ U j, η / Φ.log_abs_eq_neg_weight_mul_ord z ^ m ∈ localRing_1 z →
      η * (P j).ι (a j) ^ m / (P j).e ^ m ∈ localRing_1 z := fun η z hz H => by
    have v := (P j).unit z (le hz)
    obtain ⟨e0, c0⟩ := div_ne_zero_iff.1 v.1
    have pair_eq_code_of_equality := (div_ne_zero_iff.1 (u z hz).1).2
    convert mul_mem (mul_mem H (pow_mem v.2.2 m)) (pow_mem (u z hz).2.1 m) using 1
    rw [EtaleMarkedSchemeFamily.log_abs_eq_neg_weight_mul_ord, inv_div, div_pow, div_pow, div_pow]
    field_simp
  rcases c with c | c
  · refine ⟨_, finite_family_estimate_of_finite_fibers (P j).finite (p _ (P j) (U j) _ le), fun η =>
      ⟨((((Set.finite_range _).union (Set.finite_range _)).union
        ((P j).finite.image2 _ Set.finite_univ)).image _).insert _, fun z hz H => ?_⟩⟩
    rintro _ (rfl | ⟨s, -, rfl⟩)
    · have := mul_mem (key η z hz H) (pow_mem (c z hz).2.2 m)
      rwa [inv_pow, ← div_eq_mul_inv, div_right_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ (c z hz).1)] at this
    · exact r z hz s
  · refine ⟨_, singleton_ratio_family_estimate b _ (P j) (U j) (a j) _ le c, fun η => ⟨Set.toFinite _, fun z hz H => ?_⟩⟩
    rintro _ rfl
    have := mul_mem (key η z hz H) (pow_mem (c z hz).2.2 m)
    rwa [inv_pow, ← div_eq_mul_inv, div_div, ← mul_pow] at this

open CoreHypotheses in
theorem field_condition_of_global_valuation_bound : WittHomogeneityHypotheses → marked_family_local_unit_locus → global_valuation_bound → arithmetic_valuation_condition_3 → curve_uniformity_condition := by
  classical
  intro hK hE hR hP Φ ν ν' s r k ha hs
  obtain ⟨cf, cl, hf⟩ := hE Φ
  choose O j hO hj hreg using hK.witt_valuation_condition Φ.X ν ν' Φ.log_abs_eq_neg_weight_mul_ord s r k cl hs
  have : CompactSpace Φ.X := QuasiCompact.compactSpace_of_compactSpace (Φ.π ≫ Φ.b)
  obtain ⟨m, hm, μ, W, V, η, hW, hη⟩ := hK.weighted_polynomial_bound_3 Φ.X Φ.T Φ.π Φ.log_abs_eq_neg_weight_mul_ord O cl (fun y => by
    obtain ⟨m, hm, V, s, h1, h2, h3⟩ := ha ⊤ y trivial
    exact ⟨m, hm, V, s, h1, fun z hz => (h3 z hz).1, h2⟩) hO
  choose y hy using fun i => (hη i).1
  obtain ⟨μ', U, hU, hcell⟩ := exists_finite_local_ratio_sets hK hR hP Φ
  choose S hS hS' using fun j => (hcell j).2 m
  have hunit : ∀ i, ∀ z ∈ W i, is_unit_at z (η i / Φ.log_abs_eq_neg_weight_mul_ord z ^ m) := fun i => (hη i).2.2.2.2
  have h_mem_816 : ∀ i z, Φ.π z ∈ V i → η i / Φ.log_abs_eq_neg_weight_mul_ord z ^ m ∈ localRing_1 z := fun i => (hη i).2.2.2.1
  obtain ⟨N₁, hN⟩ := hK.witt_field_condition_2 Φ.toSchemeFamilyOverRationals _ _ W V U
    (fun i => Set.range fun i' => s i' ^ m / (r (j (y i)) ^ m * η i ^ k))
    (fun i j => S j (η i)) hW hU
    (fun i => ⟨(hη i).2.1, (hη i).2.2.1, Set.finite_range _, by
      rintro _ ⟨i', rfl⟩ z hz
      exact hreg _ z (hy i hz) m _ i' (hunit i z hz)⟩)
    fun i j => ⟨(hcell j).1, (hS' j _).1, fun f hf z hz => (hS' j _).2 z hz.1 (h_mem_816 i z hz.2) hf⟩
  choose M N' hM using fun j => hS j N₁
  refine ⟨m, hm, ∑ j, M j, N₁ * ∏ j, N' j, fun E _ _ φ x a b h2 ha hb => ?_⟩
  have ht : (x.1 ≫ φ.i) ≫ Φ.π = φ.t := by
    rw [Category.assoc, φ.isPullback.w, ← Category.assoc, x.2, Category.id_comp]
  have hq : φ.q ≫ Φ.π = spec (algebraMap E φ.C.field) ≫ (x.1 ≫ φ.i) ≫ Φ.π := by
    rw [ht, Category.assoc, φ.isPullback.w, ← Category.assoc, (hK.witt_field_condition E φ.C).1]
  have hw : combine_projector_height_bounds (x.1 ≫ φ.i) = φ.i x.exists_balanced_affine_rescaling := Scheme.Hom.comp_apply _ _ _
  have hπ : ∀ z, Φ.π (φ.i z) = combine_projector_height_bounds φ.t := fun z => by
    rw [← Scheme.Hom.comp_apply, φ.isPullback.w, Scheme.Hom.comp_apply]
    exact congrArg _ ((inferInstance : Subsingleton (PrimeSpectrum E)).elim _ _)
  have hgen : φ.i (genericPoint φ.C.X) ∉ Set.range Φ.z := fun h => h2
    (((genericPoint_specializes x.exists_balanced_affine_rescaling).map φ.i.continuous).mem_closed Φ.z.isClosedEmbedding.isClosed_range h)
  obtain ⟨τ, κ, l, hτ, hl, hκ, h_loc_2874⟩ := hK.witt_number_field_condition _ E φ x
  obtain ⟨l₀, hl₀, local_valuation_transfer_of_variable_family⟩ := hK.witt_base_field_condition Φ.X ν ν' Φ.log_abs_eq_neg_weight_mul_ord s r k cl hs E _ a b m ha hb
  choose Z int_109 hZ' h_loc_14667 using fun j => hM j E φ τ κ hκ
  have hfw : is_unit_at (combine_projector_height_bounds (x.1 ≫ φ.i)) (Φ.f (combine_projector_height_bounds (x.1 ≫ φ.i))) := (hf _).2.2 (by rwa [hw])
  obtain ⟨ε, hε, hε'⟩ := exists_nonzero_value_of_unit (f := (Φ.f (combine_projector_height_bounds (x.1 ≫ φ.i)))⁻¹) hK.dedekind_integrality
    ⟨inv_ne_zero hfw.1, hfw.2.2, by rw [inv_inv]; exact hfw.2.1⟩
  have key : ∀ i : {i // combine_projector_height_bounds (x.1 ≫ φ.i) ∈ W i}, ∃ η' A,
      has_rational_function_value φ.q (η i / Φ.c (combine_projector_height_bounds φ.q) ^ m) η' ∧
      has_rational_function_value (x.1 ≫ φ.i) (η i / Φ.log_abs_eq_neg_weight_mul_ord (combine_projector_height_bounds (x.1 ≫ φ.i)) ^ m) A ∧
      Wei_100 x (φ.i ⁻¹' Set.range Φ.z) m τ (η' * κ ^ m) (A * ε ^ m * l ^ m) := fun ⟨i, hi⟩ => by
    have hr : ∀ z ∉ φ.i ⁻¹' Set.range Φ.z, η i / Φ.c (φ.i z) ^ m ∈ localRing_1 (φ.i z) := fun z hz => by
      have hu := (hf (φ.i z)).2.2 hz
      have wed_100 : Φ.π (φ.i z) ∈ V i := by
        rw [hπ, ← hπ x.exists_balanced_affine_rescaling, ← hw]
        exact (hη i).2.1 hi
      convert mul_mem (h_mem_816 i _ wed_100) (pow_mem hu.2.2 m) using 1
      have := hu.1
      have := (hK.witt_homogeneity_condition Φ.toSchemeFamilyOverRationals (φ.i z)).1
      rw [EtaleMarkedSchemeFamily.log_abs_eq_neg_weight_mul_ord, div_pow, inv_pow]
      field_simp
    obtain ⟨η', complex_coordinates⟩ := exists_value_of_mem_local_ring (p := φ.q) (f := η i / Φ.c (combine_projector_height_bounds φ.q) ^ m) (by
      rw [show combine_projector_height_bounds φ.q = _ from (hK.log_data _ _ φ.i).1]
      exact hr _ hgen)
    obtain ⟨A, h_ne_zero_861, hA⟩ := exists_nonzero_value_of_unit hK.dedekind_integrality (hunit i _ hi)
    refine ⟨η', A, complex_coordinates, hA, h_loc_2874 _ m _ _ _ hr complex_coordinates ?_ (mul_ne_zero h_ne_zero_861 (pow_ne_zero _ hε))⟩
    convert theta_eq_base_mul_eval hA (theta_evaluation_formula hε' m) using 1
    have := hfw.1
    have := (hK.witt_homogeneity_condition Φ.toSchemeFamilyOverRationals (combine_projector_height_bounds (x.1 ≫ φ.i))).1
    rw [EtaleMarkedSchemeFamily.log_abs_eq_neg_weight_mul_ord, div_pow, inv_pow]
    field_simp
  choose η' A complex_coordinates hA hY using key
  refine ⟨τ, l₀ * (ε ^ m * l ^ m) ^ k, Set.range fun i => (η' i * κ ^ m, A i * ε ^ m * l ^ m),
    Finset.univ.biUnion Z, hτ,
    mul_ne_zero hl₀ (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hε) (pow_ne_zero _ hl))), Set.finite_range _, ?_,
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => int_109 j), fun z hz => ?_, fun β hβ => ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact hY i
  · obtain ⟨j, -, hz⟩ := Finset.mem_biUnion.1 hz
    obtain ⟨t1, t2, matrix_submodule_bound_combined⟩ := hZ' j z hz
    exact ⟨t1, t2, matrix_submodule_bound_combined.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))⟩
  · obtain ⟨i, ⟨hi, hb⟩, hb'⟩ := hN E (x.1 ≫ φ.i) β hβ
    refine ⟨_, ⟨⟨i, hi⟩, rfl⟩, ⟨j (y i), fun i' => ?_⟩, fun β' hβ' is_unit_of_matrix_base_change => ?_⟩
    · obtain ⟨G, hG, hG'⟩ := hb _ ⟨i', rfl⟩
      have := local_valuation_transfer_of_variable_family _ _ _ _ i' (j (y i)) (by
        rw [mul_assoc, div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ (hj _))
          (pow_ne_zero _ (div_ne_zero_iff.1 (hunit i _ hi).1).1))]) hG' (hA ⟨i, hi⟩)
      refine ⟨G, hβ.mono _ _ hG, ?_⟩
      dsimp only
      rw [mul_assoc (A _), mul_pow (A _), mul_right_comm, this, mul_assoc]
    · obtain ⟨j', hj'⟩ := hb' _ _ φ.q β' hβ' is_unit_of_matrix_base_change hq
      obtain ⟨z, hz, hz'⟩ := h_loc_14667 j' β' _ _ hβ' hj' (complex_coordinates ⟨i, hi⟩)
      refine ⟨z, Finset.mem_biUnion.2 ⟨j', Finset.mem_univ _, hz⟩, ?_⟩
      rw [← Finset.mul_prod_erase _ N' (Finset.mem_univ j'), ← mul_assoc]
      exact hβ'.mono _ _ hz'

end w_arith.SmoothCurve_1.SublatticeShiftAndTailConditions
