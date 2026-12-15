import P.IterateDerivationMul_M17359
import P.CorrectedDerivativeMem_M99899
import P.ExistsSumMulOfMemGen_M85553
import P.ExistsFiniteBihomogeneousRelations_M43972

namespace w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle

namespace IntermediateFieldBases

open PowerSeries

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem map_power_series_mem (φ : F →+* PowerSeries F) (g : PowerSeries Ω) :
    PowerSeries.map (algebraMap Ω F) g ∈ exists_finite_bihomogeneous_relations Ω φ :=
  Subring.subset_closure (Or.inl ⟨g, rfl⟩)

theorem image_mem_series_space (φ : F →+* PowerSeries F) (f : F) : φ f ∈ exists_finite_bihomogeneous_relations Ω φ :=
  Subring.subset_closure (Or.inr ⟨f, rfl⟩)

end IntermediateFieldBases

open PowerSeries IntermediateFieldBases

theorem prime_decomposition_condition_holds : prime_decomposition_condition_1 := by
  intro hL h_loc_18205 Ω F _ _ _ _ h_loc_11649 hg d coefficient_linear_map_3 ⟨a, ha, exists_chain_preimage⟩ μ hμ
  have : CharZero Ω := h_loc_11649.field_identity_eq
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap Ω F).injective
  obtain ⟨x, hxt, -⟩ := h_loc_11649.group_scheme_of_fiber_conditions
  have hnc : ∀ c : Ω, x ≠ algebraMap Ω F c := fun c h => hxt (h ▸ isAlgebraic_algebraMap c)
  obtain ⟨D, hD⟩ := hL.continuous_polynomial_eq Ω F x hnc
  let X : Frame Ω F := ⟨x, D, hD⟩
  obtain ⟨DerivationPlaceConditions, h_le_3797⟩ := h_loc_18205 Ω d
  obtain ⟨witt_places, h_loc_17364⟩ := h_loc_18205 F a
  let exists_preimage_of_mem_degree_zero : F →+ F := AddMonoidHom.mk' (fun f => a f) (map_add a)
  let T : F →+ F := AddMonoidHom.mk' (fun q => a q + 3 * q * X.D (a X.x)) fun f g => by
    simp only [map_add]; ring
  have hT : ∀ f g, T (f * g) = exists_preimage_of_mem_degree_zero f * g + f * T g := fun f g => by
    simp only [T, exists_preimage_of_mem_degree_zero, AddMonoidHom.mk'_apply, Derivation.leibniz, smul_eq_mul]; ring
  have h_loc_23418 : ∀ f, witt_places f = additive_operator_series exists_preimage_of_mem_degree_zero f := fun f => by
    ext n; rw [h_loc_17364, coeff_operator_exp]; rfl
  have h_loc_11490 : ∀ (n : ℕ) (c : Ω), a^[n] (algebraMap Ω F c) = algebraMap Ω F (d^[n] c) := by
    intro n
    induction n with
    | zero => intro c; rfl
    | succ n ih => intro c; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ha, ih]
  have hd : ∀ c, witt_places (algebraMap Ω F c) = PowerSeries.map (algebraMap Ω F) (DerivationPlaceConditions c) := fun c => by
    ext n; rw [h_loc_17364, coeff_map, h_le_3797, h_loc_11490, map_rat_smul]
  have hC : ∀ z : ℂ, DerivationPlaceConditions (algebraMap ℂ Ω z) = PowerSeries.C (algebraMap ℂ Ω z) := fun z => by
    ext n; rw [h_le_3797, coeff_C]
    rcases n with _ | n
    · simp
    · rw [Function.iterate_succ_apply, coefficient_linear_map_3, Function.iterate_fixed (map_zero d)]; simp
  let V := X.R 3 0
  have : FiniteDimensional Ω V := hL.field_algebra_condition_18 Ω F _
  let cocharacter_continuity_condition : F → PowerSeries F := additive_operator_series T
  have h_loc_11000 : ∀ (n : ℕ), ∀ q ∈ V, T^[n] q ∈ V := by
    intro n
    induction n with
    | zero => intro q hq; exact hq
    | succ n ih =>
      intro q hq
      rw [Function.iterate_succ_apply]
      exact ih _ (corrected_derivative_mem hL X ha exists_chain_preimage hq)
  have h_mem_2300 : ∀ q ∈ V, ∀ n, coeff n (cocharacter_continuity_condition q) ∈ V := fun q hq n => by
    rw [coeff_operator_exp, Rat.smul_def, ← map_ratCast (algebraMap Ω F), ← Algebra.smul_def]
    exact V.smul_mem _ (h_loc_11000 n q hq)
  have h_ne_zero_1085 : ∀ q, q ≠ 0 → cocharacter_continuity_condition q ≠ 0 := fun q hq h => by
    have := constant_coeff_iterated_series T q
    rw [show additive_operator_series T q = 0 from h, map_zero] at this
    exact hq this.symm
  have h_loc_12721 : ∀ f q, cocharacter_continuity_condition (f * q) = witt_places f * cocharacter_continuity_condition q := fun f q => by
    rw [h_loc_23418]; exact finite_product_mul exists_preimage_of_mem_degree_zero T hT f q
  let b := Module.finBasis Ω V
  have h_mem_43 : ∀ q ∈ V, cocharacter_continuity_condition q ∈ exists_finite_bihomogeneous_relations Ω (PowerSeries.C (R := F)) := fun q hq => by
    rw [← sum_basis_series_eq b (cocharacter_continuity_condition q) (h_mem_2300 q hq)]
    exact Subring.sum_mem _ fun l _ => Subring.mul_mem _ (map_power_series_mem _ _) (image_mem_series_space _ _)
  have hgen := hL.integer_condition_1 Ω F X 3 (Or.inr ⟨rfl, hg⟩)
  have h1 : ∀ f, ∃ u ∈ exists_finite_bihomogeneous_relations Ω (PowerSeries.C (R := F)), ∃ v ∈ exists_finite_bihomogeneous_relations Ω (PowerSeries.C (R := F)),
      v ≠ 0 ∧ witt_places f * v = u := by
    let S := cyclotomic_coordinate_field_1 Ω witt_places (exists_finite_bihomogeneous_relations Ω (PowerSeries.C (R := F))) fun c => hd c ▸ map_power_series_mem _ _
    have hS : S = ⊤ := by
      rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
      rintro f ⟨q, hq, q', hq', tan_101, rfl⟩
      refine ⟨cocharacter_continuity_condition q, h_mem_43 q hq, cocharacter_continuity_condition q', h_mem_43 q' hq', h_ne_zero_1085 q' tan_101, ?_⟩
      rw [← h_loc_12721, div_mul_cancel₀ q tan_101]
    intro f
    exact (show f ∈ S from hS ▸ IntermediateField.mem_top)
  let M : Matrix _ _ (PowerSeries Ω) := fun k l => exists_sum_mul_of_mem_gen b (cocharacter_continuity_condition (b k)) l
  have hM : ∀ k, cocharacter_continuity_condition (b k) = ∑ l, PowerSeries.map (algebraMap Ω F) (M k l) * C (b l : F) :=
    fun k => (sum_basis_series_eq b _ (h_mem_2300 _ (b k).2)).symm
  have first_period_eq : M.map constantCoeff = 1 := by
    ext k l
    rw [Matrix.map_apply, constant_coeff_eq_basis_repr b _ (b k) (constant_coeff_iterated_series T _),
      Module.Basis.repr_self, Matrix.one_apply, Finsupp.single_apply]
  have dif_105 : IsUnit M.det := by
    rw [PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det, RingHom.mapMatrix_apply, first_period_eq,
      Matrix.det_one]
    exact isUnit_one
  have hNM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M dif_105
  have h_loc_3918 : ∀ l, C (b l : F) =
      ∑ k, PowerSeries.map (algebraMap Ω F) (M⁻¹ l k) * cocharacter_continuity_condition (b k) := fun l => by
    simp_rw [hM, Finset.mul_sum, ← mul_assoc, ← map_mul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← map_sum, ← Matrix.mul_apply, hNM, Matrix.one_apply]
    simp
  have hβ : ∀ q ∈ V, ∃ β : _ → PowerSeries Ω,
      C q = ∑ k, PowerSeries.map (algebraMap Ω F) (β k) * cocharacter_continuity_condition (b k) := fun q hq => by
    refine ⟨fun k => ∑ l, PowerSeries.C (b.repr ⟨q, hq⟩ l) * M⁻¹ l k, ?_⟩
    have hq' := congrArg Subtype.val (b.sum_repr ⟨q, hq⟩)
    rw [Submodule.coe_sum] at hq'
    change _ = q at hq'
    conv_lhs => rw [← hq']
    simp_rw [map_sum, Submodule.coe_smul, Algebra.smul_def, map_mul, ← map_C, h_loc_3918,
      Finset.mul_sum, ← mul_assoc, ← map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
  have h2 : ∀ f, ∃ u ∈ exists_finite_bihomogeneous_relations Ω witt_places, ∃ v ∈ exists_finite_bihomogeneous_relations Ω witt_places, v ≠ 0 ∧ PowerSeries.C f * v = u := by
    let S := cyclotomic_coordinate_field_1 Ω (PowerSeries.C (R := F)) (exists_finite_bihomogeneous_relations Ω witt_places) fun c => by
      rw [← map_C]; exact map_power_series_mem _ _
    have hS : S = ⊤ := by
      rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
      rintro f ⟨q, hq, q', hq', tan_101, rfl⟩
      obtain ⟨β, h_lt_138⟩ := hβ q hq
      obtain ⟨β', h_arg_238⟩ := hβ q' hq'
      have hb : ∀ k, cocharacter_continuity_condition (b k) = witt_places ((b k : F) / q') * cocharacter_continuity_condition q' := fun k => by
        rw [← h_loc_12721, div_mul_cancel₀ _ tan_101]
      set u := ∑ k, PowerSeries.map (algebraMap Ω F) (β k) * witt_places ((b k : F) / q')
      set v := ∑ k, PowerSeries.map (algebraMap Ω F) (β' k) * witt_places ((b k : F) / q')
      have hu : C q = u * cocharacter_continuity_condition q' := by
        rw [h_lt_138, Finset.sum_mul]; simp_rw [hb, mul_assoc]
      have wed_100 : C q' = v * cocharacter_continuity_condition q' := by
        rw [h_arg_238, Finset.sum_mul]; simp_rw [hb, mul_assoc]
      have hmem : ∀ β : _ → PowerSeries Ω,
          ∑ k, PowerSeries.map (algebraMap Ω F) (β k) * witt_places ((b k : F) / q') ∈ exists_finite_bihomogeneous_relations Ω witt_places :=
        fun β => Subring.sum_mem _ fun k _ =>
          Subring.mul_mem _ (map_power_series_mem _ _) (image_mem_series_space _ _)
      refine ⟨u, hmem β, v, hmem β', ?_, ?_⟩
      · intro h0
        have h := congrArg constantCoeff wed_100
        rw [h0, zero_mul, constantCoeff_C, map_zero] at h
        exact tan_101 h
      · refine mul_right_cancel₀ (h_ne_zero_1085 q' tan_101) ?_
        rw [← hu, mul_assoc, ← wed_100, ← map_mul, div_mul_cancel₀ q tan_101]
    intro f
    exact (show f ∈ S from hS ▸ IntermediateField.mem_top)
  have key := power_series_embedding_over_complex DerivationPlaceConditions witt_places hd hC x hxt h1 h2 μ hμ
  have h := congrArg (coeff 1) key
  rw [h_le_3797, coeff_C] at h
  simpa using h

end w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle
