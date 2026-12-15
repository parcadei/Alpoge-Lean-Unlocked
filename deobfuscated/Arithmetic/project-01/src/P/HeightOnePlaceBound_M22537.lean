module
public import P.RelativePlaceValuesLowerBound_M04729
public import P.NumberFieldIntegralityCondition_M06731
public import P.ValuationLtOneIffNotInvLeOne_M88166
public import P.EvalHomogeneousMul_M48765

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open IsDedekindDomain NumberField Polynomial DedekindArithmetic_7

theorem height_one_place_bound_3 : number_field_integral_extension_condition := by
  intro L' K' _ _ _ _ n ι _ r c₀ x w' hgen hc₀ hx
  let Ω := AlgebraicClosure K'
  let M : IntermediateField L' Ω := algebraicClosure L' Ω
  have : IsAlgClosed M := IsAlgClosure.isAlgClosed L'
  obtain ⟨V, hV⟩ := exists_valuation_subring_extending_prime (M := M) w'
  have := infinite_residue_field_of_is_alg_closed V
  obtain ⟨k, a, h_subset_92, hind, hint⟩ := exists_finite_polynomial_family_1 (K := Ω) V
    (fun c => algebraMap K' Ω (r c))
  set R₀ : Set Ω := algebraMap M Ω '' (V : Set M) with hR₀
  have h_loc_2541 : (fun e : M => C (algebraMap M Ω e)) '' (V : Set M) = C '' R₀ := by
    rw [hR₀, Set.image_image]
  rw [h_loc_2541] at hint
  obtain _ | m := k
  · exfalso
    apply variable_not_integral_over_constants R₀
    have h := hint c₀
    simp only [hc₀, map_one, one_mul] at h
    rwa [Set.range_eq_empty, Set.union_empty] at h
  set h_loc_24112 : Fin (m + 1) → Ω := fun j => ∑ c, algebraMap M Ω (a j c) * algebraMap K' Ω (r c)
    with h_mem_1366
  obtain ⟨hx0, hu⟩ := independent_ratios_of_homogeneous_injectivity (L := M) h_loc_24112 hind
  have hz : ∀ c, IsIntegral (Algebra.adjoin ℤ (R₀ ∪ Set.range (fun j : Fin m => h_loc_24112 j.succ / h_loc_24112 0)))
      (algebraMap K' Ω (r c) / h_loc_24112 0) := fun c =>
    integral_of_scaled_variable_integral R₀ h_loc_24112 hx0 _ (hint c)
  have hmn : m = n := by
    have h1 := integral_descent_from_scalar_extension (M := M) (fun c => algebraMap K' Ω (r c) / h_loc_24112 0) _ hu R₀
      (by rw [hR₀]; exact Set.image_subset_range _ _) hz
      (algebraic_tower_independence_transfer (L' := L') r hgen _ fun c => by
        have hc : algebraMap K' Ω (r c) = (algebraMap K' Ω (r c) / h_loc_24112 0) /
            (algebraMap K' Ω (r c₀) / h_loc_24112 0) := by
          rw [hc₀, map_one, div_div_div_cancel_right₀ hx0, div_one]
        rw [hc]
        exact div_mem (IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩)
          (IntermediateField.subset_adjoin _ _ ⟨c₀, rfl⟩))
    have h2 := trdeg_of_finite_transcendence_basis (Ω := Ω) hx
    rw [h1] at h2
    exact_mod_cast h2
  subst hmn
  classical
  choose T hTR hT using fun c => integral_adjoin_finite_subset (hz c)
  let S : Finset Ω := Finset.univ.biUnion T ∪
    Finset.univ.image (fun p : Fin (m + 1) × ι => algebraMap M Ω (a p.1 p.2))
  have h_mem_2400 : ∀ s ∈ S, ∃ e ∈ V, algebraMap M Ω e = s := by
    intro s hs
    rcases Finset.mem_union.1 hs with hs | hs
    · obtain ⟨c, -, hc⟩ := Finset.mem_biUnion.1 hs
      obtain ⟨e, he, rfl⟩ := hTR c hc
      exact ⟨e, he, rfl⟩
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hs
      exact ⟨a p.1 p.2, h_subset_92 _ _, rfl⟩
  let E : IntermediateField L' Ω := IntermediateField.adjoin L' (S : Set Ω)
  have h_le_7173 : E ≤ M := by
    rw [IntermediateField.adjoin_le_iff]
    intro s hs
    obtain ⟨e, -, rfl⟩ := h_mem_2400 s hs
    exact e.2
  have : FiniteDimensional L' E := by
    refine IntermediateField.finiteDimensional_adjoin fun s hs => ?_
    obtain ⟨e, -, rfl⟩ := h_mem_2400 s hs
    exact (mem_algebraicClosure_iff.1 e.2).isIntegral
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap L' E).injective
  have : FiniteDimensional ℚ E := Module.Finite.trans L' E
  have : NumberField E := {}
  let f : E →+* M := (IntermediateField.inclusion h_le_7173).toRingHom
  obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w'.ne_bot
  set q : L' := algebraMap (𝓞 L') L' p with hq
  have tan_101 : q ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L') L')).2 hp0
  have tangent_size_one_of_height_axioms : w'.valuation L' q < 1 := (w'.valuation_lt_one_iff_mem p).2 hp
  have hqV : algebraMap L' M q⁻¹ ∉ V := by
    rw [hV]
    exact (valuation_lt_one_iff_not_inv_le_one_1 _ tan_101).1 tangent_size_one_of_height_axioms
  obtain ⟨w'', hw''⟩ := exists_prime_of_nontrivial_restriction f V ⟨algebraMap L' E q⁻¹, by
    rw [show f (algebraMap L' E q⁻¹) = algebraMap L' M q⁻¹ from
      (IntermediateField.inclusion h_le_7173).commutes _]
    exact hqV⟩
  let a'' : Fin (m + 1) → ι → E := fun j c => ⟨algebraMap M Ω (a j c),
    IntermediateField.subset_adjoin _ _ (Finset.mem_coe.2 (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨(j, c), Finset.mem_univ _, rfl⟩)))⟩
  let K'' : IntermediateField E Ω := IntermediateField.adjoin E (Set.range (algebraMap K' Ω))
  let g : K' →+* K'' := (algebraMap K' Ω).codRestrict K''
    (fun y => IntermediateField.subset_adjoin _ _ ⟨y, rfl⟩)
  let _ : Algebra K' K'' := g.toAlgebra
  have key : ∀ j, K''.val (∑ c, algebraMap E K'' (a'' j c) * algebraMap K' K'' (r c)) = h_loc_24112 j :=
    fun j => by rw [map_sum]; rfl
  refine ⟨E, inferInstance, inferInstance, inferInstance, K'', inferInstance, inferInstance,
    inferInstance, g.toAlgebra, inferInstance, ?_, w'', a'', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact IsScalarTower.of_algebraMap_eq fun c => Subtype.ext
      (IsScalarTower.algebraMap_apply L' K' Ω c)
  · intro c
    by_cases hc : c = 0
    · simp [hc]
    have hc' : algebraMap L' E c ≠ 0 := (map_ne_zero_iff _ (algebraMap L' E).injective).2 hc
    rw [valuation_lt_one_iff_not_inv_le_one_1 _ hc', valuation_lt_one_iff_not_inv_le_one_1 _ hc, ← map_inv₀, hw'',
      show f (algebraMap L' E c⁻¹) = algebraMap L' M c⁻¹ from
        (IntermediateField.inclusion h_le_7173).commutes _, hV]
  · rw [eq_top_iff]
    rintro y -
    have hy : (y : Ω) ∈ (IntermediateField.adjoin E (Set.range (algebraMap K' K''))).map K''.val := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      exact y.2
    obtain ⟨y', hy', h_loc_7969⟩ := (IntermediateField.mem_map _).1 hy
    rwa [show y = y' from Subtype.ext h_loc_7969.symm]
  · intro j c
    rw [hw'', show f (a'' j c) = a j c from Subtype.ext rfl]
    exact h_subset_92 j c
  · intro h
    apply hx0
    rw [← key 0, h, map_zero]
  · have hE : AlgebraicIndependent E (fun j : Fin m => h_loc_24112 j.succ / h_loc_24112 0) := by
      let _ : Algebra E M := f.toAlgebra
      have : IsScalarTower E M Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
      exact hu.restrictScalars (K := M) f.injective
    refine AlgebraicIndependent.of_comp K''.val ?_
    convert hE using 1
    funext j
    simp only [Function.comp_apply]
    rw [map_div₀, key, key]
  · intro c
    refine integral_of_map_integral K''.val.toRingHom Subtype.val_injective _
      ((T c : Set Ω) ∪ Set.range fun j : Fin m => h_loc_24112 j.succ / h_loc_24112 0) ?_ _ ?_
    · rintro t (ht | ⟨j, rfl⟩)
      · have htS : t ∈ S :=
          Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨c, Finset.mem_univ _, ht⟩)
        obtain ⟨e, he, rfl⟩ := h_mem_2400 _ htS
        refine ⟨algebraMap E K'' ⟨algebraMap M Ω e, IntermediateField.subset_adjoin _ _ htS⟩,
          Or.inl ⟨_, ?_, rfl⟩, rfl⟩
        rw [hw'', show f ⟨algebraMap M Ω e, IntermediateField.subset_adjoin _ _ htS⟩ = e from
          Subtype.ext rfl]
        exact he
      · refine ⟨_, Or.inr ⟨j, rfl⟩, ?_⟩
        change K''.val (_ / _) = _
        rw [map_div₀, key, key]
    · change IsIntegral _ (K''.val (_ / _))
      rw [map_div₀, key]
      exact hT c

end w_arith.AbelianHeights_1
