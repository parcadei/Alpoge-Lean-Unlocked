module
public import P.StableUnderBaseChangedEndomorphism_M04201
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Dimension.Free

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Dual
open Module IntermediateField MvPolynomial

namespace integral_subgroup_condition

variable {L K F : Type} [Field L] [Field K] [Algebra L K] [Field F] [Algebra base_field F] {a : L →+* base_field}
  {ψ : K →+* F} {g : ℕ} {x : Fin g → K}

theorem algebraic_independent_of_flat_image (nonvanishing_on_closed_ball_of_frequently : ProperFlatModel a ψ) (h : AlgebraicIndependent base_field (ψ ∘ x)) :
    AlgebraicIndependent L x :=
  h.of_ringHom_of_comp_eq a ψ a.injective nonvanishing_on_closed_ball_of_frequently.1.symm

theorem algebra_map_mem_adjoin (nonvanishing_on_closed_ball_of_frequently : ProperFlatModel a ψ) {c : K} (hc : c ∈ adjoin L (Set.range x)) :
    ψ c ∈ adjoin base_field (Set.range (ψ ∘ x)) := by
  letI : Algebra L base_field := a.toAlgebra
  letI : Algebra L F := ((algebraMap base_field F).comp a).toAlgebra
  haveI : IsScalarTower L base_field F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let h_loc_9112 : K →ₐ[L] F := { ψ with commutes' := fun l => RingHom.congr_fun nonvanishing_on_closed_ball_of_frequently.1 l }
  have h1 : h_loc_9112 c ∈ (adjoin L (Set.range x)).map h_loc_9112 := ⟨c, hc, rfl⟩
  rw [IntermediateField.adjoin_map] at h1
  have h2 : adjoin L (h_loc_9112 '' Set.range x) ≤ (adjoin base_field (Set.range (ψ ∘ x))).restrictScalars L := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact IntermediateField.subset_adjoin base_field _ ⟨j, rfl⟩
  exact h2 h1

theorem finite_dimensional_adjoin_base_change_1 (nonvanishing_on_closed_ball_of_frequently : ProperFlatModel a ψ) (hfin : FiniteDimensional (adjoin L (Set.range x)) K) :
    FiniteDimensional (adjoin base_field (Set.range (ψ ∘ x))) F := by
  set K₀ := adjoin L (Set.range x)
  set M := adjoin base_field (Set.range (ψ ∘ x))
  let b := Module.finBasis K₀ K
  let f : K₀ →+* M := (ψ.comp (algebraMap K₀ K)).codRestrict M fun c => algebra_map_mem_adjoin nonvanishing_on_closed_ball_of_frequently c.2
  have hint : ∀ i, IsIntegral M (ψ (b i)) := fun i =>
    IsIntegral.map_of_comp_eq f ψ (RingHom.ext fun _ => rfl) (IsIntegral.of_finite K₀ (b i))
  let N := adjoin M (Set.range (ψ ∘ b))
  haveI : FiniteDimensional M N := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨i, rfl⟩
    exact hint i)
  have hN : N = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ Subfield.closure (Set.range (algebraMap base_field F) ∪ Set.range ψ) := nonvanishing_on_closed_ball_of_frequently.2.2 ▸ Subfield.mem_top z
    refine (Subfield.closure_le (t := N.toSubfield)).2 ?_ hz
    rintro _ (⟨q, rfl⟩ | ⟨k, rfl⟩)
    · exact N.algebraMap_mem ⟨algebraMap base_field F q, M.algebraMap_mem q⟩
    · rw [← b.sum_repr k, map_sum]
      refine sum_mem fun i _ => ?_
      rw [Algebra.smul_def, map_mul]
      exact mul_mem (N.algebraMap_mem (f (b.repr k i))) (IntermediateField.subset_adjoin M _ ⟨i, rfl⟩)
  exact LinearEquiv.finiteDimensional ((IntermediateField.equivOfEq hN).trans IntermediateField.topEquiv).toLinearEquiv

theorem linear_independent_flat_image (nonvanishing_on_closed_ball_of_frequently : ProperFlatModel a ψ) (hind : AlgebraicIndependent L x) {n : ℕ} {k : Fin n → K}
    (hk : LinearIndependent (adjoin L (Set.range x)) k) :
    LinearIndependent (adjoin base_field (Set.range (ψ ∘ x))) (ψ ∘ k) := by
  classical
  letI : Algebra L base_field := a.toAlgebra
  have coefficient_linear_map_3 : ∀ (N : ℕ) (e : Fin N → K), LinearIndependent L e → LinearIndependent base_field (ψ ∘ e) := by
    have h := nonvanishing_on_closed_ball_of_frequently.2.1
    have h₁ : (algebraMap L K).toAlgebra = ‹Algebra L K› := Algebra.algebra_ext _ _ fun _ => rfl
    have h₂ : (algebraMap base_field F).toAlgebra = ‹Algebra base_field F› := Algebra.algebra_ext _ _ fun _ => rfl
    rw [h₁, h₂] at h
    exact h
  have exists_mvpolynomial_of_bivariate : ∀ P : Fin n → MvPolynomial (Fin g) base_field,
      ∑ i, aeval (ψ ∘ x) (P i) * ψ (k i) = 0 → ∀ i, P i = 0 := by
    intro P hP
    set S : Finset (Fin g →₀ ℕ) := Finset.univ.biUnion fun i => (P i).support
    let mono : (Fin g →₀ ℕ) → K := fun α => α.prod fun j m => x j ^ m
    let e : Fin n × S → K := fun p => mono p.2.1 * k p.1
    have hmono : ∀ α, ψ (mono α) = α.prod fun j m => (ψ ∘ x) j ^ m := fun α => by
      simp [mono, Finsupp.prod, map_prod, map_pow]
    have he : LinearIndependent L e := by
      rw [Fintype.linearIndependent_iff]
      intro l hl p
      let Q : Fin n → MvPolynomial (Fin g) L := fun i => ∑ α : S, monomial α.1 (l (i, α))
      have h_loc_25165 : ∀ i, aeval x (Q i) ∈ adjoin L (Set.range x) := fun i =>
        IntermediateField.algebra_adjoin_le_adjoin L _
          (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨Q i, rfl⟩)
      have hc := Fintype.linearIndependent_iff.mp hk (fun i => ⟨aeval x (Q i), h_loc_25165 i⟩) (by
        rw [← hl]
        simp only [Q, map_sum, aeval_monomial, Finset.sum_mul, Fintype.sum_prod_type, Algebra.smul_def,
          IntermediateField.algebraMap_apply, e, mono, mul_assoc])
      have hQ : Q p.1 = 0 := (algebraicIndependent_iff.mp hind) _ (congrArg Subtype.val (hc p.1))
      have h := congrArg (fun q => q.coeff p.2.1) hQ
      simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at h
      rw [Finset.sum_eq_single p.2 (fun b _ hb => if_neg fun h' => hb (Subtype.ext h'))
        (fun h' => absurd (Finset.mem_univ _) h'), if_pos rfl] at h
      exact h
    have h_loc_7902 : LinearIndependent base_field (ψ ∘ e) := by
      let eq := Fintype.equivFin (Fin n × S)
      have h1 := (coefficient_linear_map_3 _ (e ∘ eq.symm) (he.comp _ eq.symm.injective)).comp _ eq.injective
      convert h1 using 1
      funext p
      simp
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ i, aeval (ψ ∘ x) (P i) = ∑ α : S, algebraMap base_field F ((P i).coeff α.1) * ψ (mono α.1) := by
      intro i
      rw [Finset.sum_coe_sort S (fun α => algebraMap base_field F ((P i).coeff α) * ψ (mono α))]
      conv_lhs => rw [MvPolynomial.as_sum (P i)]
      rw [map_sum]
      rw [Finset.sum_subset (s₂ := S) (f := fun α => aeval (ψ ∘ x) (monomial α ((P i).coeff α)))
        (fun α hα => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hα⟩)
        (fun α _ hα => by rw [aeval_monomial, MvPolynomial.notMem_support_iff.mp hα, map_zero, zero_mul])]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [aeval_monomial, hmono]
    have hz := Fintype.linearIndependent_iff.mp h_loc_7902 (fun p => (P p.1).coeff p.2.1) (by
      rw [← hP]
      simp only [parabolic_lie_automorphism_exp_of_nilpotent_ad, Finset.sum_mul, Fintype.sum_prod_type, Function.comp_apply, e, map_mul,
        Algebra.smul_def, mul_assoc])
    intro i
    ext α
    show (P i).coeff α = 0
    by_cases hα : α ∈ S
    · exact hz (i, ⟨α, hα⟩)
    · exact MvPolynomial.notMem_support_iff.mp fun h => hα (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h⟩)
  rw [Fintype.linearIndependent_iff]
  intro m hm i
  have h_loc_19293 : ∀ i, ∃ r ∈ Algebra.adjoin base_field (Set.range (ψ ∘ x)), ∃ s ∈ Algebra.adjoin base_field (Set.range (ψ ∘ x)),
      s ≠ 0 ∧ (m i : F) = r / s := by
    intro i
    obtain ⟨r, hr, s, hs, he⟩ := mem_adjoin_iff_div.mp (m i).2
    by_cases h0 : s = 0
    · refine ⟨0, Subalgebra.zero_mem _, 1, Subalgebra.one_mem _, one_ne_zero, ?_⟩
      rw [he, h0, div_zero, zero_div]
    · exact ⟨r, hr, s, hs, h0, he⟩
  choose r hr s hs hs0 hrs using h_loc_19293
  set D := ∏ j, s j with h_arg_1973
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hs0 j
  have hmem : ∀ i, D * (m i : F) ∈ Algebra.adjoin base_field (Set.range (ψ ∘ x)) := by
    intro i
    have hsplit : D = s i * ∏ j ∈ Finset.univ.erase i, s j :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    have com_102 : D * (m i : F) = r i * ∏ j ∈ Finset.univ.erase i, s j := by
      rw [hrs i, hsplit]
      field_simp [hs0 i]
    rw [com_102]
    exact Subalgebra.mul_mem _ (hr i) (Subalgebra.prod_mem _ fun j _ => hs j)
  simp only [Algebra.adjoin_range_eq_range_aeval] at hmem
  choose P hP using fun i => (AlgHom.mem_range _).mp (hmem i)
  have hsum : ∑ i, aeval (ψ ∘ x) (P i) * ψ (k i) = 0 := by
    simp only [hP, mul_assoc, ← Finset.mul_sum]
    have hm' : ∑ i, (m i : F) * ψ (k i) = 0 := by
      simpa [Algebra.smul_def] using hm
    rw [hm', mul_zero]
  have h0 := hP i
  rw [exists_mvpolynomial_of_bivariate P hsum i, map_zero] at h0
  exact Subtype.ext ((mul_eq_zero.mp h0.symm).resolve_left hD0)

theorem finite_dimensional_of_flat_image (nonvanishing_on_closed_ball_of_frequently : ProperFlatModel a ψ) (hind : AlgebraicIndependent L x)
    (hfin : FiniteDimensional (adjoin base_field (Set.range (ψ ∘ x))) F) :
    FiniteDimensional (adjoin L (Set.range x)) K := by
  apply Module.rank_lt_aleph0_iff.mp
  refine lt_of_le_of_lt (rank_le (n := finrank (adjoin base_field (Set.range (ψ ∘ x))) F) fun s hs => ?_)
    Cardinal.natCast_lt_aleph0
  have h := linear_independent_flat_image nonvanishing_on_closed_ball_of_frequently hind (hs.comp _ s.equivFin.symm.injective)
  simpa using h.fintype_card_le_finrank

end integral_subgroup_condition

public theorem integral_extension_criterion_1 : core_condition_omicron := by
  intro h_loc_2448 L K F _ _ _ _ _ _ a ψ nonvanishing_on_closed_ball_of_frequently g φ x
  letI : Algebra L base_field := a.toAlgebra
  have hc : IsCompositum_1 (algebraMap L base_field) (algebraMap L K) (algebraMap base_field F) ψ := nonvanishing_on_closed_ball_of_frequently
  have hiff : Dua_100 L x ↔ Dua_100 base_field (ψ ∘ x) := by
    constructor
    · rintro ⟨hind, hfin⟩
      exact ⟨integral_subgroup_condition.algebraic_independent_compositum hc hind, integral_subgroup_condition.finite_dimensional_adjoin_base_change_1 nonvanishing_on_closed_ball_of_frequently hfin⟩
    · rintro ⟨h_inj_21, h_loc_13710⟩
      have hind := integral_subgroup_condition.algebraic_independent_of_flat_image nonvanishing_on_closed_ball_of_frequently h_inj_21
      exact ⟨hind, integral_subgroup_condition.finite_dimensional_of_flat_image nonvanishing_on_closed_ball_of_frequently hind h_loc_13710⟩
  refine ⟨hiff, fun hx hφ σ => ?_⟩
  obtain ⟨⟨m, parabolic_automorphism_and_mul_inv, h_le_8669⟩, -⟩ := (h_loc_2448 L K g).2 φ x hx hφ
  obtain ⟨m', hx', hf', ha'⟩ := integral_subgroup_condition.exists_affine_model_base_change hc m
  have hxf : (fun j => (m.coord j : K)) = x := funext h_le_8669
  have e1 := ((h_loc_2448 L K g).1 m).2 (σ.comp a)
  rw [parabolic_automorphism_and_mul_inv, hxf] at e1
  have e2 := ((h_loc_2448 base_field F g).1 m').2 σ
  have hxf' : (fun j => (m'.coord j : F)) = ψ ∘ x := by
    funext j
    rw [hx', h_le_8669]
    rfl
  rw [hf', parabolic_automorphism_and_mul_inv, hxf'] at e2
  rw [e1, e2, ha']
  rfl

end w_arith.AbelianHeights_1.Dual
