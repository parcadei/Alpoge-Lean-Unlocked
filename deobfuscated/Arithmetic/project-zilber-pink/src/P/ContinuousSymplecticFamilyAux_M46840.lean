import P.WeightedIrreducibilityBounds_M71291
import P.CutOutInWeight_M15161
import P.IndependentResidueFamily_M49821

set_option autoImplicit false

namespace finite_scale_index.valuation_polynomial_data_1.ValuationSubrings
open CompatibleLevelOperators finite_scale_index.dist_le_of_observable_family_close.T Matrix

theorem map_mem_valuation_subring_of_integral {R Ω : Type} [CommRing R] [Field Ω] (δ : R →+* Ω) (U : ValuationSubring Ω) {S : Subring R} (h : S ≤ U.toSubring.comap δ)
    {g : R} (hg : IsIntegral S g) : δ g ∈ U := by
  let _ := (δ.comp S.subtype).toAlgebra
  exact mem_valuation_subring_of_is_integral_1 (hg.map_of_comp_eq (RingHom.id S) δ rfl) U fun a => h a.2

variable {T : CompatibleLevelOperators} {m : T.PadicComplexRealization} {V : ValuationSubring ℂ} {K : IntermediateField ℚ ℂ} {σ : Type} {x : σ → T.R}
  (hz : ∀ i, IsIntegral (Subring.closure ((T.algebraic_relation_of_cofinite_specializations V K : Set T.R) ∪ Set.range x)) (m.z i))
include hz

theorem pull (δ : T.R →+* T.Ω) (U : ValuationSubring T.Ω) (h1 : ∀ c : Alg_100, c.1 ∈ V → δ (algebraMap Alg_100 T.R c) ∈ U)
    (h2 : ∀ j, δ (x j) ∈ U) {g : T.R} (hg : IsIntegral (m.A V ⊤) g) : δ g ∈ U := by
  refine map_mem_valuation_subring_of_integral δ U (Subring.closure_le.mpr ?_) hg
  rintro _ (⟨c, hc, rfl⟩ | ⟨i, rfl⟩)
  · exact h1 c hc.1
  refine map_mem_valuation_subring_of_integral δ U (Subring.closure_le.mpr ?_) (hz i)
  rintro _ (⟨c, hc, rfl⟩ | ⟨i, rfl⟩)
  exacts [h1 c hc.1, h2 i]

theorem independent_residues_of_prime [Algebra Alg_100 T.Ω] [IsScalarTower Alg_100 T.R T.Ω] (hx : AlgebraicIndependent Alg_100 fun j => T.ι (x j))
    (xA : ∀ j, x j ∈ m.A V ⊤) (linear_dependence_of_minpoly_degree_bound : (m.map_aeval_eq_zero_of_ker_le V ⊤).IsPrime) (w : ValuationSubring T.Ω) :
    IndependentResidueFamily (V.comap (algebraMap Alg_100 ℂ)) (fun j => T.ι (x j)) w ↔ m.ValuationIntegralityCriterion V w := by
  set O := V.comap (algebraMap Alg_100 ℂ)
  let o : O →+* m.A V ⊤ := ((algebraMap Alg_100 T.R).comp O.subtype).codRestrict _ fun c => relation_algebra_le (mem_top_specializations_iff.mpr ⟨c, c.2, rfl⟩)
  let θ := MvPolynomial.eval₂Hom o fun j => ⟨x j, xA j⟩
  have h_loc_12405 : ∀ c, θ (.C c) = o c := MvPolynomial.eval₂Hom_C _ _
  have index_equiv_3 : ∀ q, T.ι (θ q).1 = MvPolynomial.aeval (fun j => T.ι (x j)) (q.map O.subtype) :=
    RingHom.congr_fun (f := (T.ι.comp (m.A V ⊤).subtype).comp θ)
      (g := (MvPolynomial.aeval fun j => T.ι (x j)).toRingHom.comp (MvPolynomial.map O.subtype))
      (MvPolynomial.ringHom_ext (fun c => by
        show T.ι (θ (.C c)).1 = MvPolynomial.aeval _ (MvPolynomial.map O.subtype (.C c))
        rw [h_loc_12405, MvPolynomial.map_C, MvPolynomial.aeval_C]
        exact (IsScalarTower.algebraMap_apply Alg_100 T.R T.Ω c.1).symm) fun j => by simp [θ])
  let _ := θ.toAlgebra
  let _ := ((T.ι.comp (m.A V ⊤).subtype).comp θ).toAlgebra
  have : IsScalarTower (MvPolynomial σ O) (m.A V ⊤) T.Ω := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsIntegral (MvPolynomial σ O) (m.A V ⊤) := ⟨fun a =>
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom _ (m.A V ⊤) T.Ω) ((IsFractionRing.injective T.R T.Ω).comp Subtype.val_injective)).mp
      (is_integral_of_mem_all_valuation_subrings_1 fun U hU => pull hz T.ι U (fun c hc => (congrArg (T.ι ·.1) (h_loc_12405 ⟨c, hc⟩)).subst (hU (.C ⟨c, hc⟩)))
        (fun j => (congrArg (T.ι ·.1) (MvPolynomial.eval₂Hom_X' o _ j)).subst (hU (.X j))) isIntegral_algebraMap)⟩
  have gen : ∀ Q : Ideal (m.A V ⊤), m.map_aeval_eq_zero_of_ker_le V ⊤ ≤ Q ↔ RingHom.ker (MvPolynomial.map (IsLocalRing.residue O)) ≤ Q.comap θ := fun Q => by
    rw [MvPolynomial.ker_map, Ideal.map_le_iff_le_comap]
    refine Ideal.span_le.trans ⟨fun h c hc => (h_loc_12405 c).symm.subst (h ⟨c, (comap_valuation_lt_one V _ _).mp ((submodule_bound_of_compatible_valuations c).mp hc), rfl⟩), ?_⟩
    rintro h a ⟨b, hb, e⟩
    exact ((h_loc_12405 ⟨b, (V.valuation_le_one_iff _).mp hb.le⟩).trans (Subtype.ext e.symm : _ = a)).subst (motive := (· ∈ Q))
      (h ((submodule_bound_of_compatible_valuations (⟨b, (V.valuation_le_one_iff _).mp hb.le⟩ : O)).mpr ((comap_valuation_lt_one V _ _).mpr hb)))
  refine ⟨fun h => ?_, fun h => ⟨fun c hc => ?_, fun q hq => ?_⟩⟩
  · have mem : ∀ a : m.A V ⊤, T.ι a.1 ∈ w := fun a => pull hz T.ι w
      (fun c hc => by simpa [Algebra.smul_def, ← IsScalarTower.algebraMap_apply] using h.exists_bounded_integer_scaling ((monomial_satisfies_equations 0).1.smul (c := c) hc))
      (fun j => by simpa using h.exists_bounded_integer_scaling (q := .X j) (monomial_satisfies_equations _).1) isIntegral_algebraMap
    set Q := (IsLocalRing.maximalIdeal w).comap ((T.ι.comp (m.A V ⊤).subtype).codRestrict w.toSubring mem : _ →+* w)
    have k : ∀ a, a ∈ Q ↔ w.valuation (T.ι a.1) < 1 := fun a => w.valuation_lt_one_iff ⟨_, mem a⟩
    have le : m.map_aeval_eq_zero_of_ker_le V ⊤ ≤ Q := Ideal.span_le.mpr fun a ⟨b, hb, e⟩ => (k a).mpr (by
      rw [e, ← IsScalarTower.algebraMap_apply]; exact h.1 b ((comap_valuation_lt_one V _ _).mpr hb))
    refine fun a => ⟨mem a, (k a).symm.trans (SetLike.ext_iff.mp (le.eq_or_lt.resolve_right fun lt =>
      (Ideal.IsIntegral.under_lt_under (R := MvPolynomial σ O) lt).not_ge fun q hq => (gen _).mp le_rfl (by_contra fun n => ?_)) a).symm⟩
    exact ((k _).mp hq).ne ((congrArg w.valuation (index_equiv_3 q)).trans (h.2 _ (hypersurface_condition_iff_reduction_ne_zero.mpr n)))
  · rw [IsScalarTower.algebraMap_apply Alg_100 T.R T.Ω]
    exact (h (o ⟨c, (O.valuation_le_one_iff _).mp hc.le⟩)).2.mpr (Ideal.subset_span ⟨c, (comap_valuation_lt_one V _ _).mp hc, rfl⟩)
  · obtain ⟨q, rfl⟩ := valuation_admissible_iff_mem_range.mp hq.1
    have := RingHom.ker_isPrime (MvPolynomial.map (σ := σ) (IsLocalRing.residue O))
    obtain ⟨Q, -, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := m.A V ⊤)
      (RingHom.ker (MvPolynomial.map (σ := σ) (IsLocalRing.residue O))) fun r hr => by
        have := index_equiv_3 r
        rw [show θ r = 0 from hr, Subring.coe_zero, map_zero, eq_comm, map_eq_zero_iff _ hx,
          map_eq_zero_iff _ (MvPolynomial.map_injective _ Subtype.val_injective)] at this
        exact this ▸ zero_mem _
    rw [← index_equiv_3]
    exact le_antisymm ((w.valuation_le_one_iff _).mpr (h _).1) (not_lt.mp fun l =>
      hypersurface_condition_iff_reduction_ne_zero.mp hq (e.le ((gen Q).mpr e.ge ((h _).2.mp l))))

omit hz in
theorem continuous_symplectic_family_aux (parabolic_conjugation_integrality : IntegralValuations.exists_adjoint_weight_projector) : cocharacter_continuation_condition := by
  intro T m V K π s p hp _ hG hC A _ _ hE w w' hw hw' f hf h0
  obtain ⟨ev, ⟨γ, hγ⟩, -⟩ := parabolic_conjugation_integrality T
  obtain ⟨hx, hz, -⟩ := hG.exists_injective_aeval_in_adjoin
  have xA : ∀ j, (π.map (Int.cast : ℤ → T.R) *ᵥ m.z) j ∈ m.A V ⊤ := fun j => sum_mem fun i _ => mul_mem (intCast_mem _ _) (projective_filtration_family i)
  have real_coordinates : ∀ j, (⟨_, xA j⟩ : m.A V ⊤) ∈ (CutOutInWeight_1 m V f).radical := fun j => by
    convert sum_mem fun i (_ : i ∈ Finset.univ) => Ideal.mul_mem_left _ (π j i : m.A V ⊤) (filtration_mem_radical hG hC hE hf i) using 1
    exact Subtype.ext (by simp [mulVec, dotProduct])
  have variable_dvd_sub_constant_1 : ∀ j, T.ideal_tuple_condition 1 ((π.map (Int.cast : ℤ → T.R) *ᵥ m.z) j) := fun j t y => by
    have := fun i => m.map_zeta_ratio_inv_action i t y
    simp only [mulVec, dotProduct, map_sum, map_mul, map_apply, map_intCast, Finset.mul_sum] at this ⊢
    exact Finset.sum_congr rfl fun i _ => by rw [this, mul_left_comm]
  generalize π.map (Int.cast : ℤ → T.R) *ᵥ m.z = x at *
  let _ : Algebra Alg_100 T.Ω := (T.ι.comp (algebraMap Alg_100 T.R)).toAlgebra
  have : IsScalarTower Alg_100 T.R T.Ω := .of_algebraMap_eq fun _ => rfl
  have : IsAlgClosed Alg_100 := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
  have hX : AlgebraicIndependent Alg_100 fun j => T.ι (x j) :=
    hx.map' (f := IsScalarTower.toAlgHom Alg_100 T.R T.Ω) (IsFractionRing.injective _ _)
  have integral_and_residue_independent := independent_residues_of_prime hz hX xA hG.linear_dependence_of_minpoly_degree_bound
  let δ : _ → T.R →+* T.Ω := fun i => (Polynomial.eval₂RingHom T.ι (T.ι (x i))⁻¹).comp γ
  have h_loc_12760 : ∀ i j, δ i (x j) = T.ι (x j) / T.ι (x i) := fun i j => by simp [δ, action_eq_monomial ev hγ (variable_dvd_sub_constant_1 j), div_eq_mul_inv]
  have h_loc_14517 : ∀ i c, δ i (algebraMap Alg_100 T.R c) = algebraMap Alg_100 T.Ω c := fun i c =>
    (congrArg (Polynomial.eval₂RingHom _ _) (γ.commutes c)).trans (Polynomial.eval₂_C ..)
  have h_loc_15714 : ∀ i U, m.ValuationIntegralityCriterion V U → ∀ g, IsIntegral (m.A V ⊤) g → U.valuation (T.ι g) < 1 → U.valuation (δ i g) < 1 :=
    fun i U hU g hg l => by
      have u : U.valuation (T.ι (x i)) = 1 := by simpa using ((integral_and_residue_independent U).mpr hU).2 (.X i) (monomial_satisfies_equations _)
      refine (congrArg U.valuation (Polynomial.eval₂_eq_sum_range ..)).trans_lt (U.valuation.map_sum_lt one_ne_zero fun j _ => ?_)
      rw [map_mul, map_pow, map_inv₀, u, inv_one, one_pow, mul_one]
      exact valuation_gamma_coeff_lt_one ev hγ hU hg l j
  choose N b bi hb using real_coordinates
  have H : ∀ U, m.ValuationIntegralityCriterion V U → ∀ i, (U.valuation (T.ι f) < 1 → U.valuation (δ i (b i)) < 1) ∧
      (¬ U.valuation (T.ι f) < 1 → U.valuation (δ i (b i) - 1) < 1) := fun U hU i =>
    ⟨fun k => h_loc_15714 i U hU _ (bi i) ((hb i U hU).1 k), fun k => by
      have := h_loc_15714 i U hU (b i - x i ^ N i) ((bi i).sub ((isIntegral_algebraMap (x := (⟨x i, xA i⟩ : m.A V ⊤))).pow _)) ((hb i U hU).2 k)
      rwa [map_sub, map_pow, h_loc_12760, div_self (hX.ne_zero i), one_pow] at this⟩
  by_contra n
  have := exists_valuation_approximation_of_independent (V := V.comap (algebraMap Alg_100 ℂ)) hX (p := p) (Nat.cast_ne_zero.mpr hp.ne_zero) ((comap_valuation_lt_one V _ _).mpr (by simpa using hG.derivation_of_leibniz_1.1))
    (fun c hc => rank_of_smooth_localization _ hc) (fun i => δ i (b i)) (fun i => is_integral_of_mem_all_valuation_subrings_1 fun U hU => pull hz (δ i) U
      (fun c hc => h_loc_14517 i c ▸ hU ⟨_, Subring.subset_closure (.inl ⟨c, hc, rfl⟩)⟩)
      (fun j => h_loc_12760 i j ▸ hU ⟨_, Subring.subset_closure (.inr ⟨j, rfl⟩)⟩) (bi i)) 0 (fun U hU => by
        have H := H U ((integral_and_residue_independent U).mp hU)
        by_cases k : U.valuation (T.ι f) < 1
        · exact ⟨U.valuation.map_sub_lt (by rw [map_pow]; exact pow_lt_one₀ zero_le' ((H 0).1 k) two_ne_zero) ((H 0).1 k),
            fun j => U.valuation.map_sub_lt ((H 0).1 k) ((H j).1 k)⟩
        · refine ⟨?_, fun j => by simpa using U.valuation.map_sub_lt ((H 0).2 k) ((H j).2 k)⟩
          convert U.valuation.map_add_lt (x := (δ 0 (b 0) - 1) ^ 2)
            (by rw [map_pow]; exact pow_lt_one₀ zero_le' ((H 0).2 k) two_ne_zero) ((H 0).2 k) using 2
          ring) ((integral_and_residue_independent w).mpr hw) ((integral_and_residue_independent w').mpr hw') ((H w hw 0).1 h0)
  simpa using w'.valuation.map_sub_lt this ((H w' hw' 0).2 n)

end finite_scale_index.valuation_polynomial_data_1.ValuationSubrings
