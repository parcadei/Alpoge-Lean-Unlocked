import P.SlopeComparisonHypotheses_M58392

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace field_property_of_dedekind_1

variable {M : ProjectiveImageCriterion} {Γ : DifferentialMatrixModel M}

theorem mem_valuation_ring_of_compatible {Q : ValuationSubring Γ.L} {A : Subalgebra M.O M.K} (hA : CompatibleValuedDerivations Γ Q A) {x : M.K}
    (hx : x ∈ A) : x ∈ Γ.V :=
  hA.le hx

theorem rho_mem_of_compatible_derivations {Q : ValuationSubring Γ.L} {A : Subalgebra M.O M.K} (hA : CompatibleValuedDerivations Γ Q A) (x : Γ.V)
    (hx : x.1 ∈ A) : Γ.ρ x ∈ Q := by
  have : Γ.ρ x ∈ (Q : Set Γ.L) := by rw [← hA.image]; exact ⟨x, hx, rfl⟩
  exact this

theorem valuation_lt_one_of_image {Q : ValuationSubring Γ.L} {A : Subalgebra M.O M.K} {W : ValuationSubring M.K}
    (hA : CompatibleValuedDerivations Γ Q A) (hW : Dominates_1 W (A : Set M.K)) (x : Γ.V) (hx : x.1 ∈ A)
    (hq : Q.valuation (Γ.ρ x) < 1) : W.valuation x.1 < 1 := by
  rcases lt_or_eq_of_le ((W.valuation_le_one_iff x.1).2 (hW.1 hx)) with h | h
  · exact h
  · exfalso
    have hx0 : x.1 ≠ 0 := by rintro h0; rw [h0, map_zero] at h; exact zero_ne_one h
    have hinv : x.1⁻¹ ∈ A := hW.2 x.1 hx h
    have hxV : x.1⁻¹ ∈ Γ.V := mem_valuation_ring_of_compatible hA hinv
    have h1 : Γ.ρ x * Γ.ρ ⟨x.1⁻¹, hxV⟩ = 1 := by
      rw [← map_mul]
      have : x * ⟨x.1⁻¹, hxV⟩ = 1 := Subtype.ext (by simp [hx0])
      rw [this, map_one]
    have hmem : Γ.ρ ⟨x.1⁻¹, hxV⟩ ∈ Q := rho_mem_of_compatible_derivations hA ⟨x.1⁻¹, hxV⟩ hinv
    have h2 := (Q.valuation_le_one_iff _).2 hmem
    have h3 := congrArg Q.valuation h1
    rw [map_mul, map_one] at h3
    have : Q.valuation (Γ.ρ x) * Q.valuation (Γ.ρ ⟨x.1⁻¹, hxV⟩) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right' h2) hq
    rw [h3] at this
    exact lt_irrefl _ this

theorem image_valuation_lt_one {Q : ValuationSubring Γ.L} {A : Subalgebra M.O M.K} {W : ValuationSubring M.K}
    (hA : CompatibleValuedDerivations Γ Q A) (hW : Dominates_1 W (A : Set M.K)) (x : Γ.V) (hx : x.1 ∈ A)
    (hw : W.valuation x.1 < 1) : Q.valuation (Γ.ρ x) < 1 := by
  have hmem : Γ.ρ x ∈ Q := rho_mem_of_compatible_derivations hA x hx
  rcases lt_or_eq_of_le ((Q.valuation_le_one_iff _).2 hmem) with h | h
  · exact h
  · exfalso
    have hx0 : x.1 ≠ 0 := by
      intro h0
      have : x = 0 := Subtype.ext h0
      rw [this, map_zero, map_zero] at h; exact zero_ne_one h
    have hinv := hA.unit x hx h
    have polynomial_condition_6 : W.valuation x.1⁻¹ ≤ 1 := (W.valuation_le_one_iff _).2 (hW.1 hinv)
    have h3 : W.valuation x.1 * W.valuation x.1⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
    have : W.valuation x.1 * W.valuation x.1⁻¹ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right' polynomial_condition_6) hw
    rw [h3] at this
    exact lt_irrefl _ this

theorem compatible_valued_derivations_unique (finite_closure_of_mul_sub_mul : SlopeComparisonHypotheses) {Q : ValuationSubring Γ.L} {A A' : Subalgebra M.O M.K}
    (hA : CompatibleValuedDerivations Γ Q A) (hA' : CompatibleValuedDerivations Γ Q A') : A = A' := by
  obtain ⟨-, eventually_zero_of_wronskian_eq_zero, -, h_ne_zero_699⟩ := finite_closure_of_mul_sub_mul.field_valuation_condition_13 M.K Γ.L Γ.V Γ.ρ Q Γ.exists_theta_mem_mul_with_smul_identity
  have dom : ∀ A : Subalgebra M.O M.K, CompatibleValuedDerivations Γ Q A → Dominates_1 eventually_zero_of_wronskian_eq_zero (A : Set M.K) := by
    intro A hA
    refine ⟨fun x hx => ?_, fun x hx h => ?_⟩
    · exact (h_ne_zero_699 ⟨x, mem_valuation_ring_of_compatible hA hx⟩).1.2 (rho_mem_of_compatible_derivations hA ⟨x, mem_valuation_ring_of_compatible hA hx⟩ hx)
    · exact hA.unit ⟨x, mem_valuation_ring_of_compatible hA hx⟩ hx ((h_ne_zero_699 ⟨x, mem_valuation_ring_of_compatible hA hx⟩).2.1 h)
  exact (finite_closure_of_mul_sub_mul.dedekind_condition_9 M Γ Γ Q Q A A' hA hA').1 eventually_zero_of_wronskian_eq_zero (dom A hA) (dom A' hA')

end field_property_of_dedekind_1

theorem field_property_of_dedekind_1 : field_basis_condition_2 := by
  classical
  intro finite_closure_of_mul_sub_mul h_le_7729 hle_120 h_loc_6248 M Γ P₀ T B hO y hy
  have h_loc_14658 : SublatticeShiftAndTailConditions M.exists_curve_derivation_bound T := fun c hc => by
    obtain ⟨J, blo_104, hu⟩ := hO.inertia_action_of_finite_order c hc
    exact ⟨J, fun f hf P hP => blo_104 f hf P (Set.mem_insert_of_mem _ hP), hu⟩
  have h_loc_5752 : ∀ P ∈ T, Over M.F P ∧ P ≠ ⊤ := fun P hP =>
    hO.place P (Set.mem_insert_of_mem _ hP)
  have h_ne_188 : ∀ P ∈ T, P ≠ P₀ := fun P hP h => hO.off (h ▸ hP)
  obtain ⟨e, heB, h_mem_2474, h_mem_1664⟩ :
      ∃ e ∈ B, (∀ P ∈ T, P.valuation e < 1) ∧ Γ.V.valuation e = 1 := by
    set D := Algebra.adjoin M.F (B : Set M.K) with h_arg_1973
    have hD := hO.tangent_finrank_eq_trdeg_of_adjoin_eq_top
    have := hD.fraction
    have h_loc_19178 : ∀ P : ValuationSubring M.K, P ≠ P₀ → Over M.F P → ∀ x ∈ D, x ∈ P := by
      intro P hP hF x hx
      let S : Subalgebra M.F M.K := { P.toSubring with algebraMap_mem' := hF }
      have hle : D ≤ S := Algebra.adjoin_le (fun f hf => ((hO.mem f).1 hf).2 P hP hF)
      exact hle hx
    have hd : ∀ P ∈ T, ∃ d ∈ D, d ≠ 0 ∧ P.valuation d < 1 := by
      intro P hP
      obtain ⟨hF, eva_108⟩ := h_loc_5752 P hP
      obtain ⟨x, hx⟩ : ∃ x, x ∉ P := by
        by_contra hc; exact eva_108 (eq_top_iff.2 fun x _ => not_not.1 fun h => hc ⟨x, h⟩)
      obtain ⟨d1, d2, has_deriv_at_linear_mul_difference, hxd⟩ := IsFractionRing.div_surjective (A := D) x
      have e1 : algebraMap D M.K d1 = (d1 : M.K) := rfl
      have e2 : algebraMap D M.K d2 = (d2 : M.K) := rfl
      rw [e1, e2] at hxd
      have h_loc_8823 : (d2 : M.K) ≠ 0 := fun h0 => nonZeroDivisors.ne_zero has_deriv_at_linear_mul_difference (Subtype.ext h0)
      refine ⟨d2, d2.2, h_loc_8823, ?_⟩
      by_contra has_independent_restrictions
      have h1 : P.valuation (d2 : M.K) = 1 :=
        le_antisymm ((P.valuation_le_one_iff _).2 (h_loc_19178 P (h_ne_188 P hP) hF _ d2.2)) (not_lt.1 has_independent_restrictions)
      have h2 : P.valuation (d1 : M.K) ≤ 1 :=
        (P.valuation_le_one_iff _).2 (h_loc_19178 P (h_ne_188 P hP) hF _ d1.2)
      have h3 : (d1 : M.K) = x * d2 := by rw [← hxd]; field_simp
      rw [h3, map_mul, h1, mul_one] at h2
      exact hx ((P.valuation_le_one_iff _).1 h2)
    choose! d h_loc_20489 has_matrix_derivative_at_ratio h_loc_17015 using hd
    have hT := hO.finite
    set e0 := ∏ P ∈ hT.toFinset, d P with he0
    have h_mem_9 : e0 ∈ D := Subalgebra.prod_mem _ fun P hP => h_loc_20489 P (hT.mem_toFinset.1 hP)
    have h_ne_zero_447 : e0 ≠ 0 := Finset.prod_ne_zero_iff.2 fun P hP => has_matrix_derivative_at_ratio P (hT.mem_toFinset.1 hP)
    have h_lt_778 : ∀ P ∈ T, P.valuation e0 < 1 := by
      intro P hP
      rw [he0, map_prod, ← Finset.mul_prod_erase _ _ (hT.mem_toFinset.2 hP)]
      refine lt_of_le_of_lt (mul_le_of_le_one_right' (Finset.prod_le_one fun P' hP' => ?_))
        (h_loc_17015 P hP)
      exact (P.valuation_le_one_iff _).2 (h_loc_19178 P (h_ne_188 P hP) (h_loc_5752 P hP).1 _
        (h_loc_20489 P' (hT.mem_toFinset.1 (Finset.mem_of_mem_erase hP'))))
    obtain ⟨-, -, hgen, -⟩ := finite_closure_of_mul_sub_mul.coordinates_1 M Γ
    obtain ⟨a, ha⟩ := hgen e0
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [map_zero, map_zero] at ha
      exact h_ne_zero_447 ((Valuation.zero_iff _).1 ha)
    have com_102 : Γ.V.valuation (algebraMap M.F M.K a⁻¹ * e0) = 1 := by
      rw [map_mul, ha, map_inv₀, map_inv₀, inv_mul_cancel₀]
      rw [Ne, Valuation.zero_iff, map_eq_zero]
      exact ha0
    refine ⟨algebraMap M.F M.K a⁻¹ * e0, ?_, fun P hP => ?_, com_102⟩
    · refine (hO.mem _).2 ⟨(Γ.V.valuation_le_one_iff _).1 com_102.le, fun P hP hF => ?_⟩
      exact mul_mem (hF a⁻¹) (h_loc_19178 P hP hF e0 h_mem_9)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((P.valuation_le_one_iff _).2
        ((h_loc_5752 P hP).1 a⁻¹))) (h_lt_778 P hP)
  have h_mem_1652 : e ∈ Γ.V := (Γ.V.valuation_le_one_iff e).1 h_mem_1664.le
  set polynomial_eval_at_point : Γ.V := ⟨e, h_mem_1652⟩ with h_arg_340
  have h_loc_4956 : Γ.ρ polynomial_eval_at_point ≠ 0 := by
    obtain ⟨h0, -⟩ := finite_closure_of_mul_sub_mul.field_valuation_condition_13 M.K Γ.L Γ.V Γ.ρ ⊤ Γ.exists_theta_mem_mul_with_smul_identity
    intro h; have := (h0 polynomial_eval_at_point).1 h; rw [show polynomial_eval_at_point.1 = e from rfl, h_mem_1664] at this
    exact lt_irrefl _ this
  obtain ⟨B', h_loc_24726, hB'⟩ := hO.fibre
  have h_loc_9556 : IsDedekindDomain B'.toSubring := hB'.is_dedekind_domain
  have h_loc_6525 : IsFractionRing B'.toSubring Γ.L := hB'.fraction
  have h_iff_40 : ∀ z, z ∈ B'.toSubring ↔ ∃ g : Γ.V, g.1 ∈ B ∧ Γ.ρ g = z := by
    intro z
    change z ∈ (B' : Set Γ.L) ↔ _
    rw [h_loc_24726]; rfl
  have h_mem_1347 : Γ.ρ polynomial_eval_at_point ∈ B'.toSubring := (h_iff_40 _).2 ⟨polynomial_eval_at_point, heB, rfl⟩
  let R : ValuationSubring Γ.L → Γ.V → Prop := fun Q a => ∃ P ∈ T, ∃ A : Subalgebra M.O M.K,
    CompatibleValuedDerivations Γ Q A ∧ a.1 ∈ A ∧ (A : Set M.K) ⊆ P ∧ P.valuation (y - a.1) < 1
  let tgt : ValuationSubring Γ.L → Γ.L := fun Q =>
    if hQ : ∃ a, R Q a then Γ.ρ hQ.choose else 0
  have h_loc_176 : ∀ Q, tgt Q ∈ Q := by
    intro Q
    by_cases hQ : ∃ a, R Q a
    · have e1 : tgt Q = Γ.ρ hQ.choose := dite_eq_left hQ
      obtain ⟨P, -, A, hA, ha, -⟩ := hQ.choose_spec
      rw [e1]; exact field_property_of_dedekind_1.rho_mem_of_compatible_derivations hA _ ha
    · have e1 : tgt Q = 0 := dite_eq_right hQ
      rw [e1]; exact Q.zero_mem
  have hfin := ((finite_closure_of_mul_sub_mul.dedekind_condition_7 Γ.L B'.toSubring h_loc_9556 h_loc_6525).2.1 (Γ.ρ polynomial_eval_at_point)⁻¹)
  obtain ⟨f, hf1, hf2⟩ := finite_closure_of_mul_sub_mul.eval_homogeneous_component_eq_zero_3 Γ.L B'.toSubring h_loc_9556 h_loc_6525 hfin.toFinset tgt (Γ.ρ polynomial_eval_at_point)⁻¹
    (fun Q hQ => ((hfin.mem_toFinset).1 hQ).1)
  have h_mem_2117 : f ∈ B'.toSubring := by
    refine (finite_closure_of_mul_sub_mul.dedekind_condition_7 Γ.L B'.toSubring h_loc_9556 h_loc_6525).1 B'.toSubring le_rfl f (fun Q hQ => ?_)
    by_cases hS : Q ∈ hfin.toFinset
    · have h1 := hf1 Q hS
      have h2 : Γ.ρ polynomial_eval_at_point ∈ Q := hQ h_mem_1347
      have : f = Γ.ρ polynomial_eval_at_point * ((Γ.ρ polynomial_eval_at_point)⁻¹ * (f - tgt Q)) + tgt Q := by
        field_simp
        ring
      rw [this]
      exact add_mem (mul_mem h2 h1) (h_loc_176 Q)
    · exact hf2 Q hS hQ
  obtain ⟨g, hgB, hgf⟩ := (h_iff_40 f).1 h_mem_2117
  refine ⟨g.1, hgB, fun P hP W h_inj_58 h_cont_42 => ?_⟩
  have h_lt_1058 : ∀ z, P.valuation z < 1 → W.valuation z < 1 := fun z hz =>
    (W.mem_nonunits_iff).1
      (ValuationSubring.nonunits_le_nonunits.2 h_inj_58 ((P.mem_nonunits_iff).2 hz))
  obtain ⟨Q, A, hA, h_le_6360⟩ := h_le_7729 M Γ W h_cont_42
  obtain ⟨-, h_arg_8486⟩ := h_loc_6248 M Γ P₀ T B hO P hP W h_inj_58 h_cont_42
  obtain ⟨hBA, hyA⟩ := h_arg_8486 Q A hA h_le_6360
  obtain ⟨a, h_le_6884, ha⟩ := (hyA y).1 (hy P hP W h_inj_58 h_cont_42)
  have h_loc_6647 : (A : Set M.K) ⊆ P := fun x hx => h_inj_58 (h_le_6360.1 hx)
  have hex : ∃ a, R Q a := ⟨⟨a, field_property_of_dedekind_1.mem_valuation_ring_of_compatible hA h_le_6884⟩, P, hP, A, hA, h_le_6884, h_loc_6647, ha⟩
  obtain ⟨P', hP', A', hA', h_arg_13428, h_arg_8163, ha'⟩ := hex.choose_spec
  have h_loc_18478 : A' = A := field_property_of_dedekind_1.compatible_valued_derivations_unique finite_closure_of_mul_sub_mul hA' hA
  subst h_loc_18478
  have h_loc_18133 : P' = P := (hle_120 M Γ Q A' T hA h_loc_14658 h_loc_5752 P hP h_loc_6647).1 P' hP' h_arg_8163
  subst h_loc_18133
  set a' := hex.choose with h_arg_2625
  have h_loc_8926 : tgt Q = Γ.ρ a' := dite_eq_left hex
  have h_lt_829 : Q.valuation (Γ.ρ polynomial_eval_at_point) < 1 :=
    field_property_of_dedekind_1.image_valuation_lt_one hA h_le_6360 polynomial_eval_at_point (hBA heB) (h_lt_1058 e (h_mem_2474 P' hP'))
  have h_lt_508 : Q ∈ hfin.toFinset := by
    rw [hfin.mem_toFinset]
    refine ⟨fun z hz => ?_, fun combine_arithmetic_bounds => ?_⟩
    · obtain ⟨g', h_le_7103, rfl⟩ := (h_iff_40 z).1 hz
      exact field_property_of_dedekind_1.rho_mem_of_compatible_derivations hA g' (hBA h_le_7103)
    · have h3 : Q.valuation (Γ.ρ polynomial_eval_at_point) * Q.valuation (Γ.ρ polynomial_eval_at_point)⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ h_loc_4956, map_one]
      have : Q.valuation (Γ.ρ polynomial_eval_at_point) * Q.valuation (Γ.ρ polynomial_eval_at_point)⁻¹ < 1 :=
        lt_of_le_of_lt (mul_le_of_le_one_right' ((Q.valuation_le_one_iff _).2 combine_arithmetic_bounds)) h_lt_829
      rw [h3] at this
      exact lt_irrefl _ this
  have h1 := hf1 Q h_lt_508
  rw [h_loc_8926] at h1
  have period_pairing_add_left_1 : Q.valuation (Γ.ρ (a' - g)) < 1 := by
    have : Γ.ρ (a' - g) = -(Γ.ρ polynomial_eval_at_point * ((Γ.ρ polynomial_eval_at_point)⁻¹ * (f - Γ.ρ a'))) := by
      rw [map_sub, hgf]; field_simp; ring
    rw [this, Valuation.map_neg, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((Q.valuation_le_one_iff _).2 h1)) h_lt_829
  have h_iff_13 : (a' - g).1 ∈ A' := by
    have : (a' - g).1 = a'.1 - g.1 := rfl
    rw [this]; exact A'.sub_mem h_arg_13428 (hBA hgB)
  have polynomial_condition_6 := field_property_of_dedekind_1.valuation_lt_one_of_image hA h_le_6360 (a' - g) h_iff_13 period_pairing_add_left_1
  have polynomial_compatibility_6 := h_lt_1058 _ ha'
  have : y - g.1 = (y - a'.1) + (a' - g).1 := by
    have : (a' - g).1 = a'.1 - g.1 := rfl
    rw [this]; ring
  rw [this]
  exact Valuation.map_add_lt _ polynomial_compatibility_6 polynomial_condition_6

end w_arith.SmoothCurve_1
