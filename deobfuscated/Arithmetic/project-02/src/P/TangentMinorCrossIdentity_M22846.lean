import P.DegreeNonnegOfEffective_M17132

noncomputable section
namespace w_arith.EffectiveForm_1.PolynomialIndependence_5
open IntermediateFieldIndependence_2 IntermediateField FiniteSupportSpan GeneratorIndependence
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K] (L : Bou_101)

omit [IsCurveFunctionField k K] in
theorem support_partial_degree_add (A B : CartierDivisor k K) : (A + B).finrank_adjoin_le_card_of_galois_labels = A.finrank_adjoin_le_card_of_galois_labels + B.finrank_adjoin_le_card_of_galois_labels := by
  unfold CartierDivisor.finrank_adjoin_le_card_of_galois_labels; exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

omit [IsCurveFunctionField k K] in
theorem finrank_mono_of_finite {S T : Submodule k K} [FiniteDimensional k T] (h : S ≤ T) :
    Module.finrank k S ≤ Module.finrank k T :=
  LinearMap.finrank_le_finrank_of_injective (f := Submodule.inclusion h)
    (Submodule.inclusion_injective h)

include L

theorem tangent_minor_cross_identity {x y : K} (hP : intermediate_field_polynomial_condition_8) (hxc : ∀ c : k, x ≠ algebraMap k K c)
    (htop : adjoin k ({x, y} : Set K) = ⊤) (n : ℕ) (hN : Module.finrank k⟮x⟯ K ≤ n)
    (hy : frobenius_filtration_independence_bound k y ≤ n) (f : K) (D : ℕ) (hD : frobenius_filtration_independence_bound k f + (n + 1) ^ 2 ≤ D) :
    ∃ c c' : Fin (D + 1) × Fin (Module.finrank k⟮x⟯ K) → k,
      (∑ p, c' p • (x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ))) ≠ 0 ∧
      f = (∑ p, c p • (x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ))) /
        ∑ p, c' p • (x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ)) := by
  have hPl := hP k K
  obtain ⟨hrk, hpos⟩ := hPl.rank x hxc
  set N := Module.finrank k⟮x⟯ K with h_loc_22791
  have hN1 : 0 < N := by omega
  let v : Fin (D + 1) × Fin N → K := fun p => x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ)
  by_cases hf : f = 0
  · refine ⟨0, fun p => if p = (0, ⟨0, hN1⟩) then 1 else 0, ?_, ?_⟩
    · simp
    · simp [hf]
  obtain ⟨determinant_product_equations, h_le_6491, h_arg_13692, hxE⟩ := (hPl.le x (frobenius_filtration_independence_bound k x)).mp le_rfl
  obtain ⟨Con_100, h_arg_12055, h_arg_1802, h_loc_18099⟩ := (hPl.le y (frobenius_filtration_independence_bound k y)).mp le_rfl
  obtain ⟨valuation_subring_tuple_condition, h_ne_zero_30, h_arg_12925, hfE⟩ := (hPl.le f (frobenius_filtration_independence_bound k f)).mp le_rfl
  have h_loc_21629 := degree_nonneg_of_effective determinant_product_equations h_le_6491
  have h_loc_17479 := degree_nonneg_of_effective Con_100 h_arg_12055
  have h_loc_23606 := degree_nonneg_of_effective valuation_subring_tuple_condition h_ne_zero_30
  let E : CartierDivisor k K := (D : ℤ) • determinant_product_equations + ((N : ℤ) - 1) • Con_100 + valuation_subring_tuple_condition
  have h_loc_13957 : E.finrank_adjoin_le_card_of_galois_labels = (D : ℤ) * determinant_product_equations.finrank_adjoin_le_card_of_galois_labels + ((N : ℤ) - 1) * Con_100.finrank_adjoin_le_card_of_galois_labels + valuation_subring_tuple_condition.finrank_adjoin_le_card_of_galois_labels := by
    simp only [E]; rw [support_partial_degree_add, derivation_functional_linear]
  have h_loc_5202 : ∀ P, E P = (D : ℤ) * determinant_product_equations P + ((N : ℤ) - 1) * Con_100 P + valuation_subring_tuple_condition P := by
    intro P; simp [E]
  have a3 : ∀ P, 0 ≤ valuation_subring_tuple_condition P := fun P => by simpa using Finsupp.le_def.mp h_ne_zero_30 P
  have mono : ∀ (p : Fin (D + 1) × Fin N) (P : Place_1 k K),
      P.finrank_le_sum_local_contributions (-((D : ℤ) * determinant_product_equations P + ((N : ℤ) - 1) * Con_100 P)) (v p) := by
    intro p P
    have hx := (L.algebraic_extension_condition_1 k K determinant_product_equations x).mp hxE P
    have hy' := (L.algebraic_extension_condition_1 k K Con_100 y).mp h_loc_18099 P
    have h1 := place_bound_const_mul L (local_bound_pow L hx p.1) (local_bound_pow L hy' p.2)
    apply place_order_antitone L h1
    have a1 : 0 ≤ determinant_product_equations P := by simpa using Finsupp.le_def.mp h_le_6491 P
    have a2 : 0 ≤ Con_100 P := by simpa using Finsupp.le_def.mp h_arg_12055 P
    have evr_100 : ((p.1 : ℕ) : ℤ) ≤ D := by have := p.1.2; omega
    have blm_100 : ((p.2 : ℕ) : ℤ) ≤ (N : ℤ) - 1 := by have := p.2.2; omega
    nlinarith
  let V := Submodule.span k (Set.range v)
  have h_loc_15241 : V ≤ galois_double_theta_translate k E := by
    rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    rw [SetLike.mem_coe, L.algebraic_extension_condition_1 k K]
    intro P
    exact place_order_antitone L (mono p P) (by rw [h_loc_5202]; linarith [a3 P])
  let W := V.map (LinearMap.mulLeft k f)
  have h_le_3977 : W ≤ galois_double_theta_translate k E := by
    rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply, L.algebraic_extension_condition_1 k K]
    intro P
    have := place_bound_const_mul L ((L.algebraic_extension_condition_1 k K valuation_subring_tuple_condition f).mp hfE P) (mono p P)
    exact place_order_antitone L this (by rw [h_loc_5202]; linarith)
  haveI := L.field_algebra_condition_18 k K E
  have hli : LinearIndependent k v := (linear_independent_pow_mul_pow L hxc htop).comp
    (fun p : Fin (D + 1) × Fin N => ((p.1 : ℕ), p.2))
    (by intro a b h; simp only [Prod.mk.injEq] at h; exact Prod.ext (Fin.ext h.1) h.2)
  have hV : Module.finrank k V = (D + 1) * N := by
    rw [finrank_span_eq_card hli]; simp
  haveI : FiniteDimensional k V := Submodule.finiteDimensional_of_le h_loc_15241
  have hW : Module.finrank k W = (D + 1) * N := by
    rw [← hV]
    exact (LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective _ (mul_right_injective₀ hf) V)).symm
  haveI : FiniteDimensional k W := Submodule.finiteDimensional_of_le h_le_3977
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq V W
  have hsup : Module.finrank k ↥(V ⊔ W) ≤ Module.finrank k (galois_double_theta_translate k E) :=
    finrank_mono_of_finite (sup_le h_loc_15241 h_le_3977)
  have h_loc_1940 : 0 ≤ E.finrank_adjoin_le_card_of_galois_labels := by
    rw [h_loc_13957]
    have : (0 : ℤ) ≤ (N : ℤ) - 1 := by omega
    positivity
  have hdim := L.field_algebra_condition_13 k K E h_loc_1940
  have hinf : V ⊓ W ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hsum
    rw [h_loc_13957] at hdim
    have c1 : determinant_product_equations.finrank_adjoin_le_card_of_galois_labels ≤ N := by omega
    have c2 : Con_100.finrank_adjoin_le_card_of_galois_labels ≤ n := by omega
    have curve_point_vanishing_of_fiber_hypotheses : (N : ℤ) ≤ n := by exact_mod_cast hN
    have integer_ring_criterion_of_saturation : valuation_subring_tuple_condition.finrank_adjoin_le_card_of_galois_labels + ((n : ℤ) + 1) ^ 2 ≤ D := by
      have : (frobenius_filtration_independence_bound k f : ℤ) + ((n : ℤ) + 1) ^ 2 ≤ D := by exact_mod_cast hD
      linarith
    have curve_point_bound_of_auxiliary_bounds : (((D + 1) * N : ℕ) : ℤ) + ((D + 1) * N : ℕ) ≤ Module.finrank k (galois_double_theta_translate k E) := by
      have := hsup; omega
    push_cast at curve_point_bound_of_auxiliary_bounds
    nlinarith
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
  obtain ⟨hwV, h_loc_7434⟩ := Submodule.mem_inf.mp hw
  obtain ⟨u, hu, hfu⟩ := Submodule.mem_map.mp h_loc_7434
  rw [LinearMap.mulLeft_apply] at hfu
  have hu0 : u ≠ 0 := by rintro rfl; rw [mul_zero] at hfu; exact hw0 hfu.symm
  obtain ⟨c', hc'⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hu
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hwV
  refine ⟨c, c', ?_, ?_⟩
  · show ∑ p, c' p • v p ≠ 0
    rw [hc']; exact hu0
  · show f = (∑ p, c p • v p) / ∑ p, c' p • v p
    rw [hc, hc', ← hfu, mul_div_cancel_right₀ f hu0]

end w_arith.EffectiveForm_1.PolynomialIndependence_5
