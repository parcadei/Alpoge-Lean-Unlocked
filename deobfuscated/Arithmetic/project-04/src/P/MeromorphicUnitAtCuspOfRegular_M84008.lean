import P.ExistsValuationAdaptedCoordinates_M66415

noncomputable section

open Filter

namespace w_arith.PolynomialLinearAlgebra_1.Core

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private lemma separated_basis_nat_smul (hM : meromorphic_differential_condition) {U : BoundaryClosedFlags X n} (hU : U.radial_contraction_condition) {B : X → ℝ}
    (hB : U.SeparatedBasisData B) (m : ℕ) : U.SeparatedBasisData ((m : ℝ) • B) := by
  obtain ⟨-, -, -, -, -, h0, -, log_height_add_le_of_finrank_le, -⟩ := hM n X U hU
  induction m with
  | zero => simpa using h0
  | succ m ih => simpa [add_smul] using log_height_add_le_of_finrank_le _ _ ih hB

private lemma regular_add_nat_smul (hM : meromorphic_differential_condition) {U : BoundaryClosedFlags X n} (hU : U.radial_contraction_condition)
    {φ χ : X → ℝ} (hφ : U.regular_real_function φ) (hχ : U.regular_real_function χ) (m : ℕ) : U.regular_real_function (φ + (m : ℝ) • χ) := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨C, C', hC, hC', rfl⟩ := hχ
  have log_height_add_le_of_finrank_le := (hM n X U hU).2.2.2.2.2.2.2.1
  refine ⟨B + (m : ℝ) • C, B' + (m : ℝ) • C', log_height_add_le_of_finrank_le _ _ hB (separated_basis_nat_smul hM hU hC m),
    log_height_add_le_of_finrank_le _ _ hB' (separated_basis_nat_smul hM hU hC' m), ?_⟩
  rw [smul_sub]
  abel

private lemma meromorphic_unit_at_cusp_of_regular {U : BoundaryClosedFlags X n} {φ : X → ℝ} (h : U.regular_real_function φ) : U.IsMeromorphicUnitAtCusp φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private lemma regular_function_restrict (hC : mv_polynomial_absolute_value_condition_2) {U V : BoundaryClosedFlags X n} {J : X → ℂ} (hU : U.radial_contraction_and_connected)
    (hV : U.has_unit_multiplier V J) {φ : X → ℝ} (h : U.regular_real_function φ) : V.regular_real_function φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  obtain ⟨-, hme_109, -⟩ := hC n X U V J hU hV
  exact ⟨B, B', hme_109 B hB, hme_109 B' hB', rfl⟩

private lemma meromorphic_unit_at_cusp_transfer (hC : mv_polynomial_absolute_value_condition_2) {U V : BoundaryClosedFlags X n} {J : X → ℂ} (hU : U.radial_contraction_and_connected)
    (hV : U.has_unit_multiplier V J) {φ : X → ℝ} (h : U.IsMeromorphicUnitAtCusp φ) : V.IsMeromorphicUnitAtCusp φ :=
  (hC n X U V J hU hV).2.2.1 φ h

private lemma domain_subset_of_unit_multiplier {U V : BoundaryClosedFlags X n} {J : X → ℂ} (hV : U.has_unit_multiplier V J) : V.Ω ⊆ U.Ω := by
  obtain ⟨-, -, ⟨h, -, h_mem_2487, -⟩, -⟩ := hV
  rw [h_mem_2487]
  exact fun x hx => hx.1

private lemma differentiable_chart_coordinate (hM : meromorphic_differential_condition) {U V : BoundaryClosedFlags X n} {J : X → ℂ} (hU : U.radial_contraction_condition)
    (hV : U.has_unit_multiplier V J) (l : Fin n) : V.is_differentiable_function fun x => U.p x l := by
  have h := (hM n X U hU).1 (MvPolynomial.X l)
  simp only [MvPolynomial.eval_X] at h
  exact hV.2.2.2.1 _ h

private lemma flag_functional_nonneg (hH : valued_extension_condition_1.finrank_span_pow_bound_by_trdeg) {W : BoundaryClosedFlags X (n + 1)} (hW : W.radial_contraction_condition) {φ ψ : X → ℝ}
    (hφ : W.IsMeromorphicUnitAtCusp φ) (hψ : W.IsMeromorphicUnitAtCusp ψ)
    (h_exists_106 : ∃ᶠ l in exists_finite_coordinates_of_rel_prime n, (W.exists_branched_fibers_and_pullback l).residue_degree_eq_finrank_of_surjective ψ ≤ 2 * (W.exists_branched_fibers_and_pullback l).residue_degree_eq_finrank_of_surjective φ) :
    0 ≤ W.flag_functional (φ - (1 / 2 : ℝ) • ψ) := by
  obtain ⟨h_loc_23921, -⟩ := hH n X W hW
  have hφ' := h_loc_23921 φ hφ
  have hψ' := h_loc_23921 ψ hψ
  obtain ⟨l, hl, hlφ, h_arg_2491⟩ := (h_exists_106.and_eventually (hφ'.1.and hψ'.1)).exists
  have hneg : W.IsMeromorphicUnitAtCusp ((-(1 / 2 : ℝ)) • ψ) := Submodule.smul_mem _ _ hψ
  rw [sub_eq_add_neg, ← neg_smul, hφ'.2.2 _ hneg, hψ'.2.1]
  rw [hlφ, h_arg_2491] at hl
  linarith

theorem submodule_differential_bound : directional_valuation_data_of_duality := by
  intro h_loc_2020 hE backward_orbit_weight h_arg_10950 h_arg_286 n c μ t i X _ A U ψ W L hB hW hWU hWp hψ hL hμ ht h_loc_17748 η hη
  obtain ⟨Λ, h_arg_9361⟩ : ∃ Λ : A.IterateUpperBound i → ℝ, Λ = L - (1 / 2 : ℝ) • (ψ ∘ A.proj i) + (1 / t : ℝ) • W.α := ⟨_, rfl⟩
  have h_loc_6282 : W.SeparatedBasisData W.α := (h_loc_2020.germ_control_of_bounded_norm (n + 1) _ W hW.1).2.2.2.2.2.2.1
  have h_le_7039 : W.IsMeromorphicUnitAtCusp L := meromorphic_unit_at_cusp_of_regular hL
  have hΛ : W.IsMeromorphicUnitAtCusp Λ := by
    rw [h_arg_9361]
    exact Submodule.add_mem _ (Submodule.sub_mem _ h_le_7039 (Submodule.smul_mem _ _ hψ))
      (Submodule.smul_mem _ _ (Submodule.subset_span h_loc_6282))
  obtain ⟨r, x, h_inj_137, hxW, h_arg_9678, hσ⟩ := h_arg_10950 n c μ t _ W Λ hW hΛ hμ ht h_loc_17748
  obtain ⟨V, χ, hWV, h_loc_13578, hχ, ring_hom_ext_of_surjective_mod, hdim⟩ := h_arg_286 n r _ W x hW h_inj_137 hxW
  have hV : V.radial_contraction_and_connected := (h_loc_2020.change (n + 1) _ W V 1 hW hWV).1
  have h_loc_24897 : V.regular_real_function (L + (μ : ℝ) • χ) :=
    regular_add_nat_smul h_loc_2020.germ_control_of_bounded_norm hV.1 (regular_function_restrict h_loc_2020.change hW hWV hL) hχ μ
  have h_loc_2254 : ∀ j (h : i ≤ j), W.Isc_100 (A.con_101 h) ((A.N j).relIndex (A.N i)) :=
    fun j h => ((backward_orbit_weight X A j).2.2.2.2.2 i h).2.2 (n + 1) W
  by_cases hfr : ∃ᶠ j in atTop, ∃ h : i ≤ j,
      η * (A.N j).relIndex (A.N i) ≤ (dim ((V.pull (A.con_101 h)).derivation_coordinate_valuation ((L + (μ : ℝ) • χ) ∘ A.con_101 h)) : ℝ)
  · exfalso
    have h_mem_661 : V.IsMeromorphicUnitAtCusp (ψ ∘ A.proj i) := meromorphic_unit_at_cusp_transfer h_loc_2020.change hW hWV hψ
    have hβ : V.IsMeromorphicUnitAtCusp (L + (μ : ℝ) • χ - (1 / 2 : ℝ) • (ψ ∘ A.proj i)) :=
      Submodule.sub_mem _ (meromorphic_unit_at_cusp_of_regular h_loc_24897) (Submodule.smul_mem _ _ h_mem_661)
    have h_inj_35 : 0 < (A.N i).index := (backward_orbit_weight X A i).1
    have h_le_1675 : ∀ V' J, V.has_unit_multiplier V' J → 0 ≤ V'.flag_functional (L + (μ : ℝ) • χ - (1 / 2 : ℝ) • (ψ ∘ A.proj i)) := by
      intro V' J h_loc_6616
      obtain ⟨hV', -, -, h_arg_8218⟩ := h_loc_2020.change (n + 1) _ V V' J hV h_loc_6616
      have h_loc_10129 : V'.regular_real_function (L + (μ : ℝ) • χ) := regular_function_restrict h_loc_2020.change hV h_loc_6616 h_loc_24897
      have h_mem_662 : V'.IsMeromorphicUnitAtCusp (ψ ∘ A.proj i) := meromorphic_unit_at_cusp_transfer h_loc_2020.change hV h_loc_6616 h_mem_661
      refine flag_functional_nonneg hE.submodule_condition_of_data hV'.1 (meromorphic_unit_at_cusp_of_regular h_loc_10129) h_mem_662 ?_
      have hmaps : Set.MapsTo (A.proj i) V'.Ω U.Ω :=
        fun y hy => hWU (domain_subset_of_unit_multiplier hWV (domain_subset_of_unit_multiplier h_loc_6616 hy))
      have orbit_height : ∀ l, V'.is_differentiable_function fun y => U.p (A.proj i y) l := by
        intro l
        have h := differentiable_chart_coordinate h_loc_2020.germ_control_of_bounded_norm hV.1 h_loc_6616 l
        simpa [h_loc_13578, hWp] using h
      refine hB i n V' (L + (μ : ℝ) • χ) (η / (A.N i).index) hV' hmaps orbit_height h_loc_10129 (by positivity) ?_
      refine hfr.mono fun j ⟨h, hj⟩ => ⟨h, ?_⟩
      have h_loc_23779 : V.Isc_100 (A.con_101 h) ((A.N j).relIndex (A.N i)) :=
        ((h_loc_2020.change (n + 1) _ W V 1 hW hWV).2.2.2 _ (A.con_101 h) _ (h_loc_2254 j h)).1
      have hcont : ContinuousOn ((L + (μ : ℝ) • χ) ∘ A.con_101 h) (A.con_101 h ⁻¹' V.Ω) :=
        ((h_loc_2020.germ_control_of_bounded_norm (n + 1) _ V hV.1).2.2.2.2.2.2.2.2 _ (meromorphic_unit_at_cusp_of_regular h_loc_24897)).1.comp
          ((backward_orbit_weight X A j).2.2.2.2.2 i h).2.1.continuous.continuousOn fun _ hz => hz
      rw [((h_arg_8218 _ (A.con_101 h) _ h_loc_23779).2.2.2.2 _ hcont).2.2.2]
      have hidx : ((A.N j).index : ℝ) = (A.N j).relIndex (A.N i) * (A.N i).index := by
        exact_mod_cast (Subgroup.relIndex_mul_index (A.anti h)).symm
      have hI : ((A.N i).index : ℝ) ≠ 0 := by positivity
      rw [hidx, show η / (A.N i).index * ((A.N j).relIndex (A.N i) * (A.N i).index : ℝ) =
        η * (A.N j).relIndex (A.N i) by field_simp]
      exact hj
    obtain ⟨k, hk, g, hg, hg0⟩ := hE.dual n _ V _ hV hβ (Or.inr h_le_1675) (1 / t) (by positivity)
    have h_loc_13645 : V.α = W.α := by
      funext y
      simp only [BoundaryClosedFlags.α, h_loc_13578]
    have h_loc_24996 : (k : ℝ) • (L + (μ : ℝ) • χ - (1 / 2 : ℝ) • (ψ ∘ A.proj i) + (1 / t : ℝ) • V.α) =
        (k : ℝ) • Λ + ((k * μ : ℕ) : ℝ) • χ := by
      rw [h_loc_13645, h_arg_9361]
      funext y
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
      ring
    rw [h_loc_24996] at hg
    obtain ⟨g', hg', hgg', h_mem_816⟩ := ring_hom_ext_of_surjective_mod ((k : ℝ) • Λ) (k * μ) (Submodule.smul_mem _ _ hΛ) g hg
    have h_loc_14425 : g' = 0 := hσ k hk g' hg' h_mem_816
    apply hg0
    funext y
    by_cases hy : y ∈ V.Ω
    · rw [← hgg' hy, h_loc_14425]
    · exact hg.2.1 y hy
  · rw [not_frequently] at hfr
    filter_upwards [hfr] with j hj h
    have hj' : (dim ((V.pull (A.con_101 h)).derivation_coordinate_valuation ((L + (μ : ℝ) • χ) ∘ A.con_101 h)) : ℝ) <
        η * (A.N j).relIndex (A.N i) := by
      by_contra hc
      exact hj ⟨h, not_lt.mp hc⟩
    have hd := hdim (A.IterateUpperBound j) (A.con_101 h) ((A.N j).relIndex (A.N i)) μ L (h_loc_2254 j h) h_le_7039
    have hd' : (dim ((W.pull (A.con_101 h)).derivation_coordinate_valuation (L ∘ A.con_101 h)) : ℝ) ≤
        dim ((V.pull (A.con_101 h)).derivation_coordinate_valuation ((L + (μ : ℝ) • χ) ∘ A.con_101 h)) +
          r * ((A.N j).relIndex (A.N i) * (μ + n).choose (n + 1)) := by
      exact_mod_cast hd
    have hvol : W.compact_chart_density_gluing (Λ + (c / t : ℝ) • W.α) =
        W.compact_chart_density_gluing (L - (1 / 2 : ℝ) • (ψ ∘ A.proj i) + ((c + 1) / t : ℝ) • W.α) := by
      rw [h_arg_9361]
      congr 1
      funext y
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hvol] at h_arg_9678
    have hP : (0 : ℝ) < (μ : ℝ) ^ (n + 1) := by positivity
    have h1 : 0 ≤ ((A.N j).relIndex (A.N i) : ℝ) * (μ + n).choose (n + 1) / (μ : ℝ) ^ (n + 1) := by positivity
    have key : (r : ℝ) * ((A.N j).relIndex (A.N i) * (μ + n).choose (n + 1)) ≤
        (A.N j).relIndex (A.N i) * ((μ + n).choose (n + 1) / (μ : ℝ) ^ (n + 1) *
          W.compact_chart_density_gluing (L - (1 / 2 : ℝ) • (ψ ∘ A.proj i) + ((c + 1) / t : ℝ) • W.α)) := by
      calc (r : ℝ) * ((A.N j).relIndex (A.N i) * (μ + n).choose (n + 1))
          = ((A.N j).relIndex (A.N i) : ℝ) * (μ + n).choose (n + 1) / (μ : ℝ) ^ (n + 1) *
              (r * (μ : ℝ) ^ (n + 1)) := by
            field_simp
        _ ≤ ((A.N j).relIndex (A.N i) : ℝ) * (μ + n).choose (n + 1) / (μ : ℝ) ^ (n + 1) *
            W.compact_chart_density_gluing (L - (1 / 2 : ℝ) • (ψ ∘ A.proj i) + ((c + 1) / t : ℝ) • W.α) := by
            gcongr
        _ = _ := by ring
    nlinarith [hd', hj', key]

end w_arith.PolynomialLinearAlgebra_1.Core
