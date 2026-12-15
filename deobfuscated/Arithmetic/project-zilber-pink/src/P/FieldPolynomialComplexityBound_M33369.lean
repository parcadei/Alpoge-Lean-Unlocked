import P.PeriodVariationOfDifferentiability_M15758
import P.ExistsCombinedThetaData_M84038
import P.ComputableMatrixSizeBound_M43173
import P.FiniteOrderSymmetricPhase_M16447
import P.AnalyticOnNhdValue_M80089
import P.ExtendAlgebraicallyIndependentCoordina_M80863
import P.ValuationReductionInTower_M27034
import P.FiniteMatrixEstimateHolds_M02584

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix

open ArithmeticAnalysis Filter Topology

variable {g N M R : ℕ} {F : Set (Matrix (Fin g) (Fin g) ℂ)}

theorem MatrixReductionDomain.field_polynomial_complexity_bound (hP : local_factor_finite_matrix_condition) (hA : prescribed_local_factors_of_siegel_steps) (hC : exists_congruent_nonzero_automorphic_value) (hB : derivation_tuple_condition)
    (hE : finite_matrix_estimate_6) (h : MatrixReductionDomain N R F) (hR : R ≠ 0) (hM : M ≠ 0) (h₄ : 4 ∣ N) (hN : N ∣ M) :
    uniform_dimension_bound_2 g N M (cone_polynomial_complexity_bound (three_parameter_matrix_size_bound g M R)) := by
  have h₂ : Even M := even_iff_two_dvd.2 ((show 2 ∣ 4 by norm_num).trans (h₄.trans hN))
  refine theta_product_of_orbit_approximation hP hC hM (h₄.trans hN) fun L _ _ i Ω l χ u w α β h_mem_2487 hχ hα hu hw => ?_
  have ha : congruent_mod_valuation M (torsion_card_le_degree_pow M l) 0 := level_zero_iff_exists_torsion.2 ⟨l, rfl⟩
  obtain ⟨S, _, δ, card, mod, all⟩ := exists_bounded_phased_congruence_family hP hM h₂ hN ha χ
  have red : ∀ Ω, Adj_101 Ω → ∃ s ξ, exists_pos_period_on M ξ ∈ F ∧ ∃ c : ℂ, c ≠ 0 ∧
      theta_coordinate_products N M (torsion_card_le_degree_pow M l) χ (exists_glued_residue_data Ω) = c • theta_coordinate_products N M (torsion_card_le_degree_pow M l) χ ((δ s).phased_period_coordinate (exists_pos_period_on M ξ)) := fun Ω h_mem_2487 => by
    obtain ⟨Ω', hF, st⟩ := h.reduce Ω h_mem_2487
    obtain ⟨γ, h₁, h₃⟩ := hA g Ω Ω' h_mem_2487 st
    obtain ⟨s, hs⟩ := all γ h₁
    obtain ⟨ξ, rfl⟩ := exists_period_of_symmetric hM (h.exi_130 _ hF).1
    exact ⟨s, ξ, hF, hs _ (h.exi_130 _ hF) ▸ h₃.theta_coordinate_products_transform hP h_mem_2487 (h.exi_130 _ hF)⟩
  have back : ∀ s Ω', Adj_101 Ω' → ∃ Ω, Adj_101 Ω ∧ ∃ c : ℂ, c ≠ 0 ∧
      theta_coordinate_products N M (torsion_card_le_degree_pow M l) χ ((δ s).phased_period_coordinate Ω') = c • theta_coordinate_products N M (torsion_card_le_degree_pow M l) χ (exists_glued_residue_data Ω) := fun s Ω' h' => by
    obtain ⟨Ω, h₁, h₃⟩ := (mod s).2 Ω' h'
    obtain ⟨c, hc, e⟩ := h₃.theta_coordinate_products_transform (N := N) (a := torsion_card_le_degree_pow M l) (χ := χ) hP h₁ h'
    exact ⟨Ω, h₁, c⁻¹, inv_ne_zero hc, by rw [e, inv_smul_smul₀ hc]⟩
  let X : System (Sym2 (Fin g)) (matrix_level_data g N M) S (three_parameter_matrix_size_bound g M R) :=
    { domain := {ξ | Adj_101 (exists_pos_period_on M ξ)}
      reduced := {ξ | exists_pos_period_on M ξ ∈ F}
      value := fun s ξ => theta_coordinate_products N M (torsion_card_le_degree_pow M l) χ ((δ s).phased_period_coordinate (exists_pos_period_on M ξ))
      pos := by unfold three_parameter_matrix_size_bound; positivity
      card_sym_square_le := by
        rw [Sym2.card, Fintype.card_fin]
        exact (Nat.choose_le_pow _ _).trans (Nat.le_add_left _ _)
      finite_and_card_torsion_phase_le := card.trans (by unfold three_parameter_matrix_size_bound; omega)
      isOpen := is_open_period_locus
      isPreconnected := preconnected_period_domain
      differential_identity := fun ξ hξ => h.exi_130 _ hξ
      sub_add_mem_lattice_of_weierstrass_eq := fun ξ hξ t ht => orbit_approximation_add hξ ht
      exists_bound_on_forms := fun s i => (phased_period_coordinate_products hP hE hM h₂ hN ha i).mono (by unfold three_parameter_matrix_size_bound; omega)
      conjugate := fun s s' ξ hξ => by
        obtain ⟨Ω, h₁, c, hc, e⟩ := back s _ hξ
        obtain ⟨Ω', h₃, h₅⟩ := (mod s').1 Ω h₁
        obtain ⟨d, hd, e'⟩ := h₅.theta_coordinate_products_transform (N := N) (a := torsion_card_le_degree_pow M l) (χ := χ) hP h₁ h₃
        obtain ⟨coordinate_values, rfl⟩ := exists_period_of_symmetric hM h₃.1
        exact ⟨coordinate_values, h₃, c * d, mul_ne_zero hc hd, by rw [e, e', smul_smul]⟩
      reduce := fun s ξ hξ => by
        obtain ⟨Ω, h₁, c, hc, e⟩ := back s _ hξ
        obtain ⟨s', coordinate_values, h₃, d, hd, e'⟩ := red Ω h₁
        exact ⟨s', coordinate_values, h₃, c * d, mul_ne_zero hc hd, by rw [e, e', smul_smul]⟩
      lower := fun ξ hξ t ht => by
        have k := (h.reciprocal_radius_condition _ hξ).shift hR (B := three_parameter_matrix_size_bound g M R) (by unfold three_parameter_matrix_size_bound; omega) ht
        refine ⟨k.exists_combined_theta_data (by positivity), fun s => (norm_theta_product_le_degree_bound hB hM hR k).trans ?_⟩
        refine (le_mul_of_one_le_right (Nat.cast_nonneg _)
          (h.theta_product_dimension_estimate (a := torsion_card_le_degree_pow M l) (χ := χ) (γ := δ s) hP hM h₂ hN hξ)).trans ?_
        rw [← mul_assoc, mul_comm (iterated_degree_bound g M R : ℝ)]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact_mod_cast show 2 ^ matrix_dimension g * iterated_degree_bound g M R ≤ three_parameter_matrix_size_bound g M R by unfold three_parameter_matrix_size_bound; omega }
  have hNM := Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hN
  have hb : M ^ (2 * g * (g + 2)) ≤ three_parameter_matrix_size_bound g M R := by unfold three_parameter_matrix_size_bound; omega
  obtain ⟨s, ξ, hξ, e⟩ := red Ω h_mem_2487
  refine finite_number_field_principle _ _ _ _ _ _ X (.inr ∘ .inr) (.inr ∘ .inl) (le_trans ?_ hb) (le_trans ?_ hb)
    (fun s ξ hξ c v hd => ?_) (fun b s ε hε => ?_) L i u w _ ⟨s, ξ, h.exi_130 _ hξ, e⟩ α β hα hu hw
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_option]
    calc (N ^ g * N ^ g) ^ (g + 1) * (M ^ g * M ^ g) ≤ (M ^ g * M ^ g) ^ (g + 1) * (M ^ g * M ^ g) := by gcongr
      _ = _ := by ring
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_add]
    exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hM) (by nlinarith)
  · have line : DifferentiableAt ℂ (fun t : ℂ => ξ + t • v) 0 := by fun_prop
    have mab_100 : ∀ᶠ t : ℂ in 𝓝 0, Adj_101 (exists_pos_period_on M (ξ + t • v)) :=
      line.continuousAt.eventually (is_open_period_locus.mem_nhds (by simpa using h.exi_130 _ hξ))
    refine eq_zero_of_period_zero hM (h.period_variation_of_differentiability (a := torsion_card_le_degree_pow M l) (χ := χ) (γ := δ s) (c := c)
      hP hM h₂ hN hξ (period_matrix_is_symm v)
      (by simpa only [period_map_affine] using mab_100) (fun b => ?_)
      (h.theta_coordinate_products_ne_zero hP hA hC hM h₂ hN (h.exi_130 _ hξ)) fun j => by simp only [← period_map_affine]; exact hd j)
    have ana_103 := (hE g M b none).choose_spec.1.analytic_on_nhd_value is_open_period_locus _ mab_100.self_of_nhds
    refine (ana_103.differentiableAt.comp 0 line).congr_of_eventuallyEq (mab_100.mono fun t ht => ?_)
    simp only [← period_map_affine, Function.comp_apply, Option.elim, one_mul, (hP g _ ht _).1]
  · obtain ⟨r, hr⟩ := h.theta_coordinate_norm_comparison (a := torsion_card_le_degree_pow M l) (γ := δ s) hP hB hR hM h₂ hN hχ hε
    obtain ⟨K, k₁, k₂, k₃⟩ := h.compact r
    exact ⟨_, compact_preimage_period_matrix hM k₁, fun ξ hξ => k₂ _ hξ,
      fun ξ hξ => h.theta_coordinate_products_ne_zero hP hA hC hM h₂ hN (k₂ _ hξ), fun ξ hξ k => k₃ _ hξ (hr _ hξ b k)⟩

theorem exists_computable_polynomial_bounds : generic_point_arithmetic_polynomial_condition := by
  obtain ⟨N, R, h₁, h₂, h⟩ := valuation_reduction_in_tower
  refine ⟨N, fun g M => cone_polynomial_complexity_bound (three_parameter_matrix_size_bound g M (R g)), h₁, computable_polynomial_complexity.comp
    (computable_matrix_size_bound_1 Computable.fst Computable.snd (h₂.comp Computable.fst)), fun g => ?_⟩
  obtain ⟨h₃, h₄, h₅, F, hF⟩ := h g
  exact ⟨h₃, h₄, hF.matrix_condition_of_reduction_domain finite_matrix_principle_2 finite_matrix_principle_1 h₃, fun M hM hN =>
    hF.field_polynomial_complexity_bound finite_matrix_principle_2 finite_matrix_principle_1 exists_congruent_automorphic_nonzero derivation_tuple_condition_holds finite_matrix_estimate_holds h₅ hM
      ((show 4 ∣ 8 by norm_num).trans h₄) hN⟩

end NumberFieldEmbeddings_1
