import P.ExistsLipschitzRemainder_M70543
import P.FieldPolynomialComplexityBound_M33369

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix Complex w_arith.AbelianHeights_1 NumberField Module MvPolynomial

variable {g M k : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

open ArithmeticAnalysis Filter Topology

private theorem exists_finite_congruence_representatives_1 {ι : Type} [Finite ι] {L : ℕ} (hL : L ≠ 0) (h₂ : Even L) {p : ι → V (Fin g)}
    (hp : ∀ x, congruent_mod_valuation L (p x) 0) : ∃ (S : Type) (_ : Fintype S) (δ : S → PhasedCongruenceEquiv (Fin g)), (∀ s, (δ s).torsion_phase_transformation) ∧
      ∀ γ : PhasedCongruenceEquiv (Fin g), γ.torsion_phase_transformation → ∃ s, ∀ Ω, Adj_101 Ω → ∀ x, γ.phased_period_coordinate Ω (p x) none = (δ s).phased_period_coordinate Ω (p x) none := by
  let Φ (γ : PhasedCongruenceEquiv (Fin g)) (x : ι) (Ω : {Ω : Matrix (Fin g) (Fin g) ℂ // Adj_101 Ω}) : ℂ := γ.phased_period_coordinate Ω (p x) none
  have fin : (Φ '' {γ | γ.torsion_phase_transformation}).Finite := by
    refine (Set.Finite.pi' fun _ : ι => Set.finite_range
      fun (q : FiniteRelationWitnesses (Fin g) L × Polynomial.nthRootsFinset (4 * L) (1 : ℂ))
        (Ω : {Ω : Matrix (Fin g) (Fin g) ℂ // Adj_101 Ω}) => q.2 * exists_glued_residue_data Ω.1 (field_range_le_of_ratios_generate q.1) none).subset ?_
    rintro _ ⟨γ, -, rfl⟩ x
    obtain ⟨b, η, hη, h⟩ := γ.exists_phase_of_congruence finite_matrix_principle_2 hL h₂ (hp x)
    exact ⟨(b, ⟨η, (Polynomial.mem_nthRootsFinset (by omega) 1).2 hη⟩), funext fun Ω => (h Ω Ω.2 none).symm⟩
  refine ⟨_, fin.fintype, fun s => s.2.choose, fun s => s.2.choose_spec.1, fun γ hγ => ⟨⟨Φ γ, γ, hγ, rfl⟩, ?_⟩⟩
  intro Ω h_mem_2487 x
  exact (congrFun (congrFun (Exists.choose_spec (⟨γ, hγ, rfl⟩ : Φ γ ∈ Φ '' {γ | γ.torsion_phase_transformation})).2 x) ⟨Ω, h_mem_2487⟩).symm

private theorem PhasedCongruenceEquiv.PrescribedLocalFactors.automorphic_norm_proportional_period {γ : PhasedCongruenceEquiv (Fin g)} {W : Matrix (Fin g) (Fin g) ℂ} (h : γ.PrescribedLocalFactors Ω W)
    (hW : Adj_101 W) : ∃ c : ℂ, c ≠ 0 ∧ ∀ a, EvenAutomorphicFunctionConditions Ω a = c * γ.phased_period_coordinate W a none := by
  obtain ⟨c, hc, h, -⟩ := h
  exact ⟨c, hc, fun a => by rw [h, PhasedCongruenceEquiv.phased_period_coordinate, (finite_matrix_principle_2 g W hW _).1, mul_assoc]⟩

private theorem phased_period_coordinates_proportional {γ δ : PhasedCongruenceEquiv (Fin g)} {W Z : Matrix (Fin g) (Fin g) ℂ} (h : γ.PrescribedLocalFactors Ω W)
    (hW : Adj_101 W) (h' : δ.PrescribedLocalFactors Ω Z) (int_109 : Adj_101 Z) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ a, γ.phased_period_coordinate W a none = c * δ.phased_period_coordinate Z a none := by
  obtain ⟨c, hc, e⟩ := h.automorphic_norm_proportional_period hW
  obtain ⟨d, hd, e'⟩ := h'.automorphic_norm_proportional_period int_109
  exact ⟨c⁻¹ * d, mul_ne_zero (inv_ne_zero hc) hd, fun a => by rw [mul_assoc, ← e', e, inv_mul_cancel_left₀ hc]⟩

private theorem PhasedCongruenceEquiv.phased_period_coordinate_eq_scaled_norm (γ : PhasedCongruenceEquiv (Fin g)) (hM : M ≠ 0) (h₂ : Even M) (b : FiniteRelationWitnesses (Fin g) M) :
    ∃ (a : FiniteRelationWitnesses (Fin g) M) (η : ℂ), ‖η‖ = 1 ∧ ∀ Ω, Adj_101 Ω → γ.phased_period_coordinate Ω (field_range_le_of_ratios_generate a) none = η * EvenAutomorphicFunctionConditions Ω (field_range_le_of_ratios_generate b) := by
  obtain ⟨a, ha⟩ := γ.exists_congruent_witness hM h₂ (relation_witness_congruent_zero hM dvd_rfl b)
  obtain ⟨η, hη, -, h⟩ := ha.residue_data_proportional finite_matrix_principle_2
  exact ⟨a, γ.phase (field_range_le_of_ratios_generate a) * η, by rw [norm_mul, γ.norm_phase_eq_one_1, hη, one_mul], fun Ω h_mem_2487 => by
    rw [PhasedCongruenceEquiv.phased_period_coordinate, h Ω h_mem_2487, (finite_matrix_principle_2 g Ω h_mem_2487 _).1, mul_assoc]⟩

private theorem PhasedCongruenceEquiv.phased_period_coordinate_mem_span (γ : PhasedCongruenceEquiv (Fin g)) {L : ℕ} (hL : L ≠ 0) (h₂ : Even L) {a : V (Fin g)}
    (ha : congruent_mod_valuation L a 0) : ∃ B, has_bounded_polynomial_representation_1 {ξ | Adj_101 (exists_pos_period_on L ξ)} B fun ξ => γ.phased_period_coordinate (exists_pos_period_on L ξ) a none := by
  obtain ⟨b, η, hη, h⟩ := γ.exists_phase_of_congruence finite_matrix_principle_2 hL h₂ ha
  refine ⟨_, ((finite_matrix_estimate_holds g L b none).mul_mem_add_filtration (isOfFinOrder_iff_pow_eq_one.2 ⟨4 * L, by omega, hη⟩)).congr
    fun ξ hξ => ?_⟩
  rw [h _ hξ, Option.elim, one_mul]

private theorem PhasedCongruenceEquiv.exists_character_congruence (γ : PhasedCongruenceEquiv (Fin g)) {χ : FiniteRelationWitnesses (Fin g) 2 → FiniteRelationWitnesses (Fin g) M} (hχ : relation_map_condition χ) :
    ∃ c, congruent_mod_valuation 2 (γ.map (field_range_le_of_ratios_generate (χ c))) (torsion_card_le_degree_pow 4 (1, 0)) := by
  obtain ⟨c, hc⟩ := hχ (γ.map.symm (torsion_card_le_degree_pow 4 (1, 0))) <| (γ.map_relation_iff _ _ _).1 <| by
    rw [Equiv.apply_symm_apply]
    exact (level_zero_iff_exists_torsion.2 ⟨_, rfl⟩).trans (γ.map_zero.integral_condition_of_dvd four_ne_zero (by norm_num)).symm
  exact ⟨c, by simpa only [Equiv.apply_symm_apply] using (γ.map_relation_iff _ _ _).2 hc⟩

theorem theta_coefficient_level_comparison (hL : matrix_dimension_bound_1 g ≤ M) (h₄ : 4 ∣ M) (hk : k ≠ 0) (r : FiniteRelationWitnesses (Fin g) (M * k)) :
    polynomial_dependence_on {d : Matrix (Fin g) (Fin g) ℂ × ℂˣ | Adj_101 d.1} (fun d a => d.2 * theta_coefficient M d.1 a)
      fun d => d.2 * theta_coefficient (M * k) d.1 r := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold matrix_dimension_bound_1; positivity) hL).ne'
  have h₂ : Even M := even_iff_two_dvd.2 ((show 2 ∣ 4 by norm_num).trans h₄)
  have analytic_at_of_local_condition : M * k ≠ 0 := mul_ne_zero hM hk
  have l₂ : Even (M * k) := h₂.mul_right k
  have p₁ (a : FiniteRelationWitnesses (Fin g) M) : congruent_mod_valuation (M * k) (field_range_le_of_ratios_generate a) 0 := relation_witness_congruent_zero analytic_at_of_local_condition (dvd_mul_right M k) a
  have p₂ (b : FiniteRelationWitnesses (Fin g) (M * k)) : congruent_mod_valuation (M * k) (field_range_le_of_ratios_generate b) 0 := relation_witness_congruent_zero analytic_at_of_local_condition dvd_rfl b
  obtain ⟨S, _, δ, mod, all⟩ := exists_finite_congruence_representatives_1 (p := Sum.elim field_range_le_of_ratios_generate field_range_le_of_ratios_generate) analytic_at_of_local_condition l₂ (Sum.rec p₁ p₂)
  obtain ⟨R, hR⟩ : ∃ R, R = 4 * (g + 1).factorial := ⟨_, rfl⟩
  have local_pair_relation : R ≠ 0 := by rw [hR]; positivity
  have im : ∀ Ω : Matrix (Fin g) (Fin g) ℂ, Med_100 Ω → matrix_tolerance_condition (2 / R) Ω := hR ▸ (reduced_period_matrix_domain g).reciprocal_radius_condition
  let X : ReducedFormFamily (Sym2 (Fin g)) (FiniteRelationWitnesses (Fin g) M) (FiniteRelationWitnesses (Fin g) (M * k)) S 1 :=
    { domain := {ξ | Adj_101 (exists_pos_period_on (M * k) ξ)}
      reduced := {ξ | Med_100 (exists_pos_period_on (M * k) ξ)}
      null := fun s ξ a => (δ s).phased_period_coordinate (exists_pos_period_on (M * k) ξ) (field_range_le_of_ratios_generate a) none
      form := fun s ξ b => (δ s).phased_period_coordinate (exists_pos_period_on (M * k) ξ) (field_range_le_of_ratios_generate b) none
      size := fun ξ => period_matrix_bound (exists_pos_period_on (M * k) ξ)
      isOpen := is_open_period_locus
      isPreconnected := preconnected_period_domain
      differential_identity := fun ξ hξ => Med_100.exi_130 hξ
      sub_add_mem_lattice_of_weierstrass_eq := fun ξ hξ t ht => orbit_approximation_add hξ ht
      null_phase_condition := fun s a => (δ s).phased_period_coordinate_mem_span analytic_at_of_local_condition l₂ (p₁ a)
      exists_bound_scaled_gram_form := fun s b => (δ s).phased_period_coordinate_mem_span analytic_at_of_local_condition l₂ (p₂ b)
      conjugate := fun s s' ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := (mod s).2 _ hξ
        obtain ⟨W, k₁, k₃⟩ := (mod s').1 Ω h₁
        obtain ⟨coordinate_values, rfl⟩ := exists_period_of_symmetric analytic_at_of_local_condition k₁.1
        obtain ⟨c, hc, e⟩ := phased_period_coordinates_proportional h₃ hξ k₃ k₁
        exact ⟨coordinate_values, k₁, c, hc, funext fun a => e _, funext fun b => by rw [pow_one]; exact e _⟩
      reduce := fun s ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := (mod s).2 _ hξ
        obtain ⟨W, k₁, k₂⟩ := integral_scaling_avoid_primes h₁
        obtain ⟨γ, k₃, k₄⟩ := finite_matrix_principle_1 g Ω W h₁ k₂
        obtain ⟨t, ht⟩ := all γ k₃
        obtain ⟨coordinate_values, rfl⟩ := exists_period_of_symmetric analytic_at_of_local_condition k₁.symm
        obtain ⟨c, hc, e⟩ := phased_period_coordinates_proportional h₃ hξ k₄ k₁.exi_130
        refine ⟨t, coordinate_values, k₁, c, hc, funext fun a => (e _).trans (congrArg (c * ·) (ht _ k₁.exi_130 (.inl a))),
          funext fun b => ?_⟩
        rw [pow_one]
        exact (e _).trans (congrArg (c * ·) (ht _ k₁.exi_130 (.inr b)))
      upper := by
        refine ⟨(M * k) ^ 2 * (2 * g + 2) * R, (10 * R) ^ (g + 1), {ξ | matrix_tolerance_condition (1 / R) (exists_pos_period_on (M * k) ξ)},
          fun ξ hξ x => le_trans ?_ (im _ hξ x), fun ξ hξ => matrix_tolerance_condition.exists_combined_theta_data (by positivity) hξ,
          fun ξ hξ B hB t ht => (im _ hξ).shift local_pair_relation hB ht, fun s ξ hξ => ?_⟩
        · exact mul_le_mul_of_nonneg_right (by gcongr; norm_num) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
        have norm_sq_mul_pow_le_sum_of_squares (a) : ‖(δ s).phased_period_coordinate (exists_pos_period_on (M * k) ξ) a none‖ ≤ (10 * R) ^ (g + 1) := by
          rw [PhasedCongruenceEquiv.phased_period_coordinate, norm_mul, (δ s).norm_phase_eq_one_1, one_mul]
          exact derivation_tuple_condition_holds g R _ local_pair_relation hξ _ _
        exact ⟨fun a => norm_sq_mul_pow_le_sum_of_squares _, fun b => norm_sq_mul_pow_le_sum_of_squares _⟩
      lower := fun s ξ hξ => by
        obtain ⟨b, hb⟩ := Med_100.exists_theta_norm_ge_half_1 hξ hL
        obtain ⟨a, η, hη, e⟩ := (δ s).phased_period_coordinate_eq_scaled_norm hM h₂ b
        exact ⟨a, by rwa [e _ (Med_100.exi_130 hξ), norm_mul, hη, one_mul]⟩
      compact := fun t => ⟨_, compact_preimage_period_matrix analytic_at_of_local_condition (is_compact_bounded_period_matrices g t), fun ξ hξ => hξ.1.exi_130,
        fun ξ hξ k => ⟨hξ, k⟩⟩
      abs_diff_bound := fun s ξ hξ u v hd => by
        refine eq_zero_of_period_zero analytic_at_of_local_condition (Med_100.period_variation_of_differentiability hξ hL (period_matrix_is_symm v) (c := u) fun b => ?_)
        obtain ⟨a, η, hη, e⟩ := (δ s).phased_period_coordinate_eq_scaled_norm hM h₂ b
        have eta_pos : η ≠ 0 := norm_ne_zero_iff.1 (hη.trans_ne one_ne_zero)
        have line : ContinuousAt (fun t : ℂ => ξ + t • v) 0 := by fun_prop
        have mab_100 : ∀ᶠ t : ℂ in 𝓝 0, Adj_101 (exists_pos_period_on (M * k) (ξ + t • v)) :=
          line.eventually (is_open_period_locus.mem_nhds (by simpa using Med_100.exi_130 hξ))
        have k := (hd a).const_mul η⁻¹
        rw [e _ (Med_100.exi_130 hξ), mul_left_comm u, inv_mul_cancel_left₀ eta_pos] at k
        refine k.congr_of_eventuallyEq (mab_100.mono fun t ht => ?_)
        simp only [e _ ht, inv_mul_cancel_left₀ eta_pos, ← period_map_affine] }
  by_cases h_mem_2487 : ∃ Ω : Matrix (Fin g) (Fin g) ℂ, Adj_101 Ω
  swap
  · exact ⟨1, Polynomial.monic_one, fun d hd => (h_mem_2487 ⟨_, hd⟩).elim⟩
  obtain ⟨Ω, h_mem_2487⟩ := h_mem_2487
  obtain ⟨γ, hγ, -⟩ := finite_matrix_principle_1 g Ω Ω h_mem_2487 .refl
  obtain ⟨s, -⟩ := all γ hγ
  have back (Ω) (h_mem_2487 : Adj_101 Ω) : ∃ ξ, Adj_101 (exists_pos_period_on (M * k) ξ) ∧ ∃ c : ℂ, c ≠ 0 ∧
      ∀ a, EvenAutomorphicFunctionConditions Ω a = c * (δ s).phased_period_coordinate (exists_pos_period_on (M * k) ξ) a none := by
    obtain ⟨W, hW, h⟩ := (mod s).1 Ω h_mem_2487
    obtain ⟨ξ, rfl⟩ := exists_period_of_symmetric analytic_at_of_local_condition hW.1
    exact ⟨ξ, hW, h.automorphic_norm_proportional_period hW⟩
  obtain ⟨χ, hχ, chart_zero⟩ := holomorphic_norm_ne_zero finite_matrix_principle_2 exists_congruent_automorphic_nonzero hM h₄ h_mem_2487
  have decay : X.character_scale_condition χ (Real.pi / (32 * (g + 1).factorial)) := by
    refine ⟨12 ^ (2 * (g + 1).factorial * g), fun t ξ hξ => ?_⟩
    obtain ⟨c, hc⟩ := (δ t).exists_character_congruence hχ
    refine ⟨c, le_trans (le_of_eq ?_) (Med_100.period_exponential_decay hξ hc)⟩
    change ‖(δ t).phased_period_coordinate _ _ none‖ = _
    rw [PhasedCongruenceEquiv.phased_period_coordinate, norm_mul, (δ t).norm_phase_eq_one_1, one_mul, (finite_matrix_principle_2 g _ (Med_100.exi_130 hξ) _).1]
  refine (X.exists_nonvanishing_cone_polynomial one_ne_zero decay (by positivity) s ?_ r).transfer MvPolynomial.X fun d hd => ?_
  · obtain ⟨ξ, hξ, c, -, e⟩ := back Ω h_mem_2487
    exact ⟨ξ, hξ, fun a => right_ne_zero_of_mul (e _ ▸ chart_zero a)⟩
  · obtain ⟨ξ, hξ, c, hc, e⟩ := back d.1 hd
    refine ⟨(ξ, d.2 * Units.mk0 c hc), hξ, ?_, fun a => ?_⟩
    · simp only [X, theta_coefficient, e, pow_one, Units.val_mul, Units.val_mk0, mul_assoc]
    · simp only [X, theta_coefficient, e, aeval_X, Units.val_mul, Units.val_mk0, mul_assoc]

end NumberFieldEmbeddings_1
