import P.ValuationBoundOfIntegralCoordinates_M52350

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Loc

open Module IntermediateFieldIndependence_2 Val
open scoped NNReal Classical

theorem gaussian_pair_bound (T : GrowthDualityHypotheses) (h2 : trace_bound_valuation_extension_condition) : valued_frame_principle fun _ Ω _ _ _ _ _ _ X β s b => ∀ (r : ℕ) (u : Fin r → Fin s → Ω),
    ∀ η ∈ exists_ball_differentiable_scaled_chart X β 2, ∀ a, β (exi_114 X b (u a) η) ≤ Real.exp (coordinate_pow_mem_of_homogeneous_system (hom_100 β) b u 1) := by
  intro L Ω F _ _ _ _ _ _ t₀ hB X β hg s b hb r u η hη a
  obtain ⟨-, p1⟩ := T.val.pole Ω (hom_100 β.1) s r b u 1 (fun _ => NNReal.coe_nonneg _) (by simp)
  obtain ⟨Λ, a1, a2⟩ := T.val.valuation_index_condition_1 Ω F X s b hb β.1 η hη.1
  rw [a2]
  refine NNReal.coe_le_coe.mpr (β.1.map_sum_le (g := ⟨_, (Real.exp_pos _).le⟩) fun π _ => ?_)
  have a3 : β.1 (Λ π) ≤ 1 := by
    exact_mod_cast ((a1 π).trans_eq (h2 L Ω F t₀ hB X β hg s b hb 2 two_pos _ hη.1)).trans
      (NNReal.coe_le_coe.mpr hη.2)
  rw [map_mul]
  refine (mul_le_of_le_one_right' a3).trans (NNReal.coe_le_coe.mp ?_)
  have le_one_sub_inv_mul := (p1 _).mp le_rfl 1 le_rfl (fun _ => a) fun _ => π
  rwa [Matrix.det_unique] at le_one_sub_inv_mul

def valued_matrix_condition_2 : Prop := valued_frame_principle fun L Ω F _ _ _ _ _ X β s b => ∀ (r : ℕ) (u : Fin r → Fin s → Ω)
  (ξ : Fin r → F →ₗ[Ω] Ω) (S : FiniteFieldFamily L) (M : AnalyticLocalSection Ω F S) (P : Finset S.monodromy_comparison_condition) (w : Ω) (θ : ℝ), 0 ≤ θ → IntegralProjectiveFamily X β M →
  S.valuative_submodule_condition → P ⊆ S.level_seven_fiber_relations → (∀ γ ∈ P, S.nonproportional_of_distinct_unit_residues γ ∉ P) → (∀ γ ∈ P, M.AdjointInvariantProjector β γ w) →
  (∀ a, ∀ η ∈ X.R 2 0, ξ a η = exi_114 X b (u a) η) → (∀ η ∈ local_section_fibre X β M P w, ∀ a, β (ξ a η) ≤ Real.exp θ) →
    IntegralModelGeneration X β M P ∧ drop (affine_relation_bifiltration_transfer β (local_section_fibre X β M P w))
      (affine_relation_bifiltration_transfer β (local_section_fibre X β M P w) ⊔ fun η => Finset.univ.sup fun a => β (ξ a η)) (X.R 2 0) ≤
        θ + coordinate_pow_mem_of_homogeneous_system (hom_100 β) b u r - coordinate_pow_mem_of_homogeneous_system (hom_100 β) b u 1

theorem exponential_bound_of_residue_coordinates (T : GrowthDualityHypotheses) (hL : CompatibleResidueCoordinates) (hc : matrix_valuation_comparison) (hd : valued_matrix_bound) : valued_matrix_condition_2 := by
  intro L Ω F _ _ _ _ _ _ t₀ hB X β hg s b hb r u ξ S M P w θ hθ hM hS h1 h2 h3 hξ ho
  have li := hL L Ω F t₀ hB hg X β S M hM hS
  have nd : ∀ γ ∈ P, γ ∈ S.filtration_data_of_injective_cast := fun γ h => (Finset.mem_filter.mp (h1 h)).1
  have hP : IntegralModelGeneration X β.1 M P := ⟨hM, nd, fun γ => by
    obtain ⟨s, s1, s2⟩ := (li 3).1 le_rfl γ
    exact ⟨s, s1.1, s1.2, s2⟩, fun γ _ => by
    obtain ⟨s, s1, s2⟩ := (li 2).2.1 le_rfl P h1 h2 fun γ' => if γ' = γ then 1 else 0
    exact ⟨s, s1.1, s1.2, s2⟩⟩
  obtain ⟨S', M', P', p1, p2⟩ := hc L Ω F t₀ hB X β S M hM.pre P (fun _ => w) hP
    (fun γ h => ⟨nd γ h, fun h' => ((T.loc.skel L S).2.2.2.2.1 hS γ (nd γ h)).1.mp (h1 h) (h1 h')⟩) h3
  have e : local_section_fibre X β.1 M P w = valuation_locus_1 X β.1 M' P' := Set.ext fun φ => ((p2 φ).trans and_assoc).symm
  rw [e] at ho ⊢
  exact ⟨hP, hd L Ω F t₀ hB X β hg s b hb r u ξ S' M' P' θ hθ p1 hξ ho⟩

theorem finite_bound_of_valuation_estimate (T : GrowthDualityHypotheses) (h2 : trace_bound_valuation_extension_condition) (hd : valued_matrix_condition_2) : trace_linear_form_bound := by
  intro L Ω F _ _ _ _ _ _ t₀ hB X β hg s b hb r u ξ hξ ε hε
  obtain ⟨C, rfl⟩ := T.exists_map_of_projective_relations.family L Ω F t₀ hB X
  obtain ⟨S, M, hM, hS, -⟩ := T.exists_map_of_projective_relations.der_100 L Ω F t₀ hB hg C β
  obtain ⟨hP, h⟩ := hd L Ω F t₀ hB C.X β hg s b hb r u ξ S M ∅ 1 _
    (T.val.pole Ω (hom_100 β.1) s r b u 1 (fun _ => NNReal.coe_nonneg _) (by simp)).1 hM hS (by simp) (by simp) (by simp) hξ
    fun η hη a => hξ a η hη.1 ▸ gaussian_pair_bound T h2 L Ω F t₀ hB C.X β hg s b hb r u η ⟨hη.1, hη.2.1⟩ a
  refine ⟨S, M, ∅, 1, hP, by simp, ?_⟩
  have g2 : (0 : ℝ) ≤ 2 * prime_matrix_condition_of_siegel_geometry Ω F - 2 := by
    have : (2 : ℝ) ≤ prime_matrix_condition_of_siegel_geometry Ω F := by exact_mod_cast hg
    linarith
  rw [add_sub_cancel_left] at h
  simpa using (mul_le_mul_of_nonneg_left h g2).trans (le_add_of_nonneg_right hε.le)

theorem valuation_bound_of_square_corner (T : GrowthDualityHypotheses) {k K : Type} [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K] {X : Frame k K} {s : ℕ}
    {b : Fin s → k} (hb : PolynomialIdentityWitness X b) {β : Valuation k ℝ≥0} {w n : ℕ} {e : Fin n → K} {δ : ℝ}
    (h : SquareCornerBounds (hom_100 β) X b w e δ) : ∃ ρ : K →ₗ[k] Fin n → k, ∀ c, ρ (∑ j, c j • e j) = c := by
  have z := (T.val.exists_homogeneous_substitution k K X s b hb (hom_100 β) (fun _ => NNReal.coe_nonneg _) (by simp [hom_100]) (by simp [hom_100]) w 0
    (zero_mem _) 0).2.2
  obtain ⟨ρ, hρ⟩ := (Fintype.linearCombination k e).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.mpr fun c hc => funext fun j => by
      have := (le_ciSup (Finite.bddAbove_range fun j => hom_100 β (c j)) j).trans (h.2 c).1
      rw [← Fintype.linearCombination_apply, hc, show first_factor_relation_of_product (hom_100 β) X b w 0 = 0 by simpa [hom_100] using z, mul_zero] at this
      exact (map_eq_zero β).mp (NNReal.coe_injective (this.antisymm (NNReal.coe_nonneg _))))
  exact ⟨ρ, fun c => LinearMap.congr_fun hρ c⟩

theorem le_exp_shift_iff_mul_le_exp {x : ℝ≥0} (hx : x ≠ 0) (y : ℝ≥0) (θ : ℝ) : y ≤ Real.exp (θ + eta_100 x) ↔ x * y ≤ Real.exp θ := by
  have c : (0 : ℝ) < x := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hx)
  rw [Real.exp_add, eta_100, Real.exp_neg, Real.exp_log c, le_mul_inv_iff₀ c, mul_comm]

theorem finite_bound_of_scale_estimate (T : GrowthDualityHypotheses) (scaled_det_eq_of_mem_span : valued_matrix_condition) (hb : graded_expansion_absolute_value_independence) (hm : exists_valued_linear_form_bounds) (hs : bounded_embedding_set) (hS : Span) (hu : graded_product_approximation)
    (h2 : trace_bound_valuation_extension_condition) (h4 : RationalUltrascale) (h5 : local_height_condition) (hd : valued_matrix_condition_2) : finite_valuation_condition_26 := by
  intro g
  refine ⟨7, 17, by norm_num, by norm_num, by decide, (2 * g - 2) * (4 * dim g 2 + 5 : ℕ), ?_⟩
  intro L Ω F _ _ _ _ _ _ t₀ hB X β hg s b h_loc_19016 rfl r ν m u ξ G q α δ θ hν hm' a0 a1 hδ hθ hξ hc ht ε hε
  obtain ⟨χ, hχ⟩ : ∃ χ : ℝ, χ = 2 * prime_matrix_condition_of_siegel_geometry Ω F - 2 := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = 4 * dim (prime_matrix_condition_of_siegel_geometry Ω F) 2 + 5 := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = local_component_lifting (hom_100 β.1) q := ⟨_, rfl⟩
  have g2 : 0 < χ := by
    have : (2 : ℝ) ≤ prime_matrix_condition_of_siegel_geometry Ω F := by exact_mod_cast hg
    linarith
  have mid : ∀ x y : ℝ, x < y → ∃ c : Ω, β.1 c ≠ 0 ∧ x < eta_100 (β.1 c) ∧ eta_100 (β.1 c) < y := fun x y h => by
    obtain ⟨c, c0, c1, c2⟩ := AbsoluteValueExtensionPoint.exists_continuous_integral_sandwich hB β (s := ⟨Real.exp (-y), (Real.exp_pos _).le⟩)
      (s' := ⟨Real.exp (-x), (Real.exp_pos _).le⟩) (Real.exp_lt_exp.mpr (by linarith))
    have curve_point_vanishing_of_fiber_hypotheses : (0 : ℝ) < β.1 c := (Real.exp_pos _).trans c1
    exact ⟨c, (map_ne_zero _).mpr c0, lt_neg.mp ((Real.log_lt_iff_lt_exp curve_point_vanishing_of_fiber_hypotheses).mpr c2),
      neg_lt.mp ((Real.lt_log_iff_exp_lt curve_point_vanishing_of_fiber_hypotheses).mpr c1)⟩
  have lt : ∀ {x y : ℝ≥0}, x ≠ 0 → y ≠ 0 → eta_100 x < eta_100 y → y < x := fun hx hy h =>
    lt_of_not_ge fun h' => h.not_ge ((multiplier_le_iff hy hx).mpr h')
  obtain ⟨η, hη, e1⟩ : ∃ η > 0, ε = χ * (n + 3) * η := ⟨ε / (χ * (n + 3)), by positivity, by field_simp⟩
  obtain ⟨κ, com_109, shifted_commutator_sandwich_eq_zero, mul_106⟩ := mid δ (δ + η) (by linarith)
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : β.1 κ ≤ 1 := ((ratio_multiplier_pos_iff com_109).mp (hδ.trans_lt shifted_commutator_sandwich_eq_zero)).le
  have scaled_product_le_scaled_sq : β.1 κ * Real.exp δ ≤ 1 :=
    ((le_exp_shift_iff_mul_le_exp com_109 ⟨_, (Real.exp_pos δ).le⟩ 0).mp (Real.exp_le_exp.mpr (by linarith))).trans_eq Real.exp_zero
  have sc := fun w (hw : w ∈ ({2, 7, 17, 30, 32} : Finset ℕ)) => h4 L Ω F t₀ hB X β hg s b h_loc_19016 w _ (G w) δ κ
    (by simp at hw; omega) scaled_product_le_scaled_sq (hc.mab_100 w hw)
  obtain ⟨S, M, E, μ, hM, hE, hμ⟩ := hs L Ω F t₀ hB X β hg η hη
  have block_diagonal_adjoint := hb L Ω F t₀ hB X β S M hM.pre
  have m0 : β.1 μ ≠ 0 := (map_ne_zero _).mpr hE.small.1
  have m1 := (ratio_multiplier_pos_iff m0).mpr hE.small.2
  have frame_residual : β.1 κ ^ n * β.1 μ ^ 2 ≠ 0 := by simp only [ne_eq, mul_eq_zero, pow_eq_zero_iff', com_109, m0]; simp
  obtain ⟨y, hy⟩ : ∃ y, y = eta_100 (β.1 κ ^ n * β.1 μ ^ 2) := ⟨_, rfl⟩
  have mixed_anticommutator_eq_scaled_delta : y = n * eta_100 (β.1 κ) + 2 * eta_100 (β.1 μ) := by
    rw [hy, val_131 (pow_ne_zero _ com_109) (pow_ne_zero _ m0), matrix_bounds_of_pow, matrix_bounds_of_pow]
    rfl
  have y2 : 0 ≤ y := mixed_anticommutator_eq_scaled_delta ▸ add_nonneg (mul_nonneg n.cast_nonneg (hδ.trans shifted_commutator_sandwich_eq_zero.le)) (by linarith)
  have pl := gaussian_pair_bound T h2 L Ω F t₀ hB X β hg s b h_loc_19016 r u
  have x1 := le_max_left θ (coordinate_pow_mem_of_homogeneous_system (hom_100 β.1) b u 1 - α * τ)
  have deformed_anticommutator := le_max_right θ (coordinate_pow_mem_of_homogeneous_system (hom_100 β.1) b u 1 - α * τ)
  have cubic_parameter_bound : α * y ≤ y := mul_le_of_le_one_left y2 a1
  obtain ⟨P, w, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ : ∃ (P : Finset S.monodromy_comparison_condition) (w : Ω), P ⊆ E ∧ (∀ γ ∈ P, M.AdjointInvariantProjector β.1 γ w) ∧
      (∀ φ ∈ local_section_fibre X β.1 M P w, ∀ a, β.1 (ξ a φ) ≤ Real.exp (max θ (coordinate_pow_mem_of_homogeneous_system (hom_100 β.1) b u 1 - α * τ) + η + y)) ∧
      ∑ γ ∈ P, eta_100 (β.1 w) ^ 2 / M.sum_nat_abs_coeff_le γ ≤ (α ^ 2 * ∑ i ∈ Finset.range ν, (1 / m i : ℝ)) * τ := by
    rcases le_or_gt (α * (τ - y)) 0 with h | h
    · exact ⟨∅, 1, by simp, by simp, fun φ hφ a => hξ a φ hφ.1 ▸ (pl φ ⟨hφ.1, hφ.2.1⟩ a).trans
        (Real.exp_le_exp.mpr (by linarith)), mul_nonneg (by positivity) (hτ ▸ le_max_left _ _)⟩
    have t1 : 0 < τ - y := (pos_iff_pos_of_mul_pos h).mp (a0.lt_of_ne fun e => by simp [← e] at h)
    have q0 : β.1 q ≠ 0 := (map_ne_zero _).mpr hc.ne
    have t2 : τ = eta_100 (β.1 q) := hτ.trans (max_eq_right_of_lt
      ((lt_max_iff.mp ((show 0 < τ by linarith).trans_eq hτ)).resolve_left (lt_irrefl _)))
    obtain ⟨l, c, g, hl⟩ := hm L Ω F t₀ hB hg X β S M hM hE.submodule_valuation_law E hE.mat_110
    have c0 : ∀ γ ∈ E, β.1 (c γ) ≠ 0 := fun γ h => (map_ne_zero _).mpr (hl.size γ h).1
    have c2 : ∀ γ ∈ E, M.sum_nat_abs_coeff_le γ = eta_100 (β.1 (c γ)) := fun γ h => congrArg eta_100 (hl.size γ h).2.symm
    obtain ⟨ρ, hρ⟩ := valuation_bound_of_square_corner T h_loc_19016 (hc.mab_100 32 (by simp))
    have hν' : ν ≤ dim (prime_matrix_condition_of_siegel_geometry Ω F) 32 := hν.trans (Nat.mul_le_mul_right _ (by norm_num))
    have co : ∀ (t : ℕ → ℝ≥0) φ, uniform_derivation_property (hom_100 β.1) (G 32) ν (fun j => Real.exp δ * t j) φ → ∀ i : Fin ν,
        β.1 (κ * ρ φ (i.castLE hν')) ≤ t i := by
      rintro t _ ⟨c, rfl, hc⟩ i
      rw [hρ, map_mul, ← NNReal.coe_le_coe, NNReal.coe_mul]
      exact (mul_le_mul_of_nonneg_left (hc _ i.2) (NNReal.coe_nonneg _)).trans
        (mul_assoc (β.1 κ : ℝ) _ _ ▸ mul_le_of_le_one_left (NNReal.coe_nonneg _) scaled_product_le_scaled_sq)
    have sp := hS L Ω F t₀ hB hg X β S M hM E μ hE
    obtain ⟨σ, σ1, σ2, σ3⟩ := simultaneous_chart_valuation_bound scaled_det_eq_of_mem_span hl (block_diagonal_adjoint 32).2.2.1 ((block_diagonal_adjoint 2).2.2.2 30)
      (fun γ h => (ratio_multiplier_pos_iff (c0 γ h)).mp (c2 γ h ▸ m1.trans (hE.len γ h).2)) G q κ μ m
      (fun i => .proj (i.castLE hν') ∘ₗ ρ) (Fin.castLE hν') hν ad_mul_vec_eq_inclusion_mul_ad_mul_projection hE.small.2.le hm'
      (hn ▸ lt frame_residual q0 (by linarith)) sc
      (fun i j => by simpa [Pi.single_apply, eq_comm] using congrFun (hρ (Pi.single j 1)) (i.castLE hν'))
      (Fin.castLE_injective _) (fun i j j' k => co (fun j => β.1 q ^ m j) _ (ht.wr j j' k) i)
      (fun i j k hj => co (fun _ => β.1 q) _ (ht.sq j k hj) i) sp
    obtain ⟨w, wei_121, tez_100, twm_100⟩ := mid _ _ (max_lt h (sub_lt_self _ hη))
    rw [max_lt_iff] at tez_100
    have analytic_tensor_entry := (ratio_multiplier_pos_iff wei_121).mp tez_100.1
    have n1 : ∀ i : Fin ν, (1 : ℝ) ≤ m i := fun i => Nat.one_le_cast.mpr (hm' i)
    have power_growth_estimate_of_le_pow : ∀ i : Fin ν, m i * (τ - y) ≤ M.sum_nat_abs_coeff_le (σ i) := fun i => by
      have := (multiplier_le_iff (pow_ne_zero _ q0) (mul_ne_zero frame_residual (c0 _ (σ2 i).1))).mpr (hn ▸ (σ2 i).2)
      rw [val_131 frame_residual (c0 _ (σ2 i).1), matrix_bounds_of_pow, ← t2, ← hy, ← c2 _ (σ2 i).1] at this
      nlinarith [n1 i]
    have sub : Finset.univ.image σ ⊆ E := Finset.image_subset_iff.mpr fun i _ => (σ2 i).1
    refine ⟨_, w, sub, Finset.forall_mem_image.mpr fun i _ => ⟨analytic_tensor_entry, fun _ => ?_⟩, fun φ hφ a => ?_, ?_⟩
    · refine (hl.size _ (σ2 i).1).2 ▸ lt wei_121 (c0 _ (σ2 i).1) ?_
      nlinarith [n1 i, power_growth_estimate_of_le_pow i, c2 _ (σ2 i).1]
    · choose! e e1 e2 using hφ.2.2
      obtain ⟨f1, f2⟩ := hl.split le_rfl (block_diagonal_adjoint 2).2.2.1 sub e (fun γ h => (e1 γ h).trans analytic_tensor_entry.le) ⟨hφ.1, hφ.2.1⟩
      obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = φ - ∑ γ ∈ Finset.univ.image σ, e γ • g 2 γ := ⟨_, rfl⟩
      rw [← hψ] at f1 f2
      have mul_ad_eq_zero_of_weights := local_height_hypothesis.pow_le_span_bounded_monomials ad_mul_vec_eq_inclusion_mul_ad_mul_projection (2 * dim (prime_matrix_condition_of_siegel_geometry Ω F) 2)
      have map_ring_bifiltration_exp_mul_exp := (block_diagonal_adjoint 2).2.2.1 (valuation_witness_smul mul_ad_eq_zero_of_weights (mem_valuation_witness f1))
      have s2 := (sc 2 (by simp)).1
      have def_101 := hc.op _ (h5 Ω F X β.1 _ ν G q 0 κ (μ ^ 2) _ ad_mul_vec_eq_inclusion_mul_ad_mul_projection (local_height_hypothesis.pow_le_span_bounded_monomials hE.small.2.le 2) (by simp) sc
        ((block_diagonal_adjoint 2).2.2.2 30) map_ring_bifiltration_exp_mul_exp fun z hz => by
        obtain ⟨f, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := hu L Ω F t₀ hB hg X β S M hM hE.submodule_valuation_law E hE.mat_110
          (.range fun j : Fin (dim (prime_matrix_condition_of_siegel_geometry Ω F) 2) => (if ν ≤ j then κ else 0 * κ) • G 2 j) (by
            rintro _ ⟨j, rfl⟩
            dsimp only
            split_ifs
            exacts [s2 j, mul_smul 0 κ (G 2 j) ▸ (block_diagonal_adjoint 2).2.2.1 (valuation_witness_smul (by simp) (mem_valuation_witness (s2 j)))]) _ map_ring_bifiltration_exp_mul_exp
          (fun γ hγ => by
            have z0 : ∀ a ∈ exists_ball_differentiable_scaled_chart X β.1 2, comparison_condition_at M γ (a * M.gen X γ ^ 2) ↔ β.1 (l 2 γ a) ≤ β.1 (c γ) := fun a ha => by
              simpa using hl.iff γ hγ 2 a ha 0 (by simp)
            by_cases h : γ ∈ Finset.univ.image σ
            · refine ⟨0, valuation_witness_zero, ?_⟩
              rw [sub_zero, z0 _ map_ring_bifiltration_exp_mul_exp, map_smul, smul_eq_mul, map_mul]
              exact (mul_le_of_le_one_left' mul_ad_eq_zero_of_weights).trans ((z0 _ f1).mp (f2 γ hγ (by
                rw [if_pos h]
                exact (hl.iff γ hγ 2 φ ⟨hφ.1, hφ.2.1⟩ _ ((e1 γ h).trans analytic_tensor_entry.le)).mp (e2 γ h))))
            obtain ⟨j, derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := σ3 γ hγ (by simpa using h)
            have tensor_valuation_bound := (pow_pos (pos_iff_ne_zero.mpr com_109) _).trans_le deriv_eq_sub_base_value
            have coordinate_ratio_bound : β.1 (κ ^ (2 * dim (prime_matrix_condition_of_siegel_geometry Ω F) 2) / l 2 γ (κ • G 2 j) * l 2 γ ψ) ≤ 1 :=
              local_height_hypothesis.finite_place_le_one_of_mem (by rw [map_div₀, map_pow]; exact div_le_one_of_le₀ deriv_eq_sub_base_value zero_le) (hl.le γ hγ 2 _ f1)
            refine ⟨_, valuation_witness_smul coordinate_ratio_bound (mem_valuation_witness (a := κ • G 2 j) ⟨j, by simp [derivation_coordinate_eq_sum]⟩), (z0 _ ?_).mpr ?_⟩
            · rw [sub_eq_add_neg, ← neg_smul]
              exact (block_diagonal_adjoint 2).2.2.1 (weierstrass_operator_add (mem_valuation_witness map_ring_bifiltration_exp_mul_exp) (valuation_witness_smul (by rwa [β.1.map_neg]) (mem_valuation_witness (s2 j))))
            · rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_right_comm,
                div_mul_cancel₀ _ ((map_ne_zero β.1).mp tensor_valuation_bound.ne'), sub_self, map_zero]
              exact zero_le) z hz
        rw [← add_sub_cancel f (_ * z), smul_add]
        exact weierstrass_operator_add (valuation_witness_mono (fun _ h => mem_valuation_witness (.inl h)) (sp f u1 mem_subfield_of_algebraic_sequence))
          (valuation_witness_smul (local_height_hypothesis.pow_le_span_bounded_monomials hE.small.2.le 2) (valuation_witness_mono (fun _ h => mem_valuation_witness (.inr h)) triple_sub_one_mul_eq_zero))) a
      rw [← hξ a _ (Submodule.smul_mem _ _ map_ring_bifiltration_exp_mul_exp.1)] at def_101
      rw [eq_sub_iff_add_eq.mp hψ |>.symm, map_add, map_sum]
      refine NNReal.coe_le_coe.mpr (β.1.map_add_le (g := ⟨_, (Real.exp_pos _).le⟩) (NNReal.coe_le_coe.mp ?_)
        (β.1.map_sum_le fun γ h => NNReal.coe_le_coe.mp ?_))
      · refine hy ▸ (le_exp_shift_iff_mul_le_exp frame_residual _ _).mpr (le_trans ?_ (def_101.trans (Real.exp_le_exp.mpr (by linarith))))
        simp only [map_smul, smul_eq_mul, map_mul, map_pow]
        exact_mod_cast (mul_le_mul_left (mul_le_mul_left (pow_le_pow_right_of_le_one' ad_mul_vec_eq_inclusion_mul_ad_mul_projection
          (show 4 + 2 * dim (prime_matrix_condition_of_siegel_geometry Ω F) 2 ≤ n by omega)) _) _).trans_eq (by ring)
      · have d := (hl.dual γ (sub h) 2 le_rfl).1
        rw [map_smul, smul_eq_mul, map_mul, hξ a _ d.1]
        exact (NNReal.coe_le_coe.mpr (mul_le_mul_left (e1 γ h) _)).trans ((le_exp_shift_iff_mul_le_exp wei_121 _ _).mp
          ((pl _ d a).trans (Real.exp_le_exp.mpr (by linarith [tez_100.2]))))
    · rw [Finset.sum_image σ1.injOn, Finset.sum_range, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      have := n1 i
      refine (div_le_div₀ (by positivity) (pow_le_pow_left₀ tez_100.1.le twm_100.le 2) (by positivity) (power_growth_estimate_of_le_pow i)).trans
        (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (sub_le_self τ y2) (by positivity)))
      field_simp
  obtain ⟨hP, h⟩ := hd L Ω F t₀ hB X β hg s b h_loc_19016 r u ξ S M P w _ (by linarith) hM hE.submodule_valuation_law (p1.trans hE.mat_110.1)
    (fun γ h h' => (hE.mat_110.2 γ (hE.mat_110.1 (p1 h))).mp (p1 h) (p1 h')) p2 hξ projection_eq_of_bracket_eq_zero
  refine ⟨S, M, P, w, hP, p2, ?_⟩
  rw [← hn, ← hχ, e1, ← hτ]
  have h_le_4472 : y ≤ n * (δ + η) + 2 * η := mixed_anticommutator_eq_scaled_delta ▸ add_le_add (mul_le_mul_of_nonneg_left mul_106.le n.cast_nonneg) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left h g2.le, mul_le_mul_of_nonneg_left h_le_4472 g2.le]

end w_arith.ValuedFieldExtensions_5.Loc
