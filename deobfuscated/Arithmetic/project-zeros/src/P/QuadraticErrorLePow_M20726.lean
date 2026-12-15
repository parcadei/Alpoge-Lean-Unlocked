module
public import P.CoordinateExtensionTraceBound_M69234
public import P.MapProductLeDegreeFiltration_M98476
public import P.PrimeWindowTransformEstimate_M91050
public import P.IntegrableCompStep_M80470
public import P.FiniteGaloisFamilyEstimate_M88933
public import P.EventFunctionalMono_M01722
public import P.PrimePowerLiftConditionReindex_M74183

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ExtendedRiemannHypothesis_1.GaloisAction
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125 com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458]
  {N : ℕ} [NeZero N] {Alg_100 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (Alg_100 γ)]
  {integer_index_set : NumberFieldScaleData w sc g c σ₀ σ₁ h_arg_11094 h_arg_10458 N Alg_100} {F : Finset (𝓞 L)} {cp : LocallyPermutationInducedMap w.toExt} {p : PadicComplexValuation L}

private theorem log_one_add_le_sq {T x : ℝ} (hT : 100 ≤ T) (hx0 : 0 ≤ x) (hx : x ≤ T ^ 62) :
    Real.log (1 + x) ≤ T ^ 2 := by
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have adj_101 : (0 : ℝ) < T := by linarith
  have h1 : 1 + x ≤ T ^ 63 := by
    have : (1 : ℝ) ≤ T ^ 62 := one_le_pow₀ pol_110
    have h2 : T ^ 63 = T * T ^ 62 := by ring
    nlinarith
  have h3 : Real.log (1 + x) ≤ Real.log (T ^ 63) := Real.log_le_log (by linarith) h1
  rw [Real.log_pow] at h3
  have h4 : Real.log T ≤ T - 1 := Real.log_le_sub_one_of_pos adj_101
  push_cast at h3
  nlinarith

private theorem quadratic_error_le_pow {T β e : ℝ} (hT : 100 ≤ T) (he0 : 0 ≤ e) (he : e ≤ β ^ 2 * T ^ 30) :
    (1 + T) * ((5 + 3 * T) * e) ≤ β ^ 2 * T ^ 40 := by
  have adj_101 : (0 : ℝ) ≤ T := by linarith
  have h1 : (1 + T) * (5 + 3 * T) ≤ T ^ 10 := by
    have h_loc_9582 : (100 : ℝ) ^ 8 ≤ T ^ 8 := pow_le_pow_left₀ (by norm_num) hT 8
    have : T ^ 10 = T ^ 8 * T ^ 2 := by ring
    nlinarith
  have hβ : 0 ≤ β ^ 2 * T ^ 30 := by positivity
  calc (1 + T) * ((5 + 3 * T) * e) = ((1 + T) * (5 + 3 * T)) * e := by ring
    _ ≤ T ^ 10 * (β ^ 2 * T ^ 30) := mul_le_mul h1 he he0 (by positivity)
    _ = β ^ 2 * T ^ 40 := by ring

private theorem injective_integer_family_bound (scalar_extension_condition_1 : PairedUltrafilterData integer_index_set F) (hc : 1000 ≤ c) (h_loc_2028 : w.ball_scale_condition c sc g) (S : EquivariantResidueModel w.toMaskedCoefficientBounds cp p)
    {C : Type} [Fintype C] [Nonempty C] (hC : (Fintype.card C : ℝ) ≤ sc.T) (ul : C → 𝓞 L)
    (hul : Function.Injective fun v => p.1.ι (integer_index_set.τ • ul v)) (h_ne_174 : ∀ v v', integer_index_set.τ • ul v ≠ ((scalar_extension_condition_1.cN v' : ℤ) : 𝓞 L))
    (h_loc_8286 : ∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62)
    (h_loc_1740 : ∀ v, thi_100 (fun o => w.conjugate_integer_family 1 (w.galois_translate 1 integer_index_set.X (fun o => ul v * w.conjugate_integer_family 1 (integer_index_set.U (.inr integer_index_set.j)) o)) o ≠
      w.conjugate_integer_family 1 integer_index_set.X o + ul v * w.conjugate_integer_family 1 (integer_index_set.U (.inr integer_index_set.j)) o) ≤ (sc.T ^ 901)⁻¹)
    {lo hi : ℝ} (h_le_6179 : g.β ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ g.β * sc.T ^ 2) (h_mem_156 : integer_index_set.NumberFieldApproximationData lo hi)
    (h_loc_12721 : hi / lo ≤ (Fintype.card C : ℝ) * (1 - 1 / sc.T)) :
    ∃ (T₀ h_loc_7208 F₁ : w.W.M.F) (F₂ : C → w.W.M.F) (y : w.W.M.F) (x : C → w.W.M.F) (α₁ α₂ b : ℝ),
      S.res.map_105 T₀ ⊞₂ S.res.map_105 h_loc_7208 = 0 ∧
      (∀ v, S.res.map_105 F₁ ⊞₂ S.res.map_105 (F₂ v) = S.res.map_105 T₀) ∧
      is_bounded_integral_filtration y (ultrascale_ball_index sc g) ∧ (∀ v, is_bounded_integral_filtration (x v) (ultrascale_ball_index sc g)) ∧
      dist y (hi.toNNReal • F₁) ≤ 3 ∧ (∀ v, dist (x v) (lo.toNNReal • F₂ v) ≤ 3) ∧
      α₁ ≤ scalar_extension_condition_1.D.exi_107.matrix_action_weight (projective_point_matrix OnePoint.infty) y (ultrascale_ball_index sc g) - scalar_extension_condition_1.D.exi_107.coefficient_bound_of_algebraic_independence ∧
      (∀ v, α₂ ≤ scalar_extension_condition_1.D.exi_107.matrix_action_weight (toF !![(1 : 𝓞 L), -(integer_index_set.τ • ul v); 0, 1]) (x v) (ultrascale_ball_index sc g)) ∧
      -b ≤ ∑ w', matrix_family_bilinear_form (scalar_extension_condition_1.D.z w') h_loc_7208 ∧
      hi * b - α₁ - hi / lo * α₂ + (1 + hi / lo) * 3 * (scalar_extension_condition_1.err / 3) ≤ (5 + 3 * sc.T) * scalar_extension_condition_1.err := by
  classical
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith only [hT]
  have adj_101 : (0 : ℝ) < sc.T := by linarith only [hT]
  obtain ⟨-, -, h_loc_22088, -⟩ := h_loc_2028.1.2
  have h_le_1699 : 1 ≤ g.β := le_trans (one_le_pow₀ pol_110) h_loc_22088
  have h_ne_zero_1056 : (0 : ℝ) < g.β := by linarith
  have h_le_1780 : 1 ≤ lo := le_trans h_le_1699 h_le_6179
  have hle_130 : 0 < lo := by linarith
  have h_le_689 : 1 ≤ hi := le_trans h_le_1780 hlh
  have h_le_3419 : lo ≤ g.β * sc.T ^ 2 := le_trans hlh hhi
  have hlo_101 := scalar_extension_condition_1.error_bound_nonneg
  obtain ⟨hX, h_arg_6895, -⟩ := uniform_pair_iff.1 integer_index_set.eventually_norm_sub_fderiv_le_second_variable
  obtain ⟨-, h_arg_4325, -⟩ := uniform_pair_iff.1 h_arg_6895
  have h_loc_3583 : observable_relation (w.conjugate_integer_family 1 (integer_index_set.U (.inr integer_index_set.j))) integer_index_set.T₁ := fun o o' h => by
    simp only [FlatUltrafilterModel.conjugate_integer_family]; rw [integer_index_set.random_variable_refl integer_index_set.j o o' h]
  obtain ⟨matrix_reindex_condition, h_le_952, h_le_5528, automorphic_norm_condition_holds⟩ := coordinate_extension_trace_bound w S integer_index_set.X integer_index_set.T₀ integer_index_set.T₁ integer_index_set.eventually_norm_sub_fderiv_le_second_variable integer_index_set.index_bounds.2 integer_index_set.mem_family integer_index_set.local_condition_1
    (w.conjugate_integer_family 1 (integer_index_set.U (.inr integer_index_set.j))) h_loc_3583
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp sc.T ≤ Real.exp (2 * sc.T) := Real.exp_le_exp.2 (by linarith)
  let f : h_arg_10458 → 𝓞 L := fun t => if h : ∃ o, integer_index_set.T₁ o = t then w.conjugate_integer_family 1 (integer_index_set.U (.inr integer_index_set.j)) h.choose else 0
  have hf : ∀ o, f (integer_index_set.T₁ o) = w.conjugate_integer_family 1 (integer_index_set.U (.inr integer_index_set.j)) o := by
    intro o
    have h : ∃ o', integer_index_set.T₁ o' = integer_index_set.T₁ o := ⟨o, rfl⟩
    simp only [f, h, dite_true]
    exact h_loc_3583 _ _ h.choose_spec
  have hκ₁ : thi_100 (fun o => f (integer_index_set.T₁ o) ≠ integer_index_set.V (some (.inr integer_index_set.j)) o) ≤ (sc.T ^ 901)⁻¹ := by
    rw [ResidueSums.measure_eq_zero_of_forall_not_1 (fun o h => h (hf o))]
    positivity
  set A₁ : Finset (σ₀ ⊕ σ₁) := (Finset.univ.erase integer_index_set.j).map Function.Embedding.inr with hA₁
  set A₂ : Finset (σ₀ ⊕ σ₁) := Finset.univ.map Function.Embedding.inl with hA₂
  have h_loc_10408 : Sum.inr integer_index_set.j ∉ A₁ := by simp [hA₁]
  have h_loc_8871 : Sum.inr integer_index_set.j ∉ A₂ := by simp [hA₂]
  have h_mem_207 : ∀ γ ∈ A₁, observable_relation (integer_index_set.U γ) integer_index_set.T₁ := by
    intro γ hγ
    simp only [hA₁, Finset.mem_map, Function.Embedding.inr_apply] at hγ
    obtain ⟨b', -, rfl⟩ := hγ
    exact integer_index_set.random_variable_refl b'
  obtain ⟨y, hyI, h_loc_14963, hyc⟩ := scalar_extension_condition_1.galois_compatibility_4 hi h_le_689 hhi h_arg_10458 (integer_index_set.local_condition_1.trans parabolic_lie_automorphism_exp_of_nilpotent_ad) integer_index_set.T₁ h_arg_4325 f hκ₁ A₁ h_loc_10408 h_mem_207
  let coefficient_family_condition_1 : C → characteristic_locus → mem_of_coordinate_extension w.D N × h_arg_11094 := fun v o =>
    (w.galois_translate 1 integer_index_set.X (fun o => ul v * w.conjugate_integer_family 1 (integer_index_set.U (.inr integer_index_set.j)) o) o, integer_index_set.T₀ o)
  have hcard : (Fintype.card (mem_of_coordinate_extension w.D N × h_arg_11094) : ℝ) ≤ Real.exp (2 * sc.T) := by
    rw [Fintype.card_prod, Fintype.card_fun, ZMod.card]
    push_cast
    have lie_103 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have h_loc_1758 : (N : ℝ) ^ Fintype.card w.D ≤ Real.exp sc.T := by
      rw [← Real.exp_log (pow_pos lie_103 _), Real.log_pow]
      exact Real.exp_le_exp.2 integer_index_set.index_bounds.2
    rw [show 2 * sc.T = sc.T + sc.T by ring, Real.exp_add]
    exact mul_le_mul h_loc_1758 integer_index_set.mem_family (by positivity) (Real.exp_pos _).le
  have h_loc_4271 : ∀ v, ∃ definable_exists_coordinates : w.W.M.F, is_bounded_integral_filtration definable_exists_coordinates (ultrascale_ball_index sc g) ∧
      dist definable_exists_coordinates (lo.toNNReal • witt_lift_matrix_condition w.W (coefficient_family_condition_1 v)) ≤ 3 ∧
      scalar_extension_condition_1.k * integer_index_set.map_111 lo A₂ - 2 * scalar_extension_condition_1.err ≤
        scalar_extension_condition_1.D.exi_107.matrix_action_weight (toF (weighted_incidence_operator (integer_index_set.τ • ul v))) definable_exists_coordinates (ultrascale_ball_index sc g) := by
    intro v
    have h_loc_8499 : siegel_uniformization_1 (coefficient_family_condition_1 v) := ((automorphic_norm_condition_holds (ul v)).1)
    have exh_100 : Real.log (1 + NumberField.house (ul v : L)) ≤ sc.T ^ 2 :=
      log_one_add_le_sq hT (NumberField.house_nonneg _) (h_loc_8286 v)
    have hκ₂ : thi_100 (fun o => (fun z : mem_of_coordinate_extension w.D N × h_arg_11094 => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) z.1) (coefficient_family_condition_1 v o) ≠
        integer_index_set.V none o + ul v * integer_index_set.V (some (.inr integer_index_set.j)) o) ≤ (sc.T ^ 901)⁻¹ := h_loc_1740 v
    have h_mem_737 : ∀ γ ∈ A₂, observable_relation (integer_index_set.U γ) (coefficient_family_condition_1 v) := by
      intro γ hγ
      simp only [hA₂, Finset.mem_map, Function.Embedding.inl_apply] at hγ
      obtain ⟨a', -, rfl⟩ := hγ
      intro o o' h
      exact integer_index_set.initial_bound_eq a' o o' (congrArg Prod.snd h)
    exact scalar_extension_condition_1.galois_compatibility_1 (ul v) (fun v' => h_ne_174 v v') exh_100 lo h_le_1780 h_le_3419 (mem_of_coordinate_extension w.D N × h_arg_11094) hcard (coefficient_family_condition_1 v) h_loc_8499
      (fun z : mem_of_coordinate_extension w.D N × h_arg_11094 => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) z.1) hκ₂ A₂
      h_loc_8871 h_mem_737
  choose x hxI hxd hxc using h_loc_4271
  have hneg := scalar_extension_condition_1.neg matrix_reindex_condition h_le_952
  have h_loc_18941 := MeasureScaleEstimates.finite_ball_scale_estimate integer_index_set (lt_of_lt_of_le h_ne_zero_1056 integer_index_set.beta_le_mul) hle_130 hlh h_mem_156
  have con_105 := scalar_extension_condition_1.index_le_of_coeff_not_dvd
  have h_lt_505 : 0 ≤ hi / lo := div_nonneg (by linarith) hle_130.le
  have h_le_2761 : hi / lo ≤ sc.T := by
    have h1 : (1 : ℝ) - 1 / sc.T ≤ 1 := by
      have : 0 ≤ 1 / sc.T := by positivity
      linarith
    have h2 : (0 : ℝ) ≤ Fintype.card C := by positivity
    calc hi / lo ≤ (Fintype.card C : ℝ) * (1 - 1 / sc.T) := h_loc_12721
      _ ≤ (Fintype.card C : ℝ) * 1 := mul_le_mul_of_nonneg_left h1 h2
      _ ≤ sc.T := by rw [mul_one]; exact hC
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ scalar_extension_condition_1.k := by positivity
  have h_loc_2699 : hi * (scalar_extension_condition_1.err / (g.β * sc.T ^ 2)) ≤ scalar_extension_condition_1.err := by
    have hpos : 0 < g.β * sc.T ^ 2 := by positivity
    rw [mul_div_assoc', div_le_iff₀ hpos]
    exact mul_le_mul_of_nonneg_right hhi hlo_101 |>.trans_eq (by ring)
  refine ⟨matrix_reindex_condition.top w.W, matrix_reindex_condition.exi_106 w.W, witt_lift_matrix_condition w.W integer_index_set.T₁, fun v => witt_lift_matrix_condition w.W (coefficient_family_condition_1 v), y, x,
    scalar_extension_condition_1.k * integer_index_set.map_111 hi A₁ - 2 * scalar_extension_condition_1.err - (scalar_extension_condition_1.k * integer_index_set.D₁ + scalar_extension_condition_1.err), scalar_extension_condition_1.k * integer_index_set.map_111 lo A₂ - 2 * scalar_extension_condition_1.err,
    scalar_extension_condition_1.k * sum_weight_family_integrals sc.n integer_index_set.b + scalar_extension_condition_1.err / (g.β * sc.T ^ 2), h_le_5528, fun v => (automorphic_norm_condition_holds (ul v)).2, hyI, hxI, ?_, hxd,
    ?_, ?_, ?_, ?_⟩
  · simpa using h_loc_14963
  · linarith
  · intro v
    have := hxc v
    simpa [weighted_incidence_operator] using this
  · linarith
  · have hk : scalar_extension_condition_1.k * (hi * sum_weight_family_integrals sc.n integer_index_set.b) ≤
        scalar_extension_condition_1.k * (integer_index_set.map_111 hi A₁ - integer_index_set.D₁ + hi / lo * integer_index_set.map_111 lo A₂) := mul_le_mul_of_nonneg_left h_loc_18941 matrix_comparison_of_local_data
    have spe_100 : (1 + hi / lo) * 3 * (scalar_extension_condition_1.err / 3) = (1 + hi / lo) * scalar_extension_condition_1.err := by ring
    rw [spe_100]
    have h_loc_4956 : hi / lo * scalar_extension_condition_1.err ≤ sc.T * scalar_extension_condition_1.err := mul_le_mul_of_nonneg_right h_le_2761 hlo_101
    nlinarith [hk, h_loc_2699, h_loc_4956]

theorem injective_integer_family_estimate (scalar_extension_condition_1 : PairedUltrafilterData integer_index_set F) (hc : 1000 ≤ c) (h_loc_2028 : w.ball_scale_condition c sc g) (S : EquivariantResidueModel w.toMaskedCoefficientBounds cp p)
    {C : Type} [Fintype C] [Nonempty C] (hC : (Fintype.card C : ℝ) ≤ sc.T) (ul : C → 𝓞 L)
    (hul : Function.Injective fun v => p.1.ι (integer_index_set.τ • ul v)) (h_ne_174 : ∀ v v', integer_index_set.τ • ul v ≠ ((scalar_extension_condition_1.cN v' : ℤ) : 𝓞 L))
    (h_loc_8286 : ∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62)
    (h_loc_1740 : ∀ v, thi_100 (fun o => w.conjugate_integer_family 1 (w.galois_translate 1 integer_index_set.X (fun o => ul v * w.conjugate_integer_family 1 (integer_index_set.U (.inr integer_index_set.j)) o)) o ≠
      w.conjugate_integer_family 1 integer_index_set.X o + ul v * w.conjugate_integer_family 1 (integer_index_set.U (.inr integer_index_set.j)) o) ≤ (sc.T ^ 901)⁻¹)
    {lo hi : ℝ} (h_le_6179 : g.β ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ g.β * sc.T ^ 2) (h_mem_156 : integer_index_set.NumberFieldApproximationData lo hi)
    (h_loc_12721 : hi / lo ≤ (Fintype.card C : ℝ) * (1 - 1 / sc.T)) (v : C) (q : ℕ) :
    S.res.valuation_neighborhood_condition scalar_extension_condition_1.D.exi_107 (p.1.ι (integer_index_set.τ • ul v) : OnePoint (prime_field_alg_closure p.1.P)) q ≤ g.β ^ 2 * sc.T ^ 40 := by
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) < sc.T := by linarith only [hT]
  obtain ⟨-, -, h_loc_22088, -⟩ := h_loc_2028.1.2
  have h_ne_zero_1056 : (0 : ℝ) < g.β := lt_of_lt_of_le (pow_pos adj_101 _) h_loc_22088
  have hle_130 : 0 < lo := lt_of_lt_of_le h_ne_zero_1056 h_le_6179
  obtain ⟨T₀, h_loc_7208, F₁, F₂, y, x, α₁, α₂, b, h_loc_10516, hF, hy, hx, h_loc_14963, hxd, h₁, h₂, hb, hE⟩ :=
    injective_integer_family_bound scalar_extension_condition_1 hc h_loc_2028 S hC ul hul h_ne_174 h_loc_8286 h_loc_1740 h_le_6179 hlh hhi h_mem_156 h_loc_12721
  have h_loc_22453 : 0 < lo.toNNReal := Real.toNNReal_pos.2 hle_130
  have hlo_137 : lo.toNNReal ≤ hi.toNNReal := Real.toNNReal_le_toNNReal hlh
  have hθ : (0 : ℝ) < 1 / sc.T := by positivity
  have h_le_5931 : 1 / sc.T ≤ 1 := by rw [div_le_one adj_101]; linarith
  have h_loc_13620 : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ (by linarith)
  have h_loc_16945 : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ hle_130.le
  have h_mem_1936 : ((hi.toNNReal : ℝ) / (lo.toNNReal : ℝ)) ≤ (Fintype.card C : ℝ) * (1 - 1 / sc.T) := by
    rw [h_loc_13620, h_loc_16945]; exact h_loc_12721
  have hr : isi_100 (scalar_extension_condition_1.D.exi_107.exi_113 (0, 1)) ≤ scalar_extension_condition_1.err / 3 := by linarith [scalar_extension_condition_1.card_transporter_mul_card_le]
  set q₁ := max q (2 * ultrascale_ball_index sc g) with hq₁
  have hq : 2 * ultrascale_ball_index sc g ≤ q₁ := le_max_right _ _
  have key := GradedCoefficientSystem.prime_window_transform_estimate S.res scalar_extension_condition_1.D h_loc_22453 hlo_137 hθ h_le_5931 (fun v => integer_index_set.τ • ul v) hul h_mem_1936 F₂ h_loc_10516 hF hq
    x hy hx h_loc_14963 hxd h₁ h₂ hb hr v
  rw [h_loc_13620, h_loc_16945] at key
  have hmono := GradedCoefficientSystem.valuation_neighborhood_monotone S.res scalar_extension_condition_1.D.exi_107 (p.1.ι (integer_index_set.τ • ul v) : OnePoint (prime_field_alg_closure p.1.P))
    (le_max_left q (2 * ultrascale_ball_index sc g))
  have hmax : max (hi * b - α₁ - hi / lo * α₂ + (1 + hi / lo) * 3 * (scalar_extension_condition_1.err / 3)) 0 ≤ (5 + 3 * sc.T) * scalar_extension_condition_1.err :=
    max_le hE (by have := scalar_extension_condition_1.error_bound_nonneg; positivity)
  have h_loc_24037 : 1 + 1 / (1 / sc.T) = 1 + sc.T := by rw [one_div_one_div]
  calc _ ≤ _ := hmono
    _ ≤ _ := key
    _ ≤ (1 + sc.T) * ((5 + 3 * sc.T) * scalar_extension_condition_1.err) := by
      rw [h_loc_24037]; exact mul_le_mul_of_nonneg_left hmax (by linarith)
    _ ≤ g.β ^ 2 * sc.T ^ 40 := quadratic_error_le_pow hT scalar_extension_condition_1.error_bound_nonneg scalar_extension_condition_1.valuation_derivation_change_le

theorem integral_injection_bound (scalar_extension_condition_1 : PairedUltrafilterData integer_index_set F) (hc : 1000 ≤ c) (h_loc_2028 : w.ball_scale_condition c sc g) (S : EquivariantResidueModel w.toMaskedCoefficientBounds cp p)
    {C : Type} [Fintype C] [Nonempty C] (hC : (Fintype.card C : ℝ) ≤ sc.T) (ul : C → 𝓞 L)
    (hul : Function.Injective fun v => p.1.ι (integer_index_set.τ • ul v)) (h_ne_174 : ∀ v v', integer_index_set.τ • ul v ≠ ((scalar_extension_condition_1.cN v' : ℤ) : 𝓞 L))
    (h_loc_8286 : ∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62)
    (h_loc_1740 : ∀ v, thi_100 (fun o => w.conjugate_integer_family 1 (w.galois_translate 1 integer_index_set.X (fun o => ul v * w.conjugate_integer_family 1 (integer_index_set.U (.inr integer_index_set.j)) o)) o ≠
      w.conjugate_integer_family 1 integer_index_set.X o + ul v * w.conjugate_integer_family 1 (integer_index_set.U (.inr integer_index_set.j)) o) ≤ (sc.T ^ 901)⁻¹)
    {lo hi : ℝ} (h_le_6179 : g.β ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ g.β * sc.T ^ 2) (h_mem_156 : integer_index_set.NumberFieldApproximationData lo hi)
    (h_loc_12721 : hi / lo ≤ (Fintype.card C : ℝ) * (1 - 1 / sc.T)) (q : ℕ) :
    ∑ v, S.res.valuation_neighborhood_condition scalar_extension_condition_1.D.exi_107 (p.1.ι (integer_index_set.τ • ul v) : OnePoint (prime_field_alg_closure p.1.P)) q ≤ g.β ^ 2 * sc.T ^ 40 := by
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) < sc.T := by linarith only [hT]
  obtain ⟨-, -, h_loc_22088, -⟩ := h_loc_2028.1.2
  have h_ne_zero_1056 : (0 : ℝ) < g.β := lt_of_lt_of_le (pow_pos adj_101 _) h_loc_22088
  have hle_130 : 0 < lo := lt_of_lt_of_le h_ne_zero_1056 h_le_6179
  obtain ⟨T₀, h_loc_7208, F₁, F₂, y, x, α₁, α₂, b, h_loc_10516, hF, hy, hx, h_loc_14963, hxd, h₁, h₂, hb, hE⟩ :=
    injective_integer_family_bound scalar_extension_condition_1 hc h_loc_2028 S hC ul hul h_ne_174 h_loc_8286 h_loc_1740 h_le_6179 hlh hhi h_mem_156 h_loc_12721
  have h_loc_22453 : 0 < lo.toNNReal := Real.toNNReal_pos.2 hle_130
  have hlo_137 : lo.toNNReal ≤ hi.toNNReal := Real.toNNReal_le_toNNReal hlh
  have hθ : (0 : ℝ) < 1 / sc.T := by positivity
  have h_le_5931 : 1 / sc.T ≤ 1 := by rw [div_le_one adj_101]; linarith
  have h_loc_13620 : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ (by linarith)
  have h_loc_16945 : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ hle_130.le
  have h_mem_1936 : ((hi.toNNReal : ℝ) / (lo.toNNReal : ℝ)) ≤ (Fintype.card C : ℝ) * (1 - 1 / sc.T) := by
    rw [h_loc_13620, h_loc_16945]; exact h_loc_12721
  have hr : isi_100 (scalar_extension_condition_1.D.exi_107.exi_113 (0, 1)) ≤ scalar_extension_condition_1.err / 3 := by linarith [scalar_extension_condition_1.card_transporter_mul_card_le]
  set q₁ := max q (2 * ultrascale_ball_index sc g) with hq₁
  have hq : 2 * ultrascale_ball_index sc g ≤ q₁ := le_max_right _ _
  have key := GradedCoefficientSystem.weighted_transform_injective_bound S.res scalar_extension_condition_1.D h_loc_22453 hlo_137 hθ h_le_5931 (fun v => integer_index_set.τ • ul v) hul h_mem_1936 F₂ h_loc_10516 hF
    hq x hy hx h_loc_14963 hxd h₁ h₂ hb hr
  rw [h_loc_13620, h_loc_16945] at key
  have hmono : ∑ v, S.res.valuation_neighborhood_condition scalar_extension_condition_1.D.exi_107 (p.1.ι (integer_index_set.τ • ul v) : OnePoint (prime_field_alg_closure p.1.P)) q ≤
      ∑ v, S.res.valuation_neighborhood_condition scalar_extension_condition_1.D.exi_107 (p.1.ι (integer_index_set.τ • ul v) : OnePoint (prime_field_alg_closure p.1.P)) q₁ :=
    Finset.sum_le_sum fun v _ => GradedCoefficientSystem.valuation_neighborhood_monotone S.res scalar_extension_condition_1.D.exi_107 _ (le_max_left q (2 * ultrascale_ball_index sc g))
  have hmax : max (hi * b - α₁ - hi / lo * α₂ + (1 + hi / lo) * 3 * (scalar_extension_condition_1.err / 3)) 0 ≤ (5 + 3 * sc.T) * scalar_extension_condition_1.err :=
    max_le hE (by have := scalar_extension_condition_1.error_bound_nonneg; positivity)
  have h_loc_24037 : 1 / (1 / sc.T) = sc.T := one_div_one_div _
  have hnum := quadratic_error_le_pow hT scalar_extension_condition_1.error_bound_nonneg scalar_extension_condition_1.valuation_derivation_change_le
  have hpos : 0 ≤ (5 + 3 * sc.T) * scalar_extension_condition_1.err := by have := scalar_extension_condition_1.error_bound_nonneg; positivity
  calc _ ≤ _ := hmono
    _ ≤ _ := key
    _ ≤ sc.T * ((5 + 3 * sc.T) * scalar_extension_condition_1.err) := by
      rw [h_loc_24037]; exact mul_le_mul_of_nonneg_left hmax adj_101.le
    _ ≤ (1 + sc.T) * ((5 + 3 * sc.T) * scalar_extension_condition_1.err) := by nlinarith
    _ ≤ g.β ^ 2 * sc.T ^ 40 := hnum

end ExtendedRiemannHypothesis_1.GaloisAction
