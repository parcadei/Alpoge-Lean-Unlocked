module

public import P.RationalUltrascale_M69931
import P.TensorSubspaceMeasureBound_M67495

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace Ari_102.number_field_zeta_condition.PrimeWeightedMeasure
open UltrafilterScale
variable {R : UltrafilterScale}

theorem le_of_approximation {x y : ℝ} (K : ℝ) (h : ∀ ε : ℝ≥0, 0 < ε → ε ≤ 1 → x ≤ y + ε * K) : x ≤ y := by
  have lim : Tendsto (fun ε : ℝ≥0 => y + ε * K) (𝓝[>] 0) (𝓝 y) :=
    ((by fun_prop : Continuous fun ε : ℝ≥0 => y + ε * K).tendsto' 0 y (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds one_pos)] with ε pos le
  exact h ε pos le

theorem eventually_le_of_growth {f g : ℕ → ℝ} {s t : ℝ} (hf : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 s))
    (hg : Tendsto (fun i => g i / R.J i) (R.U : Filter ℕ) (𝓝 t)) (h : s < t) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ g i := by
  filter_upwards [hf.eventually_lt hg h, FinitePrimeMeasures.eventually_index_pos] with i hi blo_104
  exact ((div_lt_div_iff_of_pos_right blo_104).1 hi).le

theorem valuation_coordinate_of_ratio_limit {f : ℕ → ℝ} {s : ℝ} (hf : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 s))
    (h0 : 0 < s) (h2 : s < 2) : R.max_valuation_eq_pow_mul_max_valuation f :=
  (valuation_and_vanishing_of_limit (eventually_le_of_growth ((Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp index_tendsto_at_top)
    hf h0) h2 hf).1

theorem filtered_lift_exp_div {Y : prime_residue_family} (hY : R.projective_point_field_condition Y) {f : ℕ → ℝ} {s : ℝ}
    (hf : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 s)) (h0 : 0 < s) :
    R.rooted_direction_relation Y fun i => Real.exp (f i) / R.J i := by
  refine admissible_error_sequence.mono' (hY (s / 2) (half_pos h0)) (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [eventually_le_of_growth (ZetaMeasureBounds.tendsto_linear_add_log_div (s / 2) 1) hf (half_lt_self h0), FinitePrimeMeasures.eventually_index_pos] with i hi blo_104
  refine measureReal_mono fun ω hω => ?_
  rw [Set.mem_ofPred_eq] at hω ⊢
  refine lt_of_le_of_lt ?_ hω
  rw [le_div_iff₀ blo_104, ← Real.exp_log blo_104, ← Real.exp_add, Real.exp_log blo_104]
  exact Real.exp_le_exp.2 (by linarith)

theorem product_realization_bound_1 {Z Y : prime_residue_family} {z} (int_109 : R.locus_weight_bound Z z) (hz : 0 < R.hom_100 z) (hY : ∀ i, Loc (Y i))
    (hi : R.admissible_error_sequence fun i => valuation_bound_weighted_family (IntegralFieldRealization.map fun ω => (Z i ω, Y i ω)) ((IntegralFieldRealization.map (Z i)).prod (IntegralFieldRealization.map (Y i))))
    (hb : R.projective_point_field_condition Y) : R.locus_weight_bound (Z + Y) z := by
  have ind : R.joint_vs_product_residue_error Z fun _ : Unit => Y := by
    refine hi.mono (fun _ => measure_weight_nonneg_1 _ _) fun i => ?_
    have := weight_distance_map_le (IntegralFieldRealization.map fun ω => (Z i ω, Y i ω)) ((IntegralFieldRealization.map (Z i)).prod (IntegralFieldRealization.map (Y i)))
      (Prod.map id fun y (_ : Unit) => y)
    rwa [Measure.map_map Measurable.of_discrete ((measurable_of_loc (int_109.1 () i)).prodMk (measurable_of_loc (hY i))),
      ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
      Measure.map_map Measurable.of_discrete (measurable_of_loc (hY i))] at this
  refine (filtered_model_lift_of_exp_bound int_109 (fun _ => hY) ind (fun _ y => y ()) ⟨1, ?_⟩).1
  simpa only [one_mul] using filtered_lift_exp_div hb (int_109.2.1 ()).tendsto_of_controlled_product hz

theorem derivative_power_expansion {s : ℝ} (hs : 0 < s) : ∃ u, (PadicComplexValuation.inf u).AffineRelationSystem R ∧ (PadicComplexValuation.inf u).depth R = s := by
  let u : ℕ → ℕ := fun i => ⌈Real.exp (s * R.J i)⌉₊
  have low : ∀ i, Real.exp (s * R.J i) ≤ u i := fun i => Nat.le_ceil _
  have up : ∀ᶠ i in (R.U : Filter ℕ), (u i : ℝ) ≤ Real.exp (s * R.J i + 1 * Real.log (R.J i)) := by
    filter_upwards [index_tendsto_at_top.eventually_ge_atTop 2] with i blo_104
    have one : 1 ≤ Real.exp (s * R.J i) := Real.one_le_exp (by positivity)
    have ceil : (u i : ℝ) < Real.exp (s * R.J i) + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    rw [one_mul, Real.exp_add, Real.exp_log (by positivity)]
    nlinarith
  have depth : (PadicComplexValuation.inf u).depth R = s := by
    refine UltrafilterScale.padic_limit_eq_of_congruent
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' (ZetaMeasureBounds.tendsto_linear_add_log_div s 0) (ZetaMeasureBounds.tendsto_linear_add_log_div s 1) ?_ ?_)
    · filter_upwards [FinitePrimeMeasures.eventually_index_pos] with i blo_104
      refine div_le_div_of_nonneg_right ?_ blo_104.le
      rw [zero_mul, add_zero]
      exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le (low i))).2 (low i)
    · filter_upwards [up, FinitePrimeMeasures.eventually_index_pos] with i hi blo_104
      exact div_le_div_of_nonneg_right ((Real.log_le_iff_le_exp ((Real.exp_pos _).trans_le (low i))).2 hi) blo_104.le
  refine ⟨u, ⟨?_, ⟨s + 1, ?_⟩, fun _ _ => depth ▸ hs⟩, depth⟩
  · filter_upwards [FinitePrimeMeasures.eventually_index_pos] with i blo_104
    exact Nat.lt_ceil.2 (by simpa using mul_pos hs blo_104)
  · filter_upwards [up, FinitePrimeMeasures.eventually_index_pos] with i hi blo_104
    rw [Int.cast_natCast, Nat.abs_cast]
    refine hi.trans (Real.exp_le_exp.2 ?_)
    linarith [Real.log_le_self blo_104.le]

noncomputable def scaled_filtration_equivariant_le (R : UltrafilterScale) (𝔭 : PadicComplexValuation) (z : ℕ → ℝ) (α : ℕ) (i : ℕ) : ℝ :=
  z i - α * (Real.log (𝔭.u i) + 5 * Real.log (R.J i))

variable {𝔭 : PadicComplexValuation} {z : ℕ → ℝ}

theorem scaled_filtration_zero : scaled_filtration_equivariant_le R 𝔭 z 0 = z := by
  funext i
  simp [scaled_filtration_equivariant_le]

private theorem indexed_valuation_bound (h_prime_4 : 𝔭.AffineRelationSystem R) (k : ℝ) : Tendsto
    (fun i => (Real.log (𝔭.u i) + k * Real.log (R.J i)) / R.J i) (R.U : Filter ℕ) (𝓝 (𝔭.depth R)) := by
  simpa only [add_div, mul_div_assoc, mul_zero, add_zero, PadicComplexValuation.depth] using
    h_prime_4.2.1.tendsto_log_ratio_and_nonneg.1.add (ZetaMeasureBounds.tendsto_log_div_scale_1.const_mul k)

theorem depth_adjusted_limit (h_prime_4 : 𝔭.AffineRelationSystem R) (hz : R.max_valuation_eq_pow_mul_max_valuation z) (α : ℕ) :
    Tendsto (fun i => scaled_filtration_equivariant_le R 𝔭 z α i / R.J i) (R.U : Filter ℕ) (𝓝 (R.hom_100 z - α * 𝔭.depth R)) := by
  simpa only [scaled_filtration_equivariant_le, sub_div, mul_div_assoc] using hz.tendsto_of_controlled_product.sub ((indexed_valuation_bound h_prime_4 5).const_mul (α : ℝ))

variable {a b c : ℕ → ℕ} (W : ValuedEquivariantCone R a b c)

theorem truncated_geometric_transform (hn : 0 < R.n) (h_prime_4 : 𝔭.AffineRelationSystem R) (hd : 0 < 𝔭.depth R) (hz : R.max_valuation_eq_pow_mul_max_valuation z) {ρ : ℕ}
    (hρ : (ρ + 1) * 𝔭.depth R < R.hom_100 z) : W.toEquivariantCone.admissible_sequence_family 𝔭 Set.univ ρ (scaled_filtration_equivariant_le R 𝔭 z) := by
  have above : ∀ α ≤ ρ, 𝔭.depth R < R.hom_100 z - α * 𝔭.depth R := fun α hα => by
    have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hα) hd.le
    linarith
  have size : ∀ α ≤ ρ, R.max_valuation_eq_pow_mul_max_valuation (scaled_filtration_equivariant_le R 𝔭 z α) := fun α hα =>
    valuation_coordinate_of_ratio_limit (depth_adjusted_limit h_prime_4 hz α) (hd.trans (above α hα))
      ((sub_le_self _ (by positivity)).trans_lt hz.homogeneous_vanishing_bound_nonneg.2)
  refine ⟨fun α hα => ⟨trivial, size α hα⟩, fun α hα => ⟨?_, ?_⟩⟩
  · refine W.eventually_log_weight_bound hn h_prime_4 hd (size α hα.le) (size _ hα) ?_ (Eventually.of_forall fun i => le_of_eq ?_)
    · simpa only [one_mul] using eventually_le_of_growth (indexed_valuation_bound h_prime_4 1) (depth_adjusted_limit h_prime_4 hz _) (above (α + 1) hα)
    · simp only [scaled_filtration_equivariant_le]
      push_cast
      ring
  · filter_upwards [ZetaMeasureBounds.tensor_subspace_measure_bound h_prime_4, h_prime_4.1, index_tendsto_at_top.eventually_ge_atTop 1] with i hm hu blo_104
    have e : scaled_filtration_equivariant_le R 𝔭 z α i = Real.log (R.J i ^ 5 * 𝔭.u i) + scaled_filtration_equivariant_le R 𝔭 z (α + 1) i := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      simp only [scaled_filtration_equivariant_le]
      push_cast
      ring
    rw [e, Real.exp_add, Real.exp_log (by positivity)]
    calc R.J i * 𝔭.encard_ge_of_short_vector i * _ ≤ R.J i * 𝔭.u i * _ := by gcongr
      _ ≤ _ := by
        gcongr
        exact le_self_pow₀ blo_104 (by norm_num)

end Ari_102.number_field_zeta_condition.PrimeWeightedMeasure
