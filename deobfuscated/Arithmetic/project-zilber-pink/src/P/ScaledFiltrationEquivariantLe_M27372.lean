module

public import P.RationalUltrascale_M69931
import P.TensorSubspaceMeasureBound_M67495

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace Ari_102.number_field_zeta_condition.PrimeWeightedMeasure
open UltrafilterScale
variable {R : UltrafilterScale}

theorem le_of_approximation {x y : ℝ} (K : ℝ)
    (h : ∀ ε : ℝ≥0, 0 < ε → ε ≤ 1 → x ≤ y + ε * K) : x ≤ y := by
  refine ge_of_tendsto (f := fun ε : ℝ≥0 => y + ε * K) (x := 𝓝[>] 0) ?_ ?_
  · simpa using (tendsto_const_nhds.add ((NNReal.continuous_coe.tendsto 0).mul_const K)).mono_left
      nhdsWithin_le_nhds
  · filter_upwards [Ioc_mem_nhdsGT one_pos] with ε hε using h ε hε.1 hε.2

theorem eventually_le_of_growth {f g : ℕ → ℝ} {s t : ℝ}
    (hf : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 s))
    (hg : Tendsto (fun i => g i / R.J i) (R.U : Filter ℕ) (𝓝 t)) (h : s < t) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ g i := by
  filter_upwards [index_tendsto_at_top.eventually_gt_atTop 0,
    (hg.sub hf).eventually (lt_mem_nhds (sub_pos.2 h))] with i blo_104 hi
  rw [← sub_div] at hi
  linarith [(div_pos_iff_of_pos_right blo_104).1 hi]

theorem valuation_coordinate_of_ratio_limit {f : ℕ → ℝ} {s : ℝ}
    (hf : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 s))
    (h0 : 0 < s) (h2 : s < 2) : R.max_valuation_eq_pow_mul_max_valuation f := by
  have hm : Tendsto (fun i => R.ultrafilter_scale_value i / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
    ((Real.isLittleO_pow_log_id_atTop (n := 2)).comp_tendsto index_tendsto_at_top).tendsto_div_nhds_zero
  exact (valuation_and_vanishing_of_limit (eventually_le_of_growth hm hf h0) h2 hf).1

theorem filtered_lift_exp_div {Y : prime_residue_family} (hY : R.projective_point_field_condition Y) {f : ℕ → ℝ} {s : ℝ}
    (hf : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 s)) (h0 : 0 < s) :
    R.rooted_direction_relation Y fun i => Real.exp (f i) / R.J i := by
  refine (hY (s / 2) (by positivity)).mono' (Eventually.of_forall fun i => measureReal_nonneg) ?_
  filter_upwards [eventually_le_of_growth (ZetaMeasureBounds.tendsto_linear_add_log_div (s / 2) 1) hf (by linarith),
    index_tendsto_at_top.eventually_gt_atTop 0] with i hi blo_104
  have hle : Real.exp (s / 2 * R.J i) ≤ Real.exp (f i) / R.J i := calc
    _ = Real.exp (s / 2 * R.J i + Real.log (R.J i)) / R.J i := by
      rw [Real.exp_add, Real.exp_log blo_104, mul_div_cancel_right₀ _ blo_104.ne']
    _ ≤ _ := by gcongr; linarith
  exact measureReal_mono fun ω hω => lt_of_le_of_lt hle hω

theorem product_realization_bound_1 {Z Y : prime_residue_family} {z} (int_109 : R.locus_weight_bound Z z) (hz : 0 < R.hom_100 z)
    (hY : ∀ i, Loc (Y i))
    (hi : R.admissible_error_sequence fun i => valuation_bound_weighted_family (IntegralFieldRealization.map fun ω => (Z i ω, Y i ω)) ((IntegralFieldRealization.map (Z i)).prod (IntegralFieldRealization.map (Y i))))
    (hb : R.projective_point_field_condition Y) : R.locus_weight_bound (Z + Y) z := by
  have hs : R.max_valuation_eq_pow_mul_max_valuation z := int_109.2.1 ()
  have hn : R.joint_vs_product_residue_error Z fun _ : Unit => Y := by
    refine hi.mono (fun i => measure_weight_nonneg_1 _ _) fun i => ?_
    have mZ := measurable_of_loc (int_109.1 () i)
    have measure_normalization_constant := measurable_of_loc (hY i)
    have com_124 : Measurable fun y : ℤ => fun _ : Unit => y := by fun_prop
    have := MeasurableSingletonClass.toDiscreteMeasurableSpace (α := ℤ × ℤ)
    have := MeasurableSingletonClass.toDiscreteMeasurableSpace (α := ℤ × (Unit → ℤ))
    convert weight_distance_map_le _ _ (Prod.map id fun y : ℤ => fun _ : Unit => y) using 2
    · rw [Measure.map_map (measurable_id.prodMap com_124) (mZ.prodMk measure_normalization_constant)]; rfl
    · rw [← Measure.map_prod_map _ _ measurable_id com_124, Measure.map_id, Measure.map_map com_124 measure_normalization_constant]; rfl
    all_goals infer_instance
  exact (filtered_model_lift_of_exp_bound int_109 (fun _ => hY) hn (fun _ v => v ())
    ⟨1, by simpa using filtered_lift_exp_div hb hs.tendsto_of_controlled_product hz⟩).1

theorem derivative_power_expansion {s : ℝ} (hs : 0 < s) : ∃ u, (PadicComplexValuation.inf u).AffineRelationSystem R ∧ (PadicComplexValuation.inf u).depth R = s := by
  set u : ℕ → ℕ := fun i => ⌈Real.exp (s * R.J i)⌉₊
  have hb : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i ∧ 1 < (u i : ℝ) ∧ s * R.J i ≤ Real.log (u i) ∧
      Real.log (u i) ≤ s * R.J i + Real.log 2 := by
    filter_upwards [index_tendsto_at_top.eventually_ge_atTop 1] with i hi
    have h1 : 1 < Real.exp (s * R.J i) := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by positivity)
    have hu : Real.exp (s * R.J i) ≤ u i := Nat.le_ceil _
    have hu' : (u i : ℝ) ≤ 2 * Real.exp (s * R.J i) := by
      linarith [Nat.ceil_lt_add_one (Real.exp_pos (s * R.J i)).le]
    refine ⟨hi, by linarith, (Real.le_log_iff_exp_le (by linarith)).2 hu, ?_⟩
    calc Real.log (u i) ≤ Real.log (2 * Real.exp (s * R.J i)) := Real.log_le_log (by linarith) hu'
      _ = _ := by rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]; ring
  have height_linear_forms_le := (tendsto_const_nhds (x := s)).add
    ((tendsto_const_nhds (x := Real.log 2)).div_atTop (index_tendsto_at_top (R := R)))
  rw [add_zero] at height_linear_forms_le
  have ht : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 s) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds height_linear_forms_le ?_ ?_ <;>
      filter_upwards [hb] with i ⟨blo_104, _, h2, h3⟩
    · exact (le_div_iff₀ (by linarith)).2 h2
    · rw [div_le_iff₀ (by linarith), add_mul, div_mul_cancel₀ _ (by linarith)]; linarith
  have hd : (PadicComplexValuation.inf u).depth R = s := UltrafilterScale.padic_limit_eq_of_congruent ht
  refine ⟨u, ⟨?_, ⟨s + 1, ?_⟩, fun _ _ => (by rw [hd]; exact hs)⟩, hd⟩ <;>
    filter_upwards [hb] with i ⟨blo_104, h1, _, h3⟩
  · exact_mod_cast h1
  · simp only [algebraic_relation_of_cofinite_specializations, Int.cast_natCast, Nat.abs_cast]
    change (u i : ℝ) ≤ _
    rw [← Real.exp_log (by linarith : (0 : ℝ) < u i)]
    exact Real.exp_le_exp.2 (by nlinarith [Real.log_two_lt_d9])

noncomputable def scaled_filtration_equivariant_le (R : UltrafilterScale) (𝔭 : PadicComplexValuation) (z : ℕ → ℝ) (α : ℕ) (i : ℕ) : ℝ :=
  z i - α * (Real.log (𝔭.u i) + 5 * Real.log (R.J i))

variable {𝔭 : PadicComplexValuation} {z : ℕ → ℝ}

theorem scaled_filtration_zero : scaled_filtration_equivariant_le R 𝔭 z 0 = z := by
  funext i; simp [scaled_filtration_equivariant_le]

private theorem indexed_valuation_bound (h_prime_4 : 𝔭.AffineRelationSystem R) (k : ℝ) : Tendsto
    (fun i => (Real.log (𝔭.u i) + k * Real.log (R.J i)) / R.J i) (R.U : Filter ℕ)
    (𝓝 (𝔭.depth R)) := by
  have := h_prime_4.2.1.tendsto_log_ratio_and_nonneg.1.add ((ZetaMeasureBounds.tendsto_log_div_scale_1 (R := R)).const_mul k)
  rw [mul_zero, add_zero] at this
  exact this.congr fun i => by ring

theorem depth_adjusted_limit (h_prime_4 : 𝔭.AffineRelationSystem R) (hz : R.max_valuation_eq_pow_mul_max_valuation z) (α : ℕ) :
    Tendsto (fun i => scaled_filtration_equivariant_le R 𝔭 z α i / R.J i) (R.U : Filter ℕ) (𝓝 (R.hom_100 z - α * 𝔭.depth R)) :=
  (hz.tendsto_of_controlled_product.sub ((indexed_valuation_bound h_prime_4 5).const_mul (α : ℝ))).congr fun i => by simp only [scaled_filtration_equivariant_le]; ring

variable {a b c : ℕ → ℕ} (W : ValuedEquivariantCone R a b c)

theorem truncated_geometric_transform (hn : 0 < R.n) (h_prime_4 : 𝔭.AffineRelationSystem R) (hd : 0 < 𝔭.depth R) (hz : R.max_valuation_eq_pow_mul_max_valuation z) {ρ : ℕ}
    (hρ : (ρ + 1) * 𝔭.depth R < R.hom_100 z) : W.toEquivariantCone.admissible_sequence_family 𝔭 Set.univ ρ (scaled_filtration_equivariant_le R 𝔭 z) := by
  have hle : ∀ α ≤ ρ, (α : ℝ) * 𝔭.depth R ≤ ρ * 𝔭.depth R := fun α hα => by gcongr
  have hsize : ∀ α ≤ ρ, R.max_valuation_eq_pow_mul_max_valuation (scaled_filtration_equivariant_le R 𝔭 z α) := fun α hα =>
    valuation_coordinate_of_ratio_limit (depth_adjusted_limit h_prime_4 hz α) (by linarith [hle α hα])
      (by linarith [hz.homogeneous_vanishing_bound_nonneg.2, mul_nonneg (Nat.cast_nonneg α) hd.le])
  have exists_square_parameter_configuration : ∀ α i, scaled_filtration_equivariant_le R 𝔭 z α i =
      scaled_filtration_equivariant_le R 𝔭 z (α + 1) i + (Real.log (𝔭.u i) + 5 * Real.log (R.J i)) :=
    fun α i => by simp only [scaled_filtration_equivariant_le]; push_cast; ring
  refine ⟨fun α hα => ⟨trivial, hsize α hα⟩, fun α hα => ⟨?_, ?_⟩⟩
  · refine W.eventually_log_weight_bound hn h_prime_4 hd (hsize α hα.le) (hsize _ hα) ?_
      (Eventually.of_forall fun i => le_of_eq (by rw [exists_square_parameter_configuration α i, add_assoc]))
    refine (eventually_le_of_growth (indexed_valuation_bound h_prime_4 1) (depth_adjusted_limit h_prime_4 hz (α + 1)) ?_).mono
      fun i h => by linarith
    have := hle (α + 1) hα
    push_cast at this ⊢; linarith
  · filter_upwards [ZetaMeasureBounds.tensor_subspace_measure_bound h_prime_4, index_tendsto_at_top.eventually_ge_atTop 1, h_prime_4.1]
      with i hm blo_104 hu
    have hu0 : (0 : ℝ) < 𝔭.u i := by exact_mod_cast (by omega : 0 < 𝔭.u i)
    have h5 : Real.exp (5 * Real.log (R.J i)) = R.J i ^ 5 := by
      rw [show (5 : ℝ) * _ = ((5 : ℕ) : ℝ) * Real.log (R.J i) by norm_num, ← Real.log_pow,
        Real.exp_log (by positivity)]
    rw [exists_square_parameter_configuration α, Real.exp_add, Real.exp_add, Real.exp_log hu0, h5]
    have hm' : R.J i * 𝔭.encard_ge_of_short_vector i ≤ R.J i ^ 5 * 𝔭.u i := calc
      R.J i * 𝔭.encard_ge_of_short_vector i ≤ R.J i * 𝔭.u i := mul_le_mul_of_nonneg_left hm (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_self_pow₀ blo_104 (by norm_num)) hu0.le
    calc _ ≤ R.J i ^ 5 * 𝔭.u i * Real.exp (scaled_filtration_equivariant_le R 𝔭 z (α + 1) i) :=
          mul_le_mul_of_nonneg_right hm' (Real.exp_pos _).le
      _ = _ := by ring

end Ari_102.number_field_zeta_condition.PrimeWeightedMeasure
