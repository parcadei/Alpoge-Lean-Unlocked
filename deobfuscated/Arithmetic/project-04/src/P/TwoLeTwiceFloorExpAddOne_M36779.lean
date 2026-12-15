module
public import P.EvalAppendRenameRight_M62159
public import P.Core_M98568
import P.MeasureLiftAddErrorLe_M30674
public import P.AffineRelationSystem_M06503
public import P.ExistsUniformAdjointResidualBound_M84161

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
variable [w_arith.ResidueBasisLifts.Ari_100]
open MetricCone
variable {Γ Δ : Type}
namespace Box
variable {q q' : ℕ} (B : Box q q')
end Box
private theorem _root_.w_arith.ResidueBasisLifts.coordinate_threshold_lower_bound (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [w_arith.ResidueBasisLifts.has_normalized_inverse_data (n : ℝ)] : ∀ᶠ s : Sc in w_arith.ResidueBasisLifts.valuation_bound_of_canonical_data, s.J ^ 20 ≤ s.exists_valuation_adapted_coordinates n C₀ ∧
    ∀ p : TupleClosureAxioms C₀ s.J, (((p.1 : ℕ) ^ n : ℕ) : ℝ) * s.J ^ 20 ≤ s.exists_valuation_adapted_coordinates n C₀ := by
  filter_upwards [w_arith.ResidueBasisLifts.eventually_pairing_and_power_bounds n h,
    w_arith.ResidueBasisLifts.eventually_le_scale 1 (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num))] with s hs blo_104
  have h1 : 1 ≤ 2 * s.J ^ C₀ := by linarith [one_le_pow₀ (n := C₀) blo_104]
  refine ⟨le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ h1)) hs.2.2, fun p => le_trans ?_ hs.2.2⟩
  push_cast
  gcongr
  exact (pow_le_pow_left₀ (by positivity) p.2.2 n).trans (pow_le_pow_right₀ h1 (by omega))
private theorem projective_point_condition_mono_1 {J a q : ℝ} (blo_104 : 2 ≤ J) (ha : 0 ≤ a) (h : a * J ^ 15 ≤ q) (hq : 0 < q) :
    a ≤ q ∧ 64 * (a / q) ≤ J⁻¹ ^ 5 := by
  have hlo_156 : (64 : ℝ) ≤ J ^ 10 := le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two blo_104 10)
  refine ⟨(le_mul_of_one_le_right ha (one_le_pow₀ (by linarith))).trans h, ?_⟩
  rw [inv_pow, ← mul_div_assoc, ← one_div, div_le_div_iff₀ hq (by positivity), one_mul]
  calc 64 * a * J ^ 5 ≤ J ^ 10 * a * J ^ 5 := by gcongr
    _ = a * J ^ 15 := by ring
    _ ≤ q := h
private theorem _root_.w_arith.ResidueBasisLifts.family_above_threshold (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [w_arith.ResidueBasisLifts.has_normalized_inverse_data (n : ℝ)] : ∀ᶠ s : Sc in w_arith.ResidueBasisLifts.valuation_bound_of_canonical_data, ∀ (q : ℕ) [NeZero q] (X : characteristic_locus → ZMod q)
    (c : ℤ), s.exists_valuation_adapted_coordinates n C₀ ≤ q → siegel_uniformization_1 X → ∀ p : TupleClosureAxioms C₀ s.J, ∃ E : characteristic_locus → ZMod ((p.1 : ℕ) ^ n), siegel_uniformization_1 E ∧
      thi_100 (fun ω => E ω ≠ derivation_residue_set _ (fun ω => exists_uniform_adjoint_residual_bound X ω - c) ω) ≤ s.J⁻¹ ^ 5 := by
  filter_upwards [w_arith.ResidueBasisLifts.coordinate_threshold_lower_bound n h,
    w_arith.ResidueBasisLifts.eventually_le_scale 2 (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num))] with s hs blo_104 q _ X c hq hX p
  have hq' : (s.exists_valuation_adapted_coordinates n C₀ : ℝ) ≤ q := by exact_mod_cast hq
  have h_lt_190 : s.J ^ 15 ≤ s.J ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  obtain ⟨hm, hτ⟩ := projective_point_condition_mono_1 blo_104 (Nat.cast_nonneg ((p.1 : ℕ) ^ n)) (q := q)
    (le_trans (by gcongr) ((hs.2 p).trans hq')) (by exact_mod_cast NeZero.pos q)
  obtain ⟨E, hE, -, hle_121⟩ := ResidueSums.exists_subquotient_order_hom (Nat.cast_le.1 hm) hX (ResidueSums.indep_const_of_loc hX.1)
  refine ⟨fun ω => E ω - c, hE.comp (uniform_fibers_of_equiv (Equiv.subRight (c : ZMod ((p.1 : ℕ) ^ n)))),
    (ResidueSums.complement_bound_mono hle_121 fun ω e => by simp [derivation_residue_set, exists_uniform_adjoint_residual_bound, e]).trans ?_⟩
  linarith [(by positivity : 0 ≤ (((p.1 : ℕ) ^ n : ℕ) : ℝ) / q)]
theorem _root_.w_arith.ResidueBasisLifts.eventually_encoding_size_bounds_1 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [w_arith.ResidueBasisLifts.has_normalized_inverse_data (n : ℝ)] : ∀ᶠ s : Sc in w_arith.ResidueBasisLifts.valuation_bound_of_canonical_data, ∀ (q : ℕ) [NeZero q] (X : characteristic_locus → ZMod q),
    s.exists_valuation_adapted_coordinates n C₀ ≤ q → siegel_uniformization_1 X → EncodingSizeBounds s n C₀ (exists_uniform_adjoint_residual_bound X) := by
  filter_upwards [w_arith.ResidueBasisLifts.family_above_threshold n h,
    w_arith.ResidueBasisLifts.eventually_le_scale 0 (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num))] with s hs blo_104 q _ X hq hX
  refine ⟨hX.1.comp fun x => (x.val : ℤ), fun p => ?_⟩
  obtain ⟨E, hE, hτ⟩ := hs q X 0 hq hX p
  simp only [sub_zero] at hτ
  exact ⟨E, hE, hτ.trans (le_mul_of_one_le_left (by positivity) one_le_two)⟩
theorem _root_.w_arith.ResidueBasisLifts.exists_prime_power_residue_map : ∀ᶠ s : Sc in w_arith.ResidueBasisLifts.valuation_bound_of_canonical_data, ∀ {n C₀ : ℕ} {V : characteristic_locus → ℤ}, EncodingSizeBounds s n C₀ V → ∀ p : TupleClosureAxioms C₀ s.J,
    ∃ E : characteristic_locus → ZMod ((p.1 : ℕ) ^ n), prime_power_residue_family_condition s E V := by
  filter_upwards [w_arith.ResidueBasisLifts.eventually_le_scale 2 (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num))] with s blo_104 n C₀ V hV p
  obtain ⟨E, hE, hτ⟩ := hV.2 p
  refine ⟨E, hE, hτ.trans ?_⟩
  calc 2 * s.J⁻¹ ^ 5 ≤ s.J * s.J⁻¹ ^ 5 := by gcongr
    _ = s.J⁻¹ ^ 4 := by field_simp
theorem _root_.w_arith.ResidueBasisLifts.eventually_bin_entropy_bound (c : ℕ)
    (h_loc_7519 : 4 * c + 1 ≤ w_arith.ResidueBasisLifts.Ari_100.be) : ∀ᶠ s : Sc in w_arith.ResidueBasisLifts.valuation_bound_of_canonical_data, ∀ τ N : ℝ, 0 ≤ τ → τ ≤ s.J⁻¹ ^ 3 → N ≤ s.J →
    s.lam ^ c * √(Real.binEntropy τ + τ * N) ≤ s.inu_100 c := by
  filter_upwards [w_arith.ResidueBasisLifts.eventually_mul_pow_le_scale 3 (4 * c) (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num)) (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.ResidueBasisLifts.eventually_le_scale 1 (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num)),
    w_arith.ResidueBasisLifts.eventually_le_scale_parameter 1 (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num))] with s hc blo_104 hl τ N h0 hτ hN
  clear h_loc_7519
  have h_loc_16021 : 0 < s.J := by linarith
  have hi : s.J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ blo_104
  have h32 : s.J⁻¹ ^ 3 ≤ s.J⁻¹ ^ 2 := pow_le_pow_of_le_one (by positivity) hi (by norm_num)
  have hH : Real.binEntropy τ ≤ 2 * s.J⁻¹ :=
    (ResidueSums.bin_entropy_le_two_mul_sqrt h0 (hτ.trans (pow_le_one₀ (by positivity) hi))).trans
      (by gcongr; exact Real.sqrt_le_iff.2 ⟨by positivity, hτ.trans h32⟩)
  have h_le_6668 : τ * N ≤ s.J⁻¹ :=
    calc τ * N ≤ τ * s.J := by gcongr
      _ ≤ s.J⁻¹ ^ 2 * s.J := by gcongr; exact hτ.trans h32
      _ = s.J⁻¹ := by field_simp
  have hsq : √(Real.binEntropy τ + τ * N) ≤ s.lam⁻¹ ^ (2 * c) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, le_trans (show _ ≤ 3 * s.J⁻¹ by linarith) ?_⟩
    rw [← pow_mul, inv_pow, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ h_loc_16021 (by positivity), one_mul,
      show 2 * c * 2 = 4 * c by ring]
    exact hc
  calc s.lam ^ c * √(Real.binEntropy τ + τ * N) ≤ s.lam ^ c * s.lam⁻¹ ^ (2 * c) := by gcongr
    _ = s.inu_100 c := by rw [Sc.inu_100, two_mul, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by positivity)]; simp
open Classical in
private theorem approx_uniform_iff {J z : ℝ} {L : characteristic_locus → ℤ} : locus_weight_bound J z L ↔ Loc L ∧ ∀ A : Set ℤ, |thi_100 (fun ω => L ω ∈ A) -
    𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0| ≤ J⁻¹ ^ 5 := by
  have box : ∀ A : Set ℤ, (𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0) =
      (((Finset.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).filter (· ∈ A)).card : ℝ) / (2 * ⌊Real.exp z⌋ + 1) := fun A => by
    have c : (Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊).card = 2 * ⌊Real.exp z⌋₊ + 1 := by
      rw [Int.card_Icc]; omega
    rw [Finset.expect_eq_sum_div_card, Finset.sum_boole, c, ← Int.natCast_floor_eq_floor (Real.exp_pos z).le]
    push_cast
    rfl
  have count : ∀ {I : Finset prime_measure_index}, DependsOn L (I : Set prime_measure_index) → ∀ A : Set ℤ,
      thi_100 (fun ω => L ω ∈ A) = finite_event_weight I fun ω => L ω ∈ A := fun hI A => event_weight_eq_finite_weight fun _ _ e => by rw [hI e]
  simp only [box]
  exact ⟨fun ⟨I, hI, h⟩ => ⟨⟨I, depends_on_iff_kernel_condition.2 hI⟩, fun A => count (depends_on_iff_kernel_condition.2 hI) A ▸ h A⟩,
    fun ⟨⟨I, hI⟩, h⟩ => ⟨I, depends_on_iff_kernel_condition.1 hI, fun A => count hI A ▸ h A⟩⟩
private theorem two_le_twice_floor_exp_add_one {z : ℝ} (hz : 0 ≤ z) : 2 ≤ 2 * ⌊Real.exp z⌋₊ + 1 := by
  have : 1 ≤ ⌊Real.exp z⌋₊ := Nat.le_floor (by simpa using hz)
  omega
open Classical in
private theorem measure_eq_interval_average {z : ℝ} (hz : 0 ≤ z) (l : ℕ) (A : Set ℤ) : thi_100 (fun ω => sized_of_auxiliary_bounds z l ω ∈ A) =
    𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0 := by
  have hX := ResidueSums.uniformization_of_modulus_ge_two (two_le_twice_floor_exp_add_one hz) l
  refine (ResidueSums.event_measure_eq_average hX fun x => (x.val : ℤ) + -⌊Real.exp z⌋₊ ∈ A).trans
    ((ResidueSums.zmod_expectation_eq_interval _ _ fun a => if a ∈ A then (1 : ℝ) else 0).trans (Finset.expect_congr ?_ fun _ _ => rfl))
  ext a
  rw [Finset.mem_Ico, Finset.mem_Icc]
  omega
private theorem loc_exp_real (z : ℝ) (l : ℕ) : Loc (sized_of_auxiliary_bounds z l) :=
  Loc.comp ⟨_, depends_on_single_prime_index _ l⟩ fun x : ZMod (2 * ⌊Real.exp z⌋₊ + 1) => (x.val : ℤ) - ⌊Real.exp z⌋₊
theorem _root_.w_arith.ResidueBasisLifts.encoding_size_of_weight_bound (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [w_arith.ResidueBasisLifts.has_normalized_inverse_data (n : ℝ)] : ∀ᶠ s : Sc in w_arith.ResidueBasisLifts.valuation_bound_of_canonical_data, ∀ (z : ℝ) (L : characteristic_locus → ℤ),
    s.FinitePlacePairing n C₀ ≤ z → locus_weight_bound s.J z L → EncodingSizeBounds s n C₀ L := by
  filter_upwards [w_arith.ResidueBasisLifts.family_above_threshold n h,
    w_arith.ResidueBasisLifts.eventually_pairing_and_power_bounds n h,
    w_arith.ResidueBasisLifts.eval_threshold_atom 1 (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num))] with s hs hD ht z L hz hL
  have h_loc_8439 : 0 ≤ z := by linarith [hD.1]
  refine ⟨hL.exists_column_choice_for_det_product, fun p => ?_⟩
  have hq : s.exists_valuation_adapted_coordinates n C₀ ≤ 2 * ⌊Real.exp z⌋₊ + 1 := by
    have : s.exists_valuation_adapted_coordinates n C₀ ≤ ⌊Real.exp z⌋₊ :=
      Nat.le_floor ((Real.le_exp_log _).trans (Real.exp_le_exp.2 hz))
    omega
  obtain ⟨E, hE, hτ⟩ := hs _ _ ⌊Real.exp z⌋₊ hq (ResidueSums.uniformization_of_modulus_ge_two (two_le_twice_floor_exp_add_one h_loc_8439) 0) p
  obtain ⟨I, hI, hI'⟩ := ResidueSums.exists_common_number_field_extension (loc_exp_real z 0) hL.exists_column_choice_for_det_product
  obtain ⟨g, -, hg⟩ := exists_residue_coupling_1 hI hI' (ε := s.J⁻¹ ^ 5) fun A => by
    rw [measure_eq_interval_average h_loc_8439]
    exact (abs_sub_le_iff.1 ((approx_uniform_iff.1 hL).2 A)).2
  replace hτ := (frame_matrix_reindex_eq g (ResidueSums.loc_map_two hE.1 (loc_exp_real z 0) fun e v => e ≠ (v : ZMod _))).trans_le hτ
  refine ⟨prime_power_lift_condition_reindex g E, hE.prime_power_lift_condition_reindex g, le_trans (ResidueSums.measure_le_add_of_cover fun ω h₁ h₂ => ?_) ((add_le_add hτ hg).trans_eq (by ring))⟩
  rw [derivation_residue_set, ← not_not.1 h₂]
  exact h₁
theorem _root_.w_arith.ResidueBasisLifts.shifted_exponentials_ne (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [w_arith.ResidueBasisLifts.has_normalized_inverse_data (n : ℝ)] : ∀ᶠ s : Sc in w_arith.ResidueBasisLifts.valuation_bound_of_canonical_data, ∀ (z : ℝ) (l l' : ℕ), 30 * s.FinitePlacePairing n C₀ ≤ z →
    prime_measure_parameter (z / 2 + s.FinitePlacePairing n C₀) l ≠ prime_measure_parameter (z - Real.log (nat_floor_exp_half z)) l' →
    let X := sized_of_auxiliary_bounds (z / 2 + s.FinitePlacePairing n C₀) l
    let Y := sized_of_auxiliary_bounds (z - Real.log (nat_floor_exp_half z)) l'
    let L := fun ω => X ω + nat_floor_exp_half z * Y ω
    locus_weight_bound s.J z L ∧
    (∀ v : ℤ, |(v : ℝ)| ≤ s.lam → ∃ g : residue_coordinate_space,
      thi_100 (fun ω => prime_power_lift_condition_reindex g (exi_114 X Y) ω ≠ (X ω + v * Y ω, Y ω)) ≤ s.J⁻¹ ^ 5) ∧
    ∀ p : TupleClosureAxioms C₀ s.J, ∃ E : characteristic_locus → ZMod ((p.1 : ℕ) ^ n), siegel_uniformization_1 E ∧ Indep E L ∧
      thi_100 (fun ω => E ω ≠ derivation_residue_set _ Y ω) ≤ s.J⁻¹ ^ 5 := by
  filter_upwards [w_arith.ResidueBasisLifts.coordinate_threshold_lower_bound n h,
    w_arith.ResidueBasisLifts.eventually_le_scale 2 (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num)),
    w_arith.ResidueBasisLifts.eventually_scale_bounds] with s hs blo_104 hpos z l l' hz ne X Y L
  set D : ℝ := (s.exists_valuation_adapted_coordinates n C₀ : ℝ)
  have h_lt_190 : ∀ a : ℝ, a ≤ s.J ^ 5 → a * s.J ^ 15 ≤ D := fun a ha =>
    le_trans (by rw [show 20 = 5 + 15 from rfl, pow_add]; gcongr) hs.1
  have h_le_6234 : s.J ≤ s.J ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
  have hD : 2 ≤ D := (blo_104.trans (le_self_pow₀ (by linarith) (by norm_num))).trans hs.1
  have hD0 : 0 < D := by linarith
  have lie_derivation_defects : Real.exp (s.FinitePlacePairing n C₀) = D := Real.exp_log hD0
  have hΔ : 0 ≤ s.FinitePlacePairing n C₀ := Real.log_nonneg (by linarith)
  have hx : D ^ 2 ≤ Real.exp (z / 2) := by
    rw [← lie_derivation_defects, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  have hQ : 0 < nat_floor_exp_half z := Nat.floor_pos.2 (Real.one_le_exp (by linarith))
  have specialize_integer_variables : Real.exp z = Real.exp (z / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  obtain ⟨⟨hA, hB, hM₁, hM₂⟩, hk, e₁, e₂, e₃, e₄⟩ := ResidueSums.exists_interval_parameters hD hx (A := ⌊Real.exp (z / 2 + s.FinitePlacePairing n C₀)⌋₊)
    (B := ⌊Real.exp (z - Real.log (nat_floor_exp_half z))⌋₊) (Q := nat_floor_exp_half z) (M := ⌊Real.exp z⌋₊) (by rw [Real.exp_add, lie_derivation_defects]) rfl
    (by rw [Real.exp_sub, Real.exp_log (by exact_mod_cast hQ), specialize_integer_variables]) (by rw [specialize_integer_variables]) rfl
  have : NeZero (nat_floor_exp_half z) := ⟨hQ.ne'⟩
  have : NeZero ((2 * ⌊Real.exp (z / 2 + s.FinitePlacePairing n C₀)⌋₊ + 1) / nat_floor_exp_half z) := ⟨fun e => by
    rw [e, Nat.cast_zero] at hk
    linarith⟩
  have hXY := uniform_pair_iff.2 ⟨ResidueSums.uniformization_of_modulus_ge_two (l := l) (by omega), ResidueSums.uniformization_of_modulus_ge_two (l := l') (by omega),
    ResidueSums.indep_coordinate_rest ne⟩
  have small := (projective_point_condition_mono_1 blo_104 zero_le_one (h_lt_190 1 (by linarith)) hD0).2
  have eval_zero_combination_eq_sq : 6 / D = 6 * (1 / D) := by ring
  have h0 : 0 ≤ 1 / D := by positivity
  refine ⟨approx_uniform_iff.2 ⟨ResidueSums.loc_map_two (loc_exp_real _ l) (loc_exp_real _ l') fun a b => a + nat_floor_exp_half z * b, fun A =>
    (ResidueSums.interval_probability_error_bound rfl hXY hM₁ hM₂ A).trans (by linarith)⟩, fun v wed_100 => ?_, fun p => ?_⟩
  · obtain ⟨g, hg⟩ := ResidueSums.shear_probability_error_le hXY v
    refine ⟨g, hg.trans ?_⟩
    have hv' := (projective_point_condition_mono_1 blo_104 (abs_nonneg (v : ℝ)) (h_lt_190 _ (by linarith [hpos.2.2])) hD0).2
    calc _ ≤ |(v : ℝ)| * (2 / D) := by rw [mul_div_assoc]; gcongr
      _ = 2 * (|(v : ℝ)| / D) := by ring
      _ ≤ _ := by linarith [(by positivity : 0 ≤ |(v : ℝ)| / D)]
  ·
    have hm : (((p.1 : ℕ) ^ n : ℕ) : ℝ) * 4 * s.J ^ 15 ≤ D := by
      refine le_trans ?_ (hs.2 p)
      rw [mul_assoc, show 20 = 5 + 15 from rfl, pow_add]
      gcongr
      exact le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two blo_104 5)
    obtain ⟨hm₁, hm₂⟩ := projective_point_condition_mono_1 blo_104 (Nat.cast_nonneg ((p.1 : ℕ) ^ n)) (le_trans (by linarith) hk) (by linarith)
    obtain ⟨E, hE, hi, hτ⟩ := ResidueSums.exists_residue_coupling rfl (Nat.cast_le.1 hm₁) hXY
    have h_loc_16021 : 0 ≤ s.J⁻¹ ^ 5 := by positivity
    exact ⟨E, hE, hi, hτ.trans (by linarith)⟩
end Ari_102.PrimeLocalAnalysis
