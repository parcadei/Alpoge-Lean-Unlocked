module

public import P.EvalAppendRenameRight_M62159
public import P.Core_M98568
import P.MeasureLiftAddErrorLe_M30674

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone

variable {Γ Δ : Type}

def exists_uniform_adjoint_residual_bound {q : ℕ} (X : characteristic_locus → ZMod q) : characteristic_locus → ℤ := fun ω => ((X ω).val : ℤ)
def derivation_residue_set (m : ℕ) (V : characteristic_locus → ℤ) : characteristic_locus → ZMod m := fun ω => (V ω : ZMod m)
def valuation_of_directional_difference {q : ℕ} (X : characteristic_locus → ZMod q) (V : characteristic_locus → ℤ) : characteristic_locus → ZMod q := fun ω => X ω + (V ω : ZMod q)
def prime_power_residue_family_condition (s : Sc) {m : ℕ} [NeZero m] (E : characteristic_locus → ZMod m) (V : characteristic_locus → ℤ) : Prop :=
  siegel_uniformization_1 E ∧ thi_100 (fun ω => E ω ≠ derivation_residue_set m V ω) ≤ s.J⁻¹ ^ 4
instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩
instance (p : Nat.Primes) : NeZero (p : ℕ) := ⟨p.2.ne_zero⟩
def EncodingSizeBounds (s : Sc) (n C₀ : ℕ) (V : characteristic_locus → ℤ) : Prop := Loc V ∧ ∀ p : TupleClosureAxioms C₀ s.J,
  ∃ E : characteristic_locus → ZMod ((p.1 : ℕ) ^ n), siegel_uniformization_1 E ∧ thi_100 (fun ω => E ω ≠ derivation_residue_set _ V ω) ≤ 2 * s.J⁻¹ ^ 5
open Classical in
def locus_weight_bound (J z : ℝ) (L : characteristic_locus → ℤ) : Prop :=
  ∃ I, RelationTerm.power_series_evaluation_condition (Setoid.ker L) I ∧ ∀ A : Set ℤ, |finite_event_weight I (fun ω => L ω ∈ A) -
    (((Finset.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).filter (· ∈ A)).card : ℝ) / (2 * ⌊Real.exp z⌋ + 1)| ≤ J⁻¹ ^ 5
def sized_of_auxiliary_bounds (z : ℝ) (l : ℕ) : characteristic_locus → ℤ := fun ω => exists_uniform_adjoint_residual_bound (exists_geometric_bound_of_generators (2 * ⌊Real.exp z⌋₊ + 1) l) ω - ⌊Real.exp z⌋₊
def prime_measure_parameter (z : ℝ) (l : ℕ) : prime_measure_index := sum_sq_norm_inner_matrix_mul_vec_eq (2 * ⌊Real.exp z⌋₊ + 1) l

structure Box (q q' : ℕ) where
  prime_level : ℕ
  prime_exponent : ℕ
  ne : sum_sq_norm_inner_matrix_mul_vec_eq q prime_level ≠ sum_sq_norm_inner_matrix_mul_vec_eq q' prime_exponent
  g : ℕ → residue_coordinate_space
  g_add : ∀ v v', g (v + v') = g v * g v'
  exists_polynomial_lift_with_support : ∀ v, Renaming (g v).1 {sum_sq_norm_inner_matrix_mul_vec_eq q prime_level, sum_sq_norm_inner_matrix_mul_vec_eq q' prime_exponent}
  coordinate_variable : ∀ v : ℕ, prime_power_lift_condition_reindex (g v) (exists_geometric_bound_of_generators q prime_level) = valuation_of_directional_difference (exists_geometric_bound_of_generators q prime_level) fun ω => v * exists_uniform_adjoint_residual_bound (exists_geometric_bound_of_generators q' prime_exponent) ω
  directional_valuation : ∀ v, prime_power_lift_condition_reindex (g v) (exists_geometric_bound_of_generators q' prime_exponent) = exists_geometric_bound_of_generators q' prime_exponent
namespace Box
variable {q q' : ℕ} (B : Box q q')
abbrev X : characteristic_locus → ZMod q := exists_geometric_bound_of_generators q B.prime_level
abbrev Y : characteristic_locus → ZMod q' := exists_geometric_bound_of_generators q' B.prime_exponent
abbrev I : Finset prime_measure_index := {sum_sq_norm_inner_matrix_mul_vec_eq q B.prime_level, sum_sq_norm_inner_matrix_mul_vec_eq q' B.prime_exponent}
theorem eventually_norm_sub_fderiv_le_second_variable [NeZero q] [NeZero q'] (h : 2 ≤ q) (h' : 2 ≤ q') : siegel_uniformization_1 (exi_114 B.X B.Y) :=
  uniform_pair_iff.2 ⟨ResidueSums.uniformization_of_modulus_ge_two h _, ResidueSums.uniformization_of_modulus_ge_two h' _, ResidueSums.indep_coordinate_rest B.ne⟩
theorem trace_bound_observable_of_projection (h : 2 ≤ q) (h' : 2 ≤ q') : observable_relation (exi_114 B.X B.Y) (fin_110 B.I) ∧ observable_relation (fin_110 B.I) (exi_114 B.X B.Y) := by
  have : NeZero q := ⟨by omega⟩
  have : NeZero q' := ⟨by omega⟩
  refine ⟨fun ω ω' e => Prod.ext ?_ ?_, fun ω ω' e => funext fun ⟨n, hn⟩ => ?_⟩
  · exact congrArg (ResidueSums.thr_101 h _) (congrFun e ⟨sum_sq_norm_inner_matrix_mul_vec_eq q B.prime_level, by simp⟩)
  · exact congrArg (ResidueSums.thr_101 h' _) (congrFun e ⟨sum_sq_norm_inner_matrix_mul_vec_eq q' B.prime_exponent, by simp⟩)
  · rcases Finset.mem_insert.1 hn with rfl | hn
    · exact (ResidueSums.thr_101 h _).injective (congrArg Prod.fst e)
    · obtain rfl := Finset.mem_singleton.1 hn
      exact (ResidueSums.thr_101 h' _).injective (congrArg Prod.snd e)
end Box
set_option linter.unusedVariables false in
theorem exists_box_of_factorial_bound_ne {q q' : ℕ} (h : 2 ≤ q) (h' : 2 ≤ q') {prime_level prime_exponent : ℕ} (ne : sum_sq_norm_inner_matrix_mul_vec_eq q prime_level ≠ sum_sq_norm_inner_matrix_mul_vec_eq q' prime_exponent) :
    ∃ B : Box q q', B.prime_level = prime_level ∧ B.prime_exponent = prime_exponent :=
  have : NeZero q := ⟨by omega⟩
  ⟨⟨prime_level, prime_exponent, ne, fun v => ResidueSums.integer_residue_coordinate h ne v, fun v v' => by rw [Nat.cast_add, ResidueSums.character_add],
    fun v => ResidueSums.renaming_integer_shift h ne v, fun v => ResidueSums.level_shift_formula h ne v,
    fun v => ResidueSums.generator_bound_invariant h ne v⟩, rfl, rfl⟩
theorem exists_factorial_index_outside (q : ℕ) (I : Finset prime_measure_index) : ∃ l, sum_sq_norm_inner_matrix_mul_vec_eq q l ∉ I := by
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (I.image Prod.snd)
  exact ⟨l, fun h => hl (Finset.mem_image_of_mem Prod.snd h)⟩
theorem depends_on_single_prime_index (q l : ℕ) : DependsOn (exists_geometric_bound_of_generators q l) (({sum_sq_norm_inner_matrix_mul_vec_eq q l} : Finset prime_measure_index) : Set prime_measure_index) :=
  ResidueSums.depends_on_single_prime_index q l
theorem reindex_generated_subspace (q l : ℕ) (I : Finset prime_measure_index) :
    ∃ (g : residue_coordinate_space) (l' : ℕ), sum_sq_norm_inner_matrix_mul_vec_eq q l' ∉ I ∧ prime_power_lift_condition_reindex g (exists_geometric_bound_of_generators q l) = exists_geometric_bound_of_generators q l' := by
  obtain ⟨g, I', hd, τ, hg, -, hI, -⟩ := exists_disjoint_translate {sum_sq_norm_inner_matrix_mul_vec_eq q l} I
  refine ⟨g, τ (q - 2) l, fun h => Finset.disjoint_left.1 hd ?_ (Finset.mem_union_right _ h), ?_⟩
  · exact hI ▸ Finset.mem_image_of_mem (permute_prime_index τ) (Finset.mem_singleton_self (sum_sq_norm_inner_matrix_mul_vec_eq q l))
  · rw [prime_power_lift_condition_reindex, hg]
    rfl

theorem exists_disjoint_independent_frame [Fintype Γ] {Z : characteristic_locus → Δ} {V E₀ : characteristic_locus → Γ} (hV : Loc V) (h₀ : siegel_uniformization_1 E₀) (hi : Indep E₀ Z)
    (I : Finset prime_measure_index) : ∃ (E : characteristic_locus → Γ) (U : Finset prime_measure_index), Disjoint I U ∧ siegel_uniformization_1 E ∧ Indep E Z ∧
      thi_100 (fun ω => E ω ≠ V ω) ≤ thi_100 (fun ω => E₀ ω ≠ V ω) ∧ observable_relation E (exi_114 (exi_114 Z V) (fin_110 U)) :=
  ResidueSums.exists_disjoint_independent_frame hV h₀ hi I
theorem prime_power_residue_family_condition.prime_power_lift_condition_reindex {s : Sc} {m : ℕ} [NeZero m] {E : characteristic_locus → ZMod m} {V : characteristic_locus → ℤ} (h : prime_power_residue_family_condition s E V) (hV : Loc V) (g : residue_coordinate_space) :
    prime_power_residue_family_condition s (prime_power_lift_condition_reindex g E) (prime_power_lift_condition_reindex g V) :=
  ⟨h.1.prime_power_lift_condition_reindex g, (frame_matrix_reindex_eq g (ResidueSums.loc_map_two h.1.1 hV fun e v => e ≠ (v : ZMod m))).trans_le h.2⟩
theorem measure_lift_add_error_le {q : ℕ} [NeZero q] {X : characteristic_locus → ZMod q} {V : characteristic_locus → ℤ} (hX : siegel_uniformization_1 X) (hi : Indep X V) {m : ℝ}
    (hm : ∀ ω, |(V ω : ℝ)| ≤ m) : thi_100 (fun ω => exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X V) ω ≠ exists_uniform_adjoint_residual_bound X ω + V ω) ≤ m / q :=
  ResidueSums.measure_lift_add_error_le hX hi hm
theorem exists_uniform_indep_residue_pair {q m : ℕ} [NeZero q] [NeZero m] (hm : m ≤ q) {X : characteristic_locus → ZMod q} {Z : characteristic_locus → Δ} (hX : siegel_uniformization_1 X)
    (hi : Indep X Z) : ∃ (E : characteristic_locus → ZMod m) (Q : characteristic_locus → Fin (q / m)), siegel_uniformization_1 (exi_114 E Q) ∧ Indep (exi_114 E Q) Z ∧
      thi_100 (fun ω => exists_uniform_adjoint_residual_bound X ω ≠ exists_uniform_adjoint_residual_bound E ω + m * (Q ω : ℕ)) ≤ m / q := by
  have : NeZero (q / m) := ⟨(Nat.div_pos hm (NeZero.pos m)).ne'⟩
  obtain ⟨E, K, hE, h_loc_24041, hτ⟩ := ResidueSums.exists_indep_uniform_split (m := m) rfl hX hi
  exact ⟨E, fun ω => (ResidueSums.fin_equiv_zmod _).symm (K ω),
    hE.comp (uniform_fibers_of_equiv ((Equiv.refl _).prodCongr (ResidueSums.fin_equiv_zmod _).symm)),
    ResidueSums.indep_of_observable_left h_loc_24041 fun _ _ e => congrArg (Prod.map id (ResidueSums.fin_equiv_zmod _).symm) e, hτ⟩
private theorem exists_prime_power_lower_bound (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, s.J ^ 20 ≤ s.exists_valuation_adapted_coordinates n C₀ ∧
    ∀ p : TupleClosureAxioms C₀ s.J, (((p.1 : ℕ) ^ n : ℕ) : ℝ) * s.J ^ 20 ≤ s.exists_valuation_adapted_coordinates n C₀ := by
  filter_upwards [eventually_pairing_and_power_bounds n h, eventually_le_scale 1] with s hs blo_104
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
private theorem eventually_prime_power_residue_condition (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (q : ℕ) [NeZero q] (X : characteristic_locus → ZMod q)
    (c : ℤ), s.exists_valuation_adapted_coordinates n C₀ ≤ q → siegel_uniformization_1 X → ∀ p : TupleClosureAxioms C₀ s.J, ∃ E : characteristic_locus → ZMod ((p.1 : ℕ) ^ n), siegel_uniformization_1 E ∧
      thi_100 (fun ω => E ω ≠ derivation_residue_set _ (fun ω => exists_uniform_adjoint_residual_bound X ω - c) ω) ≤ s.J⁻¹ ^ 5 := by
  filter_upwards [exists_prime_power_lower_bound n h, eventually_le_scale 2] with s hs blo_104 q _ X c hq hX p
  have hq' : (s.exists_valuation_adapted_coordinates n C₀ : ℝ) ≤ q := by exact_mod_cast hq
  have h_lt_190 : s.J ^ 15 ≤ s.J ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  obtain ⟨hm, hτ⟩ := projective_point_condition_mono_1 blo_104 (Nat.cast_nonneg ((p.1 : ℕ) ^ n)) (q := q)
    (le_trans (by gcongr) ((hs.2 p).trans hq')) (by exact_mod_cast NeZero.pos q)
  obtain ⟨E, hE, -, hle_121⟩ := ResidueSums.exists_subquotient_order_hom (Nat.cast_le.1 hm) hX (ResidueSums.indep_const_of_loc hX.1)
  refine ⟨fun ω => E ω - c, hE.comp (uniform_fibers_of_equiv (Equiv.subRight (c : ZMod ((p.1 : ℕ) ^ n)))),
    (ResidueSums.complement_bound_mono hle_121 fun ω e => by simp [derivation_residue_set, exists_uniform_adjoint_residual_bound, e]).trans ?_⟩
  linarith [(by positivity : 0 ≤ (((p.1 : ℕ) ^ n : ℕ) : ℝ) / q)]
theorem eventually_encoding_size_bounds_1 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (q : ℕ) [NeZero q] (X : characteristic_locus → ZMod q),
    s.exists_valuation_adapted_coordinates n C₀ ≤ q → siegel_uniformization_1 X → EncodingSizeBounds s n C₀ (exists_uniform_adjoint_residual_bound X) := by
  filter_upwards [eventually_prime_power_residue_condition n h, eventually_le_scale 0] with s hs blo_104 q _ X hq hX
  refine ⟨hX.1.comp fun x => (x.val : ℤ), fun p => ?_⟩
  obtain ⟨E, hE, hτ⟩ := hs q X 0 hq hX p
  simp only [sub_zero] at hτ
  exact ⟨E, hE, hτ.trans (le_mul_of_one_le_left (by positivity) one_le_two)⟩
theorem EncodingSizeBounds.hat : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ {n C₀ : ℕ} {V : characteristic_locus → ℤ}, EncodingSizeBounds s n C₀ V → ∀ p : TupleClosureAxioms C₀ s.J,
    ∃ E : characteristic_locus → ZMod ((p.1 : ℕ) ^ n), prime_power_residue_family_condition s E V := by
  filter_upwards [eventually_le_scale 2] with s blo_104 n C₀ V hV p
  obtain ⟨E, hE, hτ⟩ := hV.2 p
  refine ⟨E, hE, hτ.trans ?_⟩
  calc 2 * s.J⁻¹ ^ 5 ≤ s.J * s.J⁻¹ ^ 5 := by gcongr
    _ = s.J⁻¹ ^ 4 := by field_simp
theorem eventually_bin_entropy_bound (c : ℕ) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ τ N : ℝ, 0 ≤ τ → τ ≤ s.J⁻¹ ^ 3 → N ≤ s.J →
    s.lam ^ c * √(Real.binEntropy τ + τ * N) ≤ s.inu_100 c := by
  filter_upwards [eventually_mul_pow_le_scale 3 (4 * c), eventually_le_scale 1, eventually_le_scale_parameter 1] with s hc blo_104 hl τ N h0 hτ hN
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

theorem locus_weight_bound.exists_column_choice_for_det_product {J z : ℝ} {L : characteristic_locus → ℤ} (h : locus_weight_bound J z L) : Loc L :=
  let ⟨I, hI, _⟩ := h
  ⟨I, depends_on_iff_kernel_condition.2 hI⟩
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
theorem exp_satisfies_measure_bound {J z : ℝ} (blo_104 : 0 ≤ J) (hz : 0 ≤ z) (l : ℕ) : locus_weight_bound J z (sized_of_auxiliary_bounds z l) :=
  approx_uniform_iff.2 ⟨loc_exp_real z l, fun A => by rw [measure_eq_interval_average hz, sub_self, abs_zero]; positivity⟩
set_option linter.unusedVariables false in
theorem sized_mono_1 {z : ℝ} (hz : 0 ≤ z) (l : ℕ) (ω : characteristic_locus) : |(sized_of_auxiliary_bounds z l ω : ℝ)| ≤ Real.exp z := by
  have hlt := ZMod.val_lt (exists_geometric_bound_of_generators (2 * ⌊Real.exp z⌋₊ + 1) l ω)
  have hb : |sized_of_auxiliary_bounds z l ω| ≤ ⌊Real.exp z⌋₊ := by
    rw [sized_of_auxiliary_bounds, exists_uniform_adjoint_residual_bound, abs_le]
    omega
  exact le_trans (by exact_mod_cast hb) (Nat.floor_le (Real.exp_pos z).le)
theorem depends_on_single_coordinate (z : ℝ) (l : ℕ) : DependsOn (sized_of_auxiliary_bounds z l) (({prime_measure_parameter z l} : Finset prime_measure_index) : Set prime_measure_index) :=
  fun _ _ e => by simp only [sized_of_auxiliary_bounds, exists_uniform_adjoint_residual_bound, depends_on_single_prime_index _ l e]
theorem locus_weight_bound.lie_representation_subquotient (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (z : ℝ) (L : characteristic_locus → ℤ),
    s.FinitePlacePairing n C₀ ≤ z → locus_weight_bound s.J z L → EncodingSizeBounds s n C₀ L := by
  filter_upwards [eventually_prime_power_residue_condition n h, eventually_pairing_and_power_bounds n h, eval_threshold_atom 1] with s hs hD ht z L hz hL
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
theorem locus_weight_bound.conj {J z : ℝ} {L L' : characteristic_locus → ℤ} (h : locus_weight_bound J z L) (h' : locus_weight_bound J z L') :
    ∃ g : residue_coordinate_space, thi_100 (fun ω => prime_power_lift_condition_reindex g L ω ≠ L' ω) ≤ 2 * J⁻¹ ^ 5 := by
  obtain ⟨I, hI, hI'⟩ := ResidueSums.exists_common_number_field_extension h.exists_column_choice_for_det_product h'.exists_column_choice_for_det_product
  obtain ⟨g, -, hg⟩ := exists_residue_coupling_1 hI hI' (ε := 2 * J⁻¹ ^ 5) fun A => by
    linarith [abs_sub_le_iff.1 ((approx_uniform_iff.1 h).2 A), abs_sub_le_iff.1 ((approx_uniform_iff.1 h').2 A)]
  exact ⟨g, hg⟩
def nat_floor_exp_half (z : ℝ) : ℕ := ⌊Real.exp (z / 2)⌋₊
theorem shifted_exponentials_ne (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (z : ℝ) (l l' : ℕ), 30 * s.FinitePlacePairing n C₀ ≤ z →
    prime_measure_parameter (z / 2 + s.FinitePlacePairing n C₀) l ≠ prime_measure_parameter (z - Real.log (nat_floor_exp_half z)) l' →
    let X := sized_of_auxiliary_bounds (z / 2 + s.FinitePlacePairing n C₀) l
    let Y := sized_of_auxiliary_bounds (z - Real.log (nat_floor_exp_half z)) l'
    let L := fun ω => X ω + nat_floor_exp_half z * Y ω
    locus_weight_bound s.J z L ∧
    (∀ v : ℤ, |(v : ℝ)| ≤ s.lam → ∃ g : residue_coordinate_space,
      thi_100 (fun ω => prime_power_lift_condition_reindex g (exi_114 X Y) ω ≠ (X ω + v * Y ω, Y ω)) ≤ s.J⁻¹ ^ 5) ∧
    ∀ p : TupleClosureAxioms C₀ s.J, ∃ E : characteristic_locus → ZMod ((p.1 : ℕ) ^ n), siegel_uniformization_1 E ∧ Indep E L ∧
      thi_100 (fun ω => E ω ≠ derivation_residue_set _ Y ω) ≤ s.J⁻¹ ^ 5 := by
  filter_upwards [exists_prime_power_lower_bound n h, eventually_le_scale 2, eventually_scale_bounds] with s hs blo_104 hpos z l l' hz ne X Y L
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
