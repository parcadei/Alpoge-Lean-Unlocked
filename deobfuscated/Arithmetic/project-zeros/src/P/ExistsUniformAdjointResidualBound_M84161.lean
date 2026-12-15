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
    (((Finset.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).filter (· ∈ A)).card : ℝ) /
      (2 * ⌊Real.exp z⌋ + 1)| ≤ J⁻¹ ^ 5
def sized_of_auxiliary_bounds (z : ℝ) (l : ℕ) : characteristic_locus → ℤ :=
  fun ω => exists_uniform_adjoint_residual_bound (exists_geometric_bound_of_generators (2 * ⌊Real.exp z⌋₊ + 1) l) ω - ⌊Real.exp z⌋₊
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
theorem eventually_norm_sub_fderiv_le_second_variable [NeZero q] [NeZero q'] (h : 2 ≤ q) (h' : 2 ≤ q') : siegel_uniformization_1 (exi_114 B.X B.Y) := by
  exact uniform_pair_iff.2 ⟨ResidueSums.uniformization_of_modulus_ge_two h _, ResidueSums.uniformization_of_modulus_ge_two h' _, ResidueSums.indep_coordinate_rest B.ne⟩
theorem trace_bound_observable_of_projection (h : 2 ≤ q) (h' : 2 ≤ q') :
    observable_relation (exi_114 B.X B.Y) (fin_110 B.I) ∧ observable_relation (fin_110 B.I) (exi_114 B.X B.Y) := by
  haveI : NeZero q := ⟨by omega⟩
  haveI : NeZero q' := ⟨by omega⟩
  refine ⟨fun ω ω' e => ?_, fun ω ω' e => funext fun ⟨n, hn⟩ => ?_⟩
  · exact Prod.ext
      (congrArg (fun x => (Fin.val x : ZMod q)) (congrFun e ⟨_, Finset.mem_insert_self _ _⟩))
      (congrArg (fun x => (Fin.val x : ZMod q'))
        (congrFun e ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩))
  · rcases Finset.mem_insert.1 hn with rfl | hn
    · exact (ResidueSums.thr_101 h B.prime_level).injective (congrArg Prod.fst e)
    · obtain rfl := Finset.mem_singleton.1 hn
      exact (ResidueSums.thr_101 h' B.prime_exponent).injective (congrArg Prod.snd e)
end Box
set_option linter.unusedVariables false in
theorem exists_box_of_factorial_bound_ne {q q' : ℕ} (h : 2 ≤ q) (h' : 2 ≤ q') {prime_level prime_exponent : ℕ} (ne : sum_sq_norm_inner_matrix_mul_vec_eq q prime_level ≠ sum_sq_norm_inner_matrix_mul_vec_eq q' prime_exponent) :
    ∃ B : Box q q', B.prime_level = prime_level ∧ B.prime_exponent = prime_exponent := by
  haveI : NeZero q := ⟨by omega⟩
  exact ⟨⟨prime_level, prime_exponent, ne, fun v => ResidueSums.integer_residue_coordinate h ne v,
    fun v v' => by rw [Nat.cast_add, ResidueSums.character_add], fun v => ResidueSums.renaming_integer_shift h ne v,
    fun v => ResidueSums.level_shift_formula h ne v, fun v => ResidueSums.generator_bound_invariant h ne v⟩, rfl, rfl⟩
theorem exists_factorial_index_outside (q : ℕ) (I : Finset prime_measure_index) : ∃ l, sum_sq_norm_inner_matrix_mul_vec_eq q l ∉ I := by
  exact (Infinite.exists_notMem_finset (I.image Prod.snd)).imp fun l hl h =>
    hl (Finset.mem_image_of_mem Prod.snd h)
theorem depends_on_single_prime_index (q l : ℕ) :
    DependsOn (exists_geometric_bound_of_generators q l) (({sum_sq_norm_inner_matrix_mul_vec_eq q l} : Finset prime_measure_index) : Set prime_measure_index) := by
  exact ResidueSums.depends_on_single_prime_index q l
theorem reindex_generated_subspace (q l : ℕ) (I : Finset prime_measure_index) :
    ∃ (g : residue_coordinate_space) (l' : ℕ), sum_sq_norm_inner_matrix_mul_vec_eq q l' ∉ I ∧ prime_power_lift_condition_reindex g (exists_geometric_bound_of_generators q l) = exists_geometric_bound_of_generators q l' := by
  obtain ⟨g, I', hd, τ, hg, -, hI, -⟩ := exists_disjoint_translate {sum_sq_norm_inner_matrix_mul_vec_eq q l} I
  have hm : permute_prime_index τ (sum_sq_norm_inner_matrix_mul_vec_eq q l) ∈ I' := hI ▸ Finset.mem_image_of_mem _ (Finset.mem_singleton_self _)
  refine ⟨g, τ (q - 2) l, fun h => Finset.disjoint_left.1 hd hm (Finset.mem_union_right _ h),
    funext fun ω => ?_⟩
  show ((g.1.symm ω (sum_sq_norm_inner_matrix_mul_vec_eq q l) : ℕ) : ZMod q) = _
  rw [hg]
  rfl
theorem exists_disjoint_independent_frame [Fintype Γ] {Z : characteristic_locus → Δ} {V E₀ : characteristic_locus → Γ} (hV : Loc V) (h₀ : siegel_uniformization_1 E₀)
    (hi : Indep E₀ Z)
    (I : Finset prime_measure_index) : ∃ (E : characteristic_locus → Γ) (U : Finset prime_measure_index), Disjoint I U ∧ siegel_uniformization_1 E ∧ Indep E Z ∧
      thi_100 (fun ω => E ω ≠ V ω) ≤ thi_100 (fun ω => E₀ ω ≠ V ω) ∧ observable_relation E (exi_114 (exi_114 Z V) (fin_110 U)) := by
  exact ResidueSums.exists_disjoint_independent_frame hV h₀ hi I
theorem prime_power_residue_family_condition.prime_power_lift_condition_reindex {s : Sc} {m : ℕ} [NeZero m] {E : characteristic_locus → ZMod m} {V : characteristic_locus → ℤ} (h : prime_power_residue_family_condition s E V)
    (hV : Loc V) (g : residue_coordinate_space) :
    prime_power_residue_family_condition s (prime_power_lift_condition_reindex g E) (prime_power_lift_condition_reindex g V) := by
  exact ⟨h.1.prime_power_lift_condition_reindex g, (frame_matrix_reindex_eq g (A := fun ω => E ω ≠ derivation_residue_set m V ω)
    (ResidueSums.loc_map_two h.1.1 (hV.comp _) Ne)).trans_le h.2⟩
theorem measure_lift_add_error_le {q : ℕ} [NeZero q] {X : characteristic_locus → ZMod q} {V : characteristic_locus → ℤ} (hX : siegel_uniformization_1 X) (hi : Indep X V)
    {m : ℝ}
    (hm : ∀ ω, |(V ω : ℝ)| ≤ m) : thi_100 (fun ω => exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X V) ω ≠ exists_uniform_adjoint_residual_bound X ω + V ω) ≤ m / q := by
  exact ResidueSums.measure_lift_add_error_le hX hi hm
theorem exists_uniform_indep_residue_pair {q m : ℕ} [NeZero q] [NeZero m] (hm : m ≤ q) {X : characteristic_locus → ZMod q} {Z : characteristic_locus → Δ}
    (hX : siegel_uniformization_1 X) (hi : Indep X Z) : ∃ (E : characteristic_locus → ZMod m) (Q : characteristic_locus → Fin (q / m)), siegel_uniformization_1 (exi_114 E Q) ∧
      Indep (exi_114 E Q) Z ∧
      thi_100 (fun ω => exists_uniform_adjoint_residual_bound X ω ≠ exists_uniform_adjoint_residual_bound E ω + m * (Q ω : ℕ)) ≤ m / q := by
  have : NeZero (q / m) := ⟨(Nat.div_pos hm (NeZero.pos m)).ne'⟩
  obtain ⟨E, K, hE, hi', hτ⟩ := ResidueSums.exists_indep_uniform_split (m := m) rfl hX hi
  let e := (Equiv.refl (ZMod m)).prodCongr (ResidueSums.fin_equiv_zmod (q / m)).symm
  exact ⟨E, fun ω => (ResidueSums.fin_equiv_zmod _).symm (K ω), hE.comp (uniform_fibers_of_equiv e),
    ResidueSums.indep_of_observable_left hi' fun _ _ h => congrArg e h, hτ⟩
private theorem exists_prime_power_lower_bound (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, s.J ^ 20 ≤ s.exists_valuation_adapted_coordinates n C₀ ∧
    ∀ p : TupleClosureAxioms C₀ s.J, (((p.1 : ℕ) ^ n : ℕ) : ℝ) * s.J ^ 20 ≤ s.exists_valuation_adapted_coordinates n C₀ := by
  filter_upwards [eventually_pairing_and_power_bounds n h, eventually_le_scale 1] with s hs blo_104
  have h1 : 1 ≤ 2 * s.J ^ C₀ := by nlinarith [one_le_pow₀ (n := C₀) blo_104]
  refine ⟨le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ h1)) hs.2.2,
    fun p => le_trans ?_ hs.2.2⟩
  gcongr
  push_cast
  exact (pow_le_pow_left₀ (by positivity) p.2.2 n).trans (pow_le_pow_right₀ h1 (by omega))
private theorem projective_point_condition_mono_1 {J a q : ℝ} (blo_104 : 2 ≤ J) (ha : 0 ≤ a) (h : a * J ^ 15 ≤ q)
    (hq : 0 < q) :
    a ≤ q ∧ 64 * (a / q) ≤ J⁻¹ ^ 5 := by
  have hlo_156 : 64 * J ^ 5 ≤ J ^ 15 := by
    nlinarith [pow_le_pow_left₀ (by norm_num) blo_104 10, pow_pos (by linarith : (0 : ℝ) < J) 5]
  refine ⟨by nlinarith [one_le_pow₀ (n := 15) (by linarith : (1 : ℝ) ≤ J)], ?_⟩
  rw [inv_pow, ← one_div, mul_div_assoc',
    div_le_div_iff₀ hq (pow_pos (show (0 : ℝ) < J by linarith) 5)]
  linarith [mul_le_mul_of_nonneg_left hlo_156 ha]
private theorem eventually_prime_power_residue_condition (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (q : ℕ) [NeZero q]
    (X : characteristic_locus → ZMod q)
    (c : ℤ), s.exists_valuation_adapted_coordinates n C₀ ≤ q → siegel_uniformization_1 X → ∀ p : TupleClosureAxioms C₀ s.J, ∃ E : characteristic_locus → ZMod ((p.1 : ℕ) ^ n), siegel_uniformization_1 E ∧
      thi_100 (fun ω => E ω ≠ derivation_residue_set _ (fun ω => exists_uniform_adjoint_residual_bound X ω - c) ω) ≤ s.J⁻¹ ^ 5 := by
  filter_upwards [exists_prime_power_lower_bound n h, eventually_le_scale 2] with s hb blo_104 q _ X c hq hX p
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos q)
  have m0 := Nat.cast_nonneg (α := ℝ) ((p.1 : ℕ) ^ n)
  have hm := projective_point_condition_mono_1 blo_104 m0 (q := q) ((mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith) (by norm_num)) m0).trans
      ((hb.2 p).trans (by exact_mod_cast hq))) hq'
  obtain ⟨E, hE, -, hτ⟩ := ResidueSums.exists_subquotient_order_hom (m := (p.1 : ℕ) ^ n) (by exact_mod_cast hm.1) hX
    (ResidueSums.indep_const_of_loc hX.1)
  refine ⟨fun ω => E ω - c, hE.comp (uniform_fibers_of_equiv (Equiv.subRight (c : ZMod ((p.1 : ℕ) ^ n)))),
    (ResidueSums.frame_matrix_congr fun ω => ?_).trans_le (hτ.trans ?_)⟩
  · simp only [derivation_residue_set, exists_uniform_adjoint_residual_bound, Int.cast_sub, Int.cast_natCast, ne_eq, sub_left_inj]
  · linarith [div_nonneg m0 hq'.le]
theorem eventually_encoding_size_bounds_1 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (q : ℕ) [NeZero q]
    (X : characteristic_locus → ZMod q),
    s.exists_valuation_adapted_coordinates n C₀ ≤ q → siegel_uniformization_1 X → EncodingSizeBounds s n C₀ (exists_uniform_adjoint_residual_bound X) := by
  filter_upwards [eventually_prime_power_residue_condition n h, eventually_le_scale 0] with s hs blo_104 q _ X hq hX
  refine ⟨hX.1.comp fun x => (x.val : ℤ), fun p => ?_⟩
  obtain ⟨E, hE, hτ⟩ := hs q X 0 hq hX p
  simp only [sub_zero] at hτ
  exact ⟨E, hE, hτ.trans (by linarith [pow_nonneg (inv_nonneg.2 blo_104) 5])⟩
theorem EncodingSizeBounds.hat : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ {n C₀ : ℕ} {V : characteristic_locus → ℤ}, EncodingSizeBounds s n C₀ V → ∀ p : TupleClosureAxioms C₀ s.J,
    ∃ E : characteristic_locus → ZMod ((p.1 : ℕ) ^ n), prime_power_residue_family_condition s E V := by
  filter_upwards [eventually_le_scale 2] with s blo_104 n C₀ V hV p
  obtain ⟨E, hE, hτ⟩ := hV.2 p
  exact ⟨E, hE, hτ.trans (by
    nlinarith [inv_anti₀ two_pos blo_104, pow_nonneg (inv_nonneg.2 (by linarith : (0 : ℝ) ≤ s.J)) 4])⟩
theorem eventually_bin_entropy_bound (c : ℕ) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ τ N : ℝ, 0 ≤ τ → τ ≤ s.J⁻¹ ^ 3 → N ≤ s.J →
    s.lam ^ c * √(Real.binEntropy τ + τ * N) ≤ s.inu_100 c := by
  filter_upwards [eventually_scale_bounds, eventually_mul_pow_le_scale 3 (c * (2 * 2))] with s ⟨h2, h3, h4⟩ blo_104 τ N h0 hτ hN
  have complex_block_matrix : 0 < s.J := by linarith
  have analytic_at_of_local_condition := pow_pos (by linarith : 0 < s.lam) c
  have i0 := inv_nonneg.2 complex_block_matrix.le
  have ist_101 : s.J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hτ1 : τ ≤ s.J⁻¹ ^ 2 := hτ.trans (pow_le_pow_of_le_one i0 ist_101 (by norm_num))
  have := ResidueSums.bin_entropy_le_two_mul_sqrt h0 (hτ1.trans (pow_le_one₀ i0 ist_101))
  have := Real.sqrt_le_iff.2 ⟨i0, hτ1⟩
  have := mul_le_mul_of_nonneg_right hτ1 complex_block_matrix.le
  have : s.J⁻¹ ^ 2 * s.J = s.J⁻¹ := by rw [pow_two, mul_assoc, inv_mul_cancel₀ complex_block_matrix.ne', mul_one]
  have : 3 * s.J⁻¹ ≤ (s.inu_100 c ^ 2) ^ 2 := by
    rw [Sc.inu_100, ← pow_mul, ← pow_mul, inv_pow, ← div_eq_mul_inv, div_le_iff₀ complex_block_matrix, inv_mul_eq_div,
      le_div_iff₀ (pow_pos (by linarith) _)]
    exact blo_104
  calc _ ≤ s.lam ^ c * s.inu_100 c ^ 2 := mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.2
        ⟨by positivity, by linarith [mul_le_mul_of_nonneg_left hN h0]⟩) analytic_at_of_local_condition.le
    _ = s.inu_100 c := by rw [Sc.inu_100, inv_pow, pow_two, ← mul_assoc, mul_inv_cancel₀ analytic_at_of_local_condition.ne', one_mul]
theorem locus_weight_bound.exists_column_choice_for_det_product {J z : ℝ} {L : characteristic_locus → ℤ} (h : locus_weight_bound J z L) : Loc L := by
  exact h.imp fun _ h => depends_on_iff_kernel_condition.2 h.1
open Classical in
private theorem approx_uniform_iff {J z : ℝ} {L : characteristic_locus → ℤ} : locus_weight_bound J z L ↔ Loc L ∧
    ∀ A : Set ℤ, |thi_100 (fun ω => L ω ∈ A) -
      𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0| ≤
        J⁻¹ ^ 5 := by
  have e : ∀ A : Set ℤ, (((Finset.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).filter (· ∈ A)).card : ℝ) /
      (2 * ⌊Real.exp z⌋ + 1) = 𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊,
        if a ∈ A then (1 : ℝ) else 0 := fun A => by
    rw [Finset.expect_eq_sum_div_card, Finset.sum_boole, Int.card_Icc,
      ← Int.natCast_floor_eq_floor (Real.exp_pos z).le]
    congr 1
    norm_cast
    omega
  constructor
  · rintro ⟨I, hI, h⟩
    refine ⟨⟨I, depends_on_iff_kernel_condition.2 hI⟩, fun A => ?_⟩
    rw [← e, event_weight_eq_finite_weight fun _ _ e' => congrArg (· ∈ A) (depends_on_iff_kernel_condition.2 hI e')]
    exact h A
  · rintro ⟨⟨I, hI⟩, h⟩
    refine ⟨I, depends_on_iff_kernel_condition.1 hI, fun A => ?_⟩
    rw [e, ← event_weight_eq_finite_weight fun _ _ e' => congrArg (· ∈ A) (hI e')]
    exact h A
private theorem two_le_twice_floor_exp_add_one {z : ℝ} (hz : 0 ≤ z) : 2 ≤ 2 * ⌊Real.exp z⌋₊ + 1 := by
  have : 1 ≤ ⌊Real.exp z⌋₊ := Nat.le_floor (by simpa using Real.one_le_exp hz)
  omega
open Classical in
private theorem measure_eq_interval_average {z : ℝ} (hz : 0 ≤ z) (l : ℕ) (A : Set ℤ) : thi_100 (fun ω => sized_of_auxiliary_bounds z l ω ∈ A) =
    𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0 := by
  have hX := ResidueSums.uniformization_of_modulus_ge_two (two_le_twice_floor_exp_add_one hz) l
  simp only [sized_of_auxiliary_bounds, exists_uniform_adjoint_residual_bound, sub_eq_add_neg]
  rw [ResidueSums.expect_shift_eq_interval_average hX (ResidueSums.indep_const_of_loc hX.1) (-⌊Real.exp z⌋₊) fun _ a => a ∈ A]
  refine Finset.expect_congr ?_ fun a _ => by by_cases ha : a ∈ A <;> simp [thi_100, ha]
  ext a
  simp only [Finset.mem_Icc, Finset.mem_Ico]
  push_cast
  omega
private theorem loc_exp_real (z : ℝ) (l : ℕ) : Loc (sized_of_auxiliary_bounds z l) := by
  exact Loc.comp ⟨_, ResidueSums.depends_on_single_prime_index _ l⟩ fun x : ZMod (2 * ⌊Real.exp z⌋₊ + 1) =>
    (x.val : ℤ) - ⌊Real.exp z⌋₊
theorem exp_satisfies_measure_bound {J z : ℝ} (blo_104 : 0 ≤ J) (hz : 0 ≤ z) (l : ℕ) : locus_weight_bound J z (sized_of_auxiliary_bounds z l) := by
  exact approx_uniform_iff.2 ⟨loc_exp_real z l, fun A => by
    rw [measure_eq_interval_average hz, sub_self, abs_zero]; exact pow_nonneg (inv_nonneg.2 blo_104) 5⟩
set_option linter.unusedVariables false in
theorem sized_mono_1 {z : ℝ} (hz : 0 ≤ z) (l : ℕ) (ω : characteristic_locus) : |(sized_of_auxiliary_bounds z l ω : ℝ)| ≤ Real.exp z := by
  have h₁ : ((exists_geometric_bound_of_generators (2 * ⌊Real.exp z⌋₊ + 1) l ω).val : ℝ) ≤ 2 * ⌊Real.exp z⌋₊ := by
    exact_mod_cast Nat.lt_succ_iff.1 (ZMod.val_lt _)
  have h₂ := Nat.floor_le (Real.exp_pos z).le
  simp only [sized_of_auxiliary_bounds, exists_uniform_adjoint_residual_bound, Int.cast_sub, Int.cast_natCast, abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (exists_geometric_bound_of_generators (2 * ⌊Real.exp z⌋₊ + 1) l ω).val]
theorem depends_on_single_coordinate (z : ℝ) (l : ℕ) :
    DependsOn (sized_of_auxiliary_bounds z l) (({prime_measure_parameter z l} : Finset prime_measure_index) : Set prime_measure_index) := by
  exact fun _ _ e => congrArg (fun x : ZMod (2 * ⌊Real.exp z⌋₊ + 1) => (x.val : ℤ) - ⌊Real.exp z⌋₊)
    (ResidueSums.depends_on_single_prime_index _ l e)
theorem locus_weight_bound.lie_representation_subquotient (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (z : ℝ) (L : characteristic_locus → ℤ),
    s.FinitePlacePairing n C₀ ≤ z → locus_weight_bound s.J z L → EncodingSizeBounds s n C₀ L := by
  filter_upwards [eventually_prime_power_residue_condition n h] with s hs z L hz hL
  obtain ⟨hl, hL⟩ := approx_uniform_iff.1 hL
  have z0 := (Real.log_natCast_nonneg _).trans hz
  have hq : s.exists_valuation_adapted_coordinates n C₀ ≤ 2 * ⌊Real.exp z⌋₊ + 1 := by
    have := Nat.le_floor ((Real.le_exp_log _).trans (Real.exp_le_exp.2 hz))
    omega
  refine ⟨hl, fun p => ?_⟩
  obtain ⟨E, hE, hτ⟩ := hs _ (exists_geometric_bound_of_generators _ 0) ⌊Real.exp z⌋₊ hq (ResidueSums.uniformization_of_modulus_ge_two (two_le_twice_floor_exp_add_one z0) 0) p
  exact (ResidueSums.exists_exceptional_set_of_average_bound (ResidueSums.loc_const ()) (V := derivation_residue_set ((p.1 : ℕ) ^ n) L)
    (hl.comp _) (τ := 2 * s.J⁻¹ ^ 5) fun A => by
      have a := hL {a | ((), (a : ZMod _)) ∈ A}
      have b := ResidueSums.abs_prob_sub_le_prob_ne E (derivation_residue_set _ (sized_of_auxiliary_bounds z 0)) fun c => ((), c) ∈ A
      rw [← measure_eq_interval_average z0 0] at a
      rw [ResidueSums.expectation_eq_average_constant hE (ResidueSums.indep_const_of_loc hE.1) fun _ c => ((), c) ∈ A] at b
      simp only [derivation_residue_set, sized_of_auxiliary_bounds, Set.mem_setOf_eq] at a b hτ ⊢
      linarith [(abs_le.1 a).2, (abs_le.1 b).1]).imp fun _ h => ⟨h.1, h.2.2⟩
theorem locus_weight_bound.conj {J z : ℝ} {L L' : characteristic_locus → ℤ} (h : locus_weight_bound J z L) (h' : locus_weight_bound J z L') :
    ∃ g : residue_coordinate_space, thi_100 (fun ω => prime_power_lift_condition_reindex g L ω ≠ L' ω) ≤ 2 * J⁻¹ ^ 5 := by
  obtain ⟨hL, h₁⟩ := approx_uniform_iff.1 h
  obtain ⟨hL', h₂⟩ := approx_uniform_iff.1 h'
  exact (ResidueSums.exists_residue_approximation_reindex (ResidueSums.loc_const ()) hL' hL (τ := 2 * J⁻¹ ^ 5) fun A => by
    have a := h₁ {a | ((), a) ∈ A}
    have b := h₂ {a | ((), a) ∈ A}
    simp only [Set.mem_setOf_eq] at a b ⊢
    linarith [(abs_le.1 a).1, (abs_le.1 b).2]).imp fun _ h => h.2
def nat_floor_exp_half (z : ℝ) : ℕ := ⌊Real.exp (z / 2)⌋₊
theorem shifted_exponentials_ne (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (z : ℝ) (l l' : ℕ),
    30 * s.FinitePlacePairing n C₀ ≤ z →
    prime_measure_parameter (z / 2 + s.FinitePlacePairing n C₀) l ≠ prime_measure_parameter (z - Real.log (nat_floor_exp_half z)) l' →
    let X := sized_of_auxiliary_bounds (z / 2 + s.FinitePlacePairing n C₀) l
    let Y := sized_of_auxiliary_bounds (z - Real.log (nat_floor_exp_half z)) l'
    let L := fun ω => X ω + nat_floor_exp_half z * Y ω
    locus_weight_bound s.J z L ∧
    (∀ v : ℤ, |(v : ℝ)| ≤ s.lam → ∃ g : residue_coordinate_space,
      thi_100 (fun ω => prime_power_lift_condition_reindex g (exi_114 X Y) ω ≠ (X ω + v * Y ω, Y ω)) ≤ s.J⁻¹ ^ 5) ∧
    ∀ p : TupleClosureAxioms C₀ s.J, ∃ E : characteristic_locus → ZMod ((p.1 : ℕ) ^ n), siegel_uniformization_1 E ∧ Indep E L ∧
      thi_100 (fun ω => E ω ≠ derivation_residue_set _ Y ω) ≤ s.J⁻¹ ^ 5 := by
  filter_upwards [exists_prime_power_lower_bound n h, eventually_pairing_and_power_bounds n h, eventually_scale_bounds] with s hb hD ⟨t2, tendsto_coeff_sum_smul, h_le_3982⟩ z l l' hz eva_108
  intro X Y L
  have mutual_dependence_and_separation_1 : (2 : ℝ) ≤ s.J := by linarith
  have h_le_1330 : (2 : ℝ) ≤ s.J ^ 20 := mutual_dependence_and_separation_1.trans (le_self_pow₀ (by linarith) (by norm_num))
  have h_le_8452 : s.J ^ 15 ≤ s.J ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have constantZero_1 : (0 : ℝ) < s.exists_valuation_adapted_coordinates n C₀ := by linarith [hb.1]
  have lie_derivation_defects : Real.exp (s.FinitePlacePairing n C₀) = s.exists_valuation_adapted_coordinates n C₀ := Real.exp_log constantZero_1
  have hx2 : Real.exp (z / 2) ^ 2 = Real.exp z := by rw [← Real.exp_nat_mul]; ring_nf
  have hne_103 : (s.exists_valuation_adapted_coordinates n C₀ : ℝ) ^ 2 ≤ Real.exp (z / 2) := by
    rw [← lie_derivation_defects, ← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by push_cast; linarith [hD.1])
  have : NeZero (nat_floor_exp_half z) := ⟨(Nat.floor_pos.2 (by nlinarith)).ne'⟩
  obtain ⟨k, hk⟩ : ∃ k, (2 * ⌊Real.exp (z / 2 + s.FinitePlacePairing n C₀)⌋₊ + 1) / nat_floor_exp_half z = k := ⟨_, rfl⟩
  obtain ⟨⟨A1, vector_submodule_of_matrix, h₁, h₂⟩, self_pairing_eq_one_of_not_isomorphic, f1, f2, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine⟩ := ResidueSums.exists_interval_parameters (D := s.exists_valuation_adapted_coordinates n C₀) (Q := nat_floor_exp_half z)
    (B := ⌊Real.exp (z - Real.log (nat_floor_exp_half z))⌋₊) (M := ⌊Real.exp z⌋₊) (by linarith [hb.1]) hne_103
    (by rw [Real.exp_add, lie_derivation_defects]) rfl
    (by rw [Real.exp_sub, Real.exp_log (Nat.cast_pos.2 (NeZero.pos _)), hx2]) (by rw [hx2]) hk
  have : NeZero k := ⟨Nat.one_le_iff_ne_zero.1 ((Nat.one_le_cast (α := ℝ)).1 (by linarith [hb.1]))⟩
  have hu := uniform_pair_iff.2
    ⟨ResidueSums.uniformization_of_modulus_ge_two (by omega) l, ResidueSums.uniformization_of_modulus_ge_two (by omega) l', ResidueSums.indep_coordinate_rest eva_108⟩
  have s1 := (projective_point_condition_mono_1 mutual_dependence_and_separation_1 zero_le_one (q := s.exists_valuation_adapted_coordinates n C₀) (by linarith [hb.1]) constantZero_1).2
  have d0 : 0 ≤ 1 / (s.exists_valuation_adapted_coordinates n C₀ : ℝ) := one_div_nonneg.2 constantZero_1.le
  simp only [div_eq_mul_inv] at f1 f2 map_ring_bifiltration_exp_mul_exp lie_bracket_matrix_intertwine s1 d0
  refine ⟨approx_uniform_iff.2 ⟨ResidueSums.loc_map_two (loc_exp_real _ l) (loc_exp_real _ l') fun a b => a + nat_floor_exp_half z * b,
    fun S => (ResidueSums.interval_probability_error_bound hk hu h₁ h₂ S).trans ?_⟩, fun v wed_100 => ?_, fun p => ?_⟩
  · simp only [div_eq_mul_inv]
    linarith
  · obtain ⟨g, hg⟩ := ResidueSums.shear_probability_error_le hu v
    have s2 := (projective_point_condition_mono_1 mutual_dependence_and_separation_1 (by linarith : (0 : ℝ) ≤ s.J) (q := s.exists_valuation_adapted_coordinates n C₀)
      (by nlinarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ s.J) (by norm_num : 16 ≤ 20),
                hb.1]) constantZero_1).2
    have := mul_le_mul (wed_100.trans h_le_3982) lie_bracket_matrix_intertwine (by positivity) (by linarith)
    refine ⟨g, hg.trans ?_⟩
    simp only [div_eq_mul_inv, mul_assoc] at this s2 ⊢
    linarith
  · have m0 := Nat.cast_nonneg (α := ℝ) ((p.1 : ℕ) ^ n)
    have mul_vec_eq_zero_of_det_ne_zero := (projective_point_condition_mono_1 mutual_dependence_and_separation_1 m0 (q := s.exists_valuation_adapted_coordinates n C₀)
      (by nlinarith [hb.2 p, mul_le_mul_of_nonneg_left h_le_8452 m0]) constantZero_1).2
    obtain ⟨E, hE, hi, hτ⟩ := ResidueSums.exists_residue_coupling hk
      ((Nat.cast_le (α := ℝ)).1 (by nlinarith [hb.2 p, mul_le_mul_of_nonneg_left h_le_1330 m0])) hu
    refine ⟨E, hE, hi, hτ.trans ?_⟩
    have := div_le_div_of_nonneg_left m0 (by linarith) self_pairing_eq_one_of_not_isomorphic
    rw [div_div_eq_mul_div] at this
    simp only [div_eq_mul_inv] at this mul_vec_eq_zero_of_det_ne_zero ⊢
    linarith
end Ari_102.PrimeLocalAnalysis
