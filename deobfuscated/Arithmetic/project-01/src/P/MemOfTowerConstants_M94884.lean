module

public import P.ResiduePointMul_M01207
public import P.PowMulMemOfSpanMulLe_M84580
public import P.ExistsColumnChoiceForDetProduct_M79394

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace Ari_102.number_field_zeta_condition.FiniteSetMeasure
open UltrafilterScale EquivariantCone FiniteCountingMeasure_1

variable {R : UltrafilterScale} (W : EquivariantCone R) {σ : Type} [Fintype σ] (o : Fin R.n)

def indexed_pair_weight [DecidableEq σ] {n : ℕ} (o : Fin n) (t : ℝ≥0) (α : σ) (p : σ × Fin n) : ℝ≥0 :=
  if p.1 = α then exists_character_of_lie_compatibility o t p.2 else 0

theorem kernel_residue_family_eq [DecidableEq σ] {Z : σ → prime_residue_family} (h : Inv_100 R Z) (t : ℝ≥0) (α : σ) :
    W.K Z (indexed_pair_weight o t α) = W.residue_family_point o t (Z α) := W.kernel_single_coordinate h α (exists_character_of_lie_compatibility o t)

theorem residue_pairing_eq_zero {Z : σ → prime_residue_family} (h : Inv_100 R Z) {α γ : σ} (eva_108 : α ≠ γ) (s t : ℝ≥0) :
    matrix_family_bilinear_form (W.residue_family_point o s (Z α)) (W.residue_family_point o t (Z γ)) = 0 := by
  classical
  rw [← kernel_residue_family_eq W o h, ← kernel_residue_family_eq W o h, W.bilinear_form_eq_sum_min h]
  refine Finset.sum_eq_zero fun δ _ => ?_
  by_cases hδ : δ = α
  · simp [indexed_pair_weight, hδ, eva_108]
  · simp [indexed_pair_weight, hδ]

theorem residue_family_point_add {X Y : prime_residue_family} (h : Inv_100 R ![X, Y]) (t : ℝ≥0) :
    W.K ![X, Y] (fun p => exists_character_of_lie_compatibility o t p.2) = W.residue_family_point o t X ⊞ W.residue_family_point o t Y := W.binary_kernel_sum_eq h _

theorem residue_family_point_smul_add {X V : prime_residue_family} (h : Inv_100 R ![X, V]) {z} (hs : R.locus_weight_bound (V + (1 : prime_measure_index_1) • X) z) (t : ℝ≥0) :
    (W.residue_family_point o t (V + (1 : prime_measure_index_1) • X) ⊞ W.residue_family_point o t V : W.X) = W.residue_family_point o t X ⊞ W.residue_family_point o t V := by
  have h1 : ∀ᶠ i in (R.U : Filter ℕ), (1 : prime_measure_index_1) i ≠ 0 := Eventually.of_forall fun _ => one_ne_zero
  rw [← residue_family_point_add W o h, ← residue_family_point_add W o (invariant_family_of_shear h (β := 1) (finite_family_count_const 1) h1 hs), ← update_first_shear]
  exact W.distinct_residue_family_estimate _ 0 1 1 1 _ zero_ne_one h.1 h.2 (finite_family_count_const 1) (finite_family_count_const 1) h1
    ⟨z, by simpa [add_comm] using hs⟩ fun _ => le_rfl

theorem cardinality_bound_nonneg : 0 ≤ W.determinant_product_equations_of_fintype := mul_nonneg R.n.cast_nonneg W.quadratic_bound.le

variable {𝔭 : PadicComplexValuation} {𝔖 : Set (ℕ → ℝ)} {r : ℕ} {z : ℕ → ℕ → ℝ} {X L Y V : prime_residue_family} {prime_parameter_2 residue_subspace_element : ℕ → ℝ}

theorem smooth_residue_transfer (d : ResidueScaleEstimates R 𝔭 r z X L Y prime_parameter_2 residue_subspace_element 1) (h_prime_4 : 𝔭.AffineRelationSystem R) (hc : W.valuation_sequence_condition_1 𝔭 𝔖)
    (hl : W.admissible_sequence_family 𝔭 𝔖 r z) (hV : R.locus_weight_bound V (z 0)) (hi : R.joint_vs_product_residue_error V ![X, L, Y])
    (hcd : W.smooth_transition_chain_rule 𝔭 (W.residue_family_point o r V) (W.residue_family_point o r (V + (1 : prime_measure_index_1) • X)) = 0) :
    dist (W.ν 𝔭 (W.residue_family_point o r X ⊞ W.residue_family_point o r V)) (W.ν 𝔭 (W.residue_family_point o r L ⊞ W.residue_family_point o r V)) ^ 2 ≤
      (32 * R.n * r + 64 * R.n ^ 2) * W.determinant_product_equations_of_fintype := by
  obtain ⟨hW, hi'⟩ := d.residue_condition_add_smul hV hi
  have hsum := d.residue_perturbation_weight_bound W hl hV hi
  have h_loc_11106 : ∀ i, Loc ((V + L) i) := fun i => ((hV.1 () i).exi_114 (d.prime_measure_condition_30.1 () i)).comp fun c => c.1 + c.2
  have h_subset_62 : R.locus_weight_bound (V + (1 : prime_measure_index_1) • L) (z 0) := by
    rw [one_smul]
    exact locus_weight_bound_of_compatible hsum h_loc_11106 (d.residue_family_compatible_with_correction V).symm
  have variable_mem_family : Inv_100 R ![X, V] := .invariant_siegel_family_of_specialization (prime_residue_bounds_swap (prime_residue_bounds_translate hV d.exists_column_choice_for_det_product hi 0 d.measure_condition_3))
  have fL : Inv_100 R ![L, V] := .invariant_siegel_family_of_specialization (prime_residue_bounds_swap (prime_residue_bounds_translate hV d.exists_column_choice_for_det_product hi 1 d.prime_measure_condition_30))
  have h5 := W.admissible_valuation_error_sequence (o := o) h_prime_4 hc hl hW d.local_data (joint_law_eq_product (hW.1 ()) d.exists_column_choice_for_det_product hi' 2) d.below
  have e : W.residue_family_point o r (V + (1 : prime_measure_index_1) • X + (𝔭.encard_ge_of_short_vector ^ r) • Y) = W.residue_family_point o r (V + (1 : prime_measure_index_1) • L) := by
    rw [one_smul prime_measure_index_1 L]
    exact W.kernel_eq_of_local_equiv _ _ _ (fun _ => ⟨_, hsum⟩) (fun _ => h_loc_11106) fun _ => (d.residue_family_compatible_with_correction V).symm
  rw [e] at h5
  have h_le_825 := h5.trans (show 4 * ((o : ℕ) : ℝ) * √W.determinant_product_equations_of_fintype ≤ 4 * R.n * √W.determinant_product_equations_of_fintype by gcongr; exact o.2.le)
  have p₁ : matrix_family_bilinear_form (W.residue_family_point o r (V + (1 : prime_measure_index_1) • X)) (W.residue_family_point o r V) = 0 :=
    residue_pairing_eq_zero W o (invariant_family_of_shear variable_mem_family d.exp d.ne hW) zero_ne_one r r
  have p₂ : matrix_family_bilinear_form (W.residue_family_point o r (V + (1 : prime_measure_index_1) • L)) (W.residue_family_point o r V) = 0 :=
    residue_pairing_eq_zero W o (invariant_family_of_shear fL d.exp d.ne h_subset_62) zero_ne_one r r
  have h4 := valuation_square_error_bound W h_prime_4 (p₁.trans p₂.symm).le h_le_825
  rw [residue_family_point_smul_add W o variable_mem_family hW, residue_family_point_smul_add W o fL h_subset_62, hcd] at h4
  have hn : isi_100 (W.residue_family_point o r V) ≤ r * √W.determinant_product_equations_of_fintype := W.residue_point_norm_le hV r
  have hz : √W.determinant_product_equations_of_fintype ^ 2 = W.determinant_product_equations_of_fintype := Real.sq_sqrt (cardinality_bound_nonneg W)
  refine h4.trans (le_trans (b := 8 * (4 * R.n * √W.determinant_product_equations_of_fintype) * (r * √W.determinant_product_equations_of_fintype) + 4 * (4 * R.n * √W.determinant_product_equations_of_fintype) ^ 2 + 8 * 0)
    (by gcongr) (le_of_eq ?_))
  linear_combination (32 * R.n * r + 64 * R.n ^ 2) * hz

theorem dist_residue_family_values_le (h_prime_4 : 𝔭.AffineRelationSystem R) (hc : W.valuation_sequence_condition_1 𝔭 𝔖) (hX : R.locus_weight_bound X prime_parameter_2) (hL : R.locus_weight_bound L residue_subspace_element)
    (hX' : prime_parameter_2 ∈ 𝔖) (hL' : residue_subspace_element ∈ 𝔖) (hY : ∀ i, Loc (Y i)) {v} (wed_100 : R.max_valuation_eq_pow_mul_max_valuation v) (hv' : v ∈ 𝔖) (t : ℝ≥0) {e : ℝ}
    (h : ∀ V, R.locus_weight_bound V v → R.joint_vs_product_residue_error V ![X, L, Y] →
      dist (W.ν 𝔭 (W.residue_family_point o t X ⊞ W.residue_family_point o t V)) (W.ν 𝔭 (W.residue_family_point o t L ⊞ W.residue_family_point o t V)) ≤ e) :
    dist (W.ν 𝔭 (W.residue_family_point o t X)) (W.ν 𝔭 (W.residue_family_point o t L)) ≤ e := by
  have l : ∀ α i, Loc (![X, L, Y] α i) := fun α i => by
    fin_cases α
    exacts [hX.1 () i, hL.1 () i, hY i]
  refine W.exists_invariant_siegel_families h_prime_4 _ _ e (t * √W.determinant_product_equations_of_fintype) fun m => ?_
  obtain ⟨V, hV, hi, h_loc_16461⟩ := exists_residue_family_realization l (w := fun _ : Fin m => v) fun _ => wed_100
  have total_degree_X_and_coeff_le_one : R.prime_residue_bounds (Sum.elim (fun _ : Unit => X) V) _ := h_loc_16461 (fun _ _ x => x 0) _ hX
  have extension_set_of_finset : R.prime_residue_bounds (Sum.elim (fun _ : Unit => L) V) _ := h_loc_16461 (fun _ _ x => x 1) _ hL
  have variable_mem_family := Inv_100.invariant_siegel_family_of_specialization total_degree_X_and_coeff_le_one
  have fL := Inv_100.invariant_siegel_family_of_specialization extension_set_of_finset
  refine ⟨Unit ⊕ Fin m, inferInstance, _, _, indexed_pair_weight o t (.inl ()), indexed_pair_weight o t (.inl ()),
    fun l => indexed_pair_weight o t (.inr l), fun l => indexed_pair_weight o t (.inr l), variable_mem_family, fL,
    hc _ _ total_degree_X_and_coeff_le_one (by rintro (_ | _) <;> assumption), hc _ _ extension_set_of_finset (by rintro (_ | _) <;> assumption),
    kernel_residue_family_eq W o variable_mem_family t _, kernel_residue_family_eq W o fL t _, fun k => ?_, fun k => ?_, fun k k' hk => ?_, fun k => ?_⟩
  · rw [kernel_residue_family_eq W o variable_mem_family, kernel_residue_family_eq W o fL]
    rfl
  · rw [kernel_residue_family_eq W o variable_mem_family]
    exact W.residue_point_norm_le (hV.specialization_add_smul k) t
  · simp only [kernel_residue_family_eq W o variable_mem_family]
    exact residue_pairing_eq_zero W o variable_mem_family (Sum.inr_injective.ne hk) t t
  · rw [W.kernel_add_eq_convolution variable_mem_family, W.kernel_add_eq_convolution fL, kernel_residue_family_eq W o variable_mem_family, kernel_residue_family_eq W o variable_mem_family, kernel_residue_family_eq W o fL, kernel_residue_family_eq W o fL]
    exact h (V k) (hV.specialization_add_smul k) (residue_family_of_realization (hV.1 k) l fun i =>
      (hi i).comp (measurable_pi_apply k) measurable_id)

theorem mem_of_tower_constants {z : ℕ → ℝ} (h : Tow_100 R 𝔖 z) : z ∈ 𝔖 := by simpa using h 0

theorem scaled_sequence_family {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.exists_group_factorization i) (hg : W.Num_100 𝔖 P)
    {z} (hz : Tow_100 R 𝔖 z) (hs : R.max_valuation_eq_pow_mul_max_valuation z) (r : ℕ) :
    W.admissible_sequence_family (.fin P) 𝔖 r fun α i => z i + (r + 1 - α : ℕ) * scaled_filtration_equivariant_le R i := by
  refine ⟨fun α _ => ⟨hz _, valuation_coordinate_add_scaled hs _⟩, fun α hα => ?_⟩
  have up : ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i ^ 2 * R.P₀ i * Real.exp (z i + (r + 1 - (α + 1) : ℕ) * scaled_filtration_equivariant_le R i) =
      Real.exp (z i + (r + 1 - α : ℕ) * scaled_filtration_equivariant_le R i) := by
    filter_upwards [index_tendsto_at_top.eventually_ge_atTop 1] with i blo_104
    rw [← exp_scaled_bound_eq_product blo_104, ← Real.exp_add, show r + 1 - α = r + 1 - (α + 1) + 1 by omega]
    push_cast
    ring_nf
  refine ⟨hg.2.2 _ (hz _) _ (hz _) (up.mono fun i hi => hi.le), ?_⟩
  filter_upwards [up, hP, index_tendsto_at_top.eventually_ge_atTop 1] with i hi hPi blo_104
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hi.le
  have hle : (P i : ℝ) ≤ 2 * R.P₀ i := by exact_mod_cast (R.mem_exp_cover_of_bounds hPi blo_104).2.2.2
  calc R.J i * ((PadicComplexValuation.fin P).encard_ge_of_short_vector i : ℝ) = R.J i * P i := by simp [PadicComplexValuation.encard_ge_of_short_vector]
    _ ≤ R.J i ^ 2 * (2 * R.P₀ i) := by
      gcongr
      exact le_self_pow₀ blo_104 two_ne_zero
    _ = 2 * R.J i ^ 2 * R.P₀ i := by ring

theorem eventually_exp_shift_bound (z : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i * Real.exp (z i) ≤ Real.exp (z i + k * scaled_filtration_equivariant_le R i) := by
  filter_upwards [index_tendsto_at_top.eventually_ge_atTop 1] with i blo_104
  rw [Real.exp_add, Real.exp_nat_mul, exp_scaled_bound_eq_product blo_104, mul_comm]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_self_pow₀ (one_le_scaled_block_weight blo_104) (by omega))) (Real.exp_pos _).le
  calc 2 * R.J i = 2 * R.J i * 1 := (mul_one _).symm
    _ ≤ 2 * R.J i ^ 2 * R.P₀ i := by
      gcongr
      exacts [le_self_pow₀ blo_104 two_ne_zero, one_le_base_scale_of_one_le_major_scale blo_104]

theorem scaled_filtration_residue {P : ℕ → ℕ} {x} {X₂ : prime_residue_family} (h : R.locus_weight_bound X x) (h₂ : R.locus_weight_bound X₂ x)
    (hc : R.SubmodulePreorder (fun i => P i ^ r) X X₂) :
    ResidueScaleEstimates R (.fin P) r (fun α i => x i + (r + 1 - α : ℕ) * scaled_filtration_equivariant_le R i) X X₂ (exists_factor_cyclic_quotient (fun i => P i ^ r) X X₂) x x 1 := by
  refine ⟨h, h₂, local_factor_quotient _ (h.1 ()) (h₂.1 ()), finite_family_count_const 1, Eventually.of_forall fun _ => one_ne_zero, ?_,
    filtered_model_lift_of_exp_bound_1 _ h h₂ ?_, ?_⟩
  · have e : (PadicComplexValuation.fin P).encard_ge_of_short_vector ^ r = algebraic_relation_of_cofinite_specializations fun i => P i ^ r := funext fun i => by simp [PadicComplexValuation.encard_ge_of_short_vector]
    rw [one_smul, e]
    exact residue_compatible_of_preorder hc
  · filter_upwards [eventually_exp_shift_bound (R := R) x (k := r + 1 - r) (by omega), FinitePrimeMeasures.eventually_index_pos] with i hi blo_104
    rw [le_div_iff₀ blo_104]
    linarith
  · filter_upwards [eventually_exp_shift_bound (R := R) x (k := r + 1 - 0) (by omega), FinitePrimeMeasures.eventually_index_pos] with i hi blo_104
    simp only [Pi.one_apply, abs_one, Int.cast_one, mul_one]
    linarith [mul_pos blo_104 (Real.exp_pos (x i))]

theorem locus_distance_of_submodule_preorder {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.exists_group_factorization i) (hg : W.Num_100 𝔖 P) {x}
    (hx : Tow_100 R 𝔖 x) {X₂ : prime_residue_family} (h : R.locus_weight_bound X x) (h₂ : R.locus_weight_bound X₂ x) (r : ℕ)
    (hc : R.SubmodulePreorder (fun i => P i ^ r) X X₂) :
    dist (W.ν (.fin P) (W.residue_family_point o r X)) (W.ν (.fin P) (W.residue_family_point o r X₂)) ^ 2 ≤ (32 * R.n * r + 64 * R.n ^ 2) * W.determinant_product_equations_of_fintype := by
  have hl := scaled_sequence_family W hP hg hx (h.2.1 ()) r
  have d := scaled_filtration_residue h h₂ hc
  have top := hl.1 0 r.zero_le
  have h0 : 0 ≤ (32 * R.n * r + 64 * R.n ^ 2) * W.determinant_product_equations_of_fintype := by
    have := cardinality_bound_nonneg W
    positivity
  refine (Real.le_sqrt dist_nonneg h0).1 (dist_residue_family_values_le W o (affine_relations_of_eventual_factorization hP) hg.1 h h₂ (mem_of_tower_constants hx) (mem_of_tower_constants hx)
    d.local_data top.2 top.1 r fun V hV hi => Real.le_sqrt_of_sq_le ?_)
  refine smooth_residue_transfer W o d (affine_relations_of_eventual_factorization hP) hg.1 hl hV hi ?_
  have is_adic_complete_span_singleton : R.prime_residue_bounds ![V, X] _ := prime_residue_bounds_translate hV d.exists_column_choice_for_det_product hi 0 h
  have pro_100 : Inv_100 R ![V + (1 : prime_measure_index_1) • X, V] :=
    invariant_family_of_shear (.invariant_siegel_family_of_specialization (prime_residue_bounds_swap is_adic_complete_span_singleton)) d.exp d.ne (d.residue_condition_add_smul hV hi).1
  rw [one_smul] at pro_100 ⊢
  have clean : W.matrix_family_prime_weight_condition (.fin P) (Set.range (W.K ![V + X, V])) :=
    hg.2.1 _ _ is_adic_complete_span_singleton (Fin.forall_fin_two.2 ⟨top.1, mem_of_tower_constants hx⟩) (by simpa using d.exi_138)
  exact clean _ (W.residue_point_mem_range pro_100 r 0) _ (W.residue_point_mem_range pro_100 r 1)

end Ari_102.number_field_zeta_condition.FiniteSetMeasure
