module

public import P.ScaledFiltrationEquivariantLe_M07581
import P.ExistsColumnChoiceForDetProduct_M79394

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace Ari_102.number_field_zeta_condition

open UltrafilterScale FiniteCountingMeasure_1

private theorem epsilon_nonneg_1 (n r : ℕ) : 0 ≤ exi_112 n r := Real.sqrt_nonneg _

private theorem scaled_parameter_square (n : ℕ) {r : ℕ} (hr : 0 < r) : (exi_112 n r * r) ^ 2 = 32 * n * r + 64 * n ^ 2 := by
  have : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [mul_pow, exi_112, Real.sq_sqrt (by positivity)]
  field_simp

private theorem left_identity_le_prime_scale (n r : ℕ) : exi_112 n r ≤ prime_scale_factor n r := by
  have h0 := epsilon_nonneg_1 n r
  have h : exi_112 n r ≤ √(8 * exi_112 n r + 4 * exi_112 n r ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  rw [prime_scale_factor]
  linarith

namespace EquivariantCone
variable {R : UltrafilterScale} (W : EquivariantCone R)

private theorem cardinality_bound_nonneg : 0 ≤ W.determinant_product_equations_of_fintype := mul_nonneg R.n.cast_nonneg W.quadratic_bound.le

theorem valuation_sequence_parameter_comparison {𝔭 : PadicComplexValuation} (h_prime_4 : 𝔭.AffineRelationSystem R) {𝔖} (hc : W.valuation_sequence_condition_1 𝔭 𝔖) {r z} (hl : W.admissible_sequence_family 𝔭 𝔖 r z) {X L Y V : prime_residue_family}
    {prime_parameter_2 residue_subspace_element} (hX : R.locus_weight_bound X prime_parameter_2) (hL : R.locus_weight_bound L residue_subspace_element) (hX' : prime_parameter_2 ∈ 𝔖) (hL' : residue_subspace_element ∈ 𝔖) (hY : ∀ i, Loc (Y i))
    {β : prime_measure_index_1} (hβ : R.finite_family_count_condition β) (h_ne_zero_1056 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0)
    (h_loc_16413 : R.residue_family_compatible L (β • X + (𝔭.encard_ge_of_short_vector ^ r) • Y)) (hb : R.rooted_direction_relation Y fun i => Real.exp (z r i) / R.J i)
    (h_loc_15676 : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |β i| * Real.exp (prime_parameter_2 i) ≤ Real.exp (z 0 i))
    (hV : R.locus_weight_bound V (z 0)) (hi : ∀ i, ProbabilityTheory.IndepFun (V i) (fun ω => (X i ω, L i ω, Y i ω)) IntegralFieldRealization) :
    dist (W.ν 𝔭 (W.ζ r X)) (W.ν 𝔭 (W.ζ r L)) ^ 2 ≤
      (32 * R.n * r + 64 * R.n ^ 2) * W.determinant_product_equations_of_fintype + 8 * r * W.smooth_transition_chain_rule 𝔭 (W.ζ 1 V) (W.ζ r (V + β • X)) := by
  have d : ResidueScaleEstimates R 𝔭 r z X L Y prime_parameter_2 residue_subspace_element β := ⟨hX, hL, hY, hβ, h_ne_zero_1056, h_loc_16413, hb, h_loc_15676⟩
  have hi' : R.joint_vs_product_residue_error V ![X, L, Y] := residue_family_of_realization (hV.1 ()) d.exists_column_choice_for_det_product fun i => by
    convert (hi i).comp (ψ := fun c : ℤ × ℤ × ℤ => ![c.1, c.2.1, c.2.2]) measurable_id Measurable.of_discrete using 1
    · rfl
    · funext ω α
      fin_cases α <;> rfl
  have h0 : 0 ≤ (32 * R.n * r + 64 * R.n ^ 2) * W.determinant_product_equations_of_fintype + 8 * r * W.smooth_transition_chain_rule 𝔭 (W.ζ 1 V) (W.ζ r (V + β • X)) := by
    have := W.cardinality_bound_nonneg
    have := W.transition_nonneg h_prime_4 (W.ζ 1 V) (W.ζ r (V + β • X))
    positivity
  refine (Real.le_sqrt dist_nonneg h0).1 (valuation_locus_measure_estimate W h_prime_4 hc hX hL hX' hL' hY (hV.2.1 ()) (hl.1 0 r.zero_le).1 r
    fun V' hV' hi'' => Real.le_sqrt_of_sq_le ?_)
  rw [← transition_shifted_residue_eq W h_prime_4 (X := X) (prime_residue_bounds_translate hV d.exists_column_choice_for_det_product hi' 0 hX) (prime_residue_bounds_translate hV' d.exists_column_choice_for_det_product hi'' 0 hX)
    (d.residue_condition_add_smul hV hi').1]
  exact d.con_101 W h_prime_4 hc hl hV' hi''

def Tow_100 (R : UltrafilterScale) (𝔖 : Set (ℕ → ℝ)) (z : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, (fun i => z i + k * Real.log (2 * R.J i ^ 2 * R.P₀ i)) ∈ 𝔖

private theorem Tow_100.pow_mul_mem_of_span_mul_le {𝔖} {z : ℕ → ℝ} (h : Tow_100 R 𝔖 z) : z ∈ 𝔖 := by simpa using h 0

private theorem scaled_sequence_family {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.exists_group_factorization i) (hg : W.Num_100 𝔖 P)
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

private theorem eventually_exp_shift_bound (z : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i * Real.exp (z i) ≤ Real.exp (z i + k * scaled_filtration_equivariant_le R i) := by
  filter_upwards [index_tendsto_at_top.eventually_ge_atTop 1] with i blo_104
  rw [Real.exp_add, Real.exp_nat_mul, exp_scaled_bound_eq_product blo_104, mul_comm]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_self_pow₀ (one_le_scaled_block_weight blo_104) (by omega))) (Real.exp_pos _).le
  calc 2 * R.J i = 2 * R.J i * 1 := (mul_one _).symm
    _ ≤ 2 * R.J i ^ 2 * R.P₀ i := by
      gcongr
      exacts [le_self_pow₀ blo_104 two_ne_zero, one_le_base_scale_of_one_le_major_scale blo_104]

theorem locus_weight_preorder_bound {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.exists_group_factorization i) (hg : W.Num_100 𝔖 P) {z}
    (hz : Tow_100 R 𝔖 z) {X X₂ : prime_residue_family} (h : R.locus_weight_bound X z) (h₂ : R.locus_weight_bound X₂ z) {r : ℕ} (hr : 0 < r)
    (hc : R.SubmodulePreorder (fun i => P i ^ r) X X₂) :
    dist (W.ν (.fin P) (W.ζ r X)) (W.ν (.fin P) (W.ζ r X₂)) ≤ exi_112 R.n r * r * √W.determinant_product_equations_of_fintype := by
  have hl := W.scaled_sequence_family hP hg hz (h.2.1 ()) r
  set Q : ℕ → ℕ := fun i => P i ^ r
  have prime_exponent := local_factor_quotient Q (h.1 ()) (h₂.1 ())
  have l : ∀ α i, Loc (![X, X₂, exists_factor_cyclic_quotient Q X X₂] α i) := fun α i => by
    fin_cases α
    exacts [h.1 () i, h₂.1 () i, prime_exponent i]
  obtain ⟨V, hV, hi⟩ := scaled_box_comparison l (hl.1 0 r.zero_le).2
  have h_loc_15676 : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z i) ≤ Real.exp (z i + (r + 1 - 0 : ℕ) * scaled_filtration_equivariant_le R i) := by
    filter_upwards [eventually_exp_shift_bound (R := R) z (k := r + 1 - 0) (by omega), FinitePrimeMeasures.eventually_index_pos] with i hi blo_104
    linarith [mul_pos blo_104 (Real.exp_pos (z i))]
  have d : ResidueScaleEstimates R (.fin P) r (fun α i => z i + (r + 1 - α : ℕ) * scaled_filtration_equivariant_le R i) X X₂ (exists_factor_cyclic_quotient Q X X₂) z z 1 := by
    refine ⟨h, h₂, prime_exponent, finite_family_count_const 1, Eventually.of_forall fun _ => one_ne_zero, ?_, filtered_model_lift_of_exp_bound_1 Q h h₂ ?_, ?_⟩
    · have e : (PadicComplexValuation.fin P).encard_ge_of_short_vector ^ r = algebraic_relation_of_cofinite_specializations Q := funext fun i => by simp [PadicComplexValuation.encard_ge_of_short_vector, Q]
      rw [one_smul, e]
      exact residue_compatible_of_preorder hc
    · filter_upwards [eventually_exp_shift_bound (R := R) z (k := r + 1 - r) (by omega), FinitePrimeMeasures.eventually_index_pos] with i hi blo_104
      rw [le_div_iff₀ blo_104]
      linarith
    · simpa using h_loc_15676
  have abv_100 := W.valuation_sequence_parameter_comparison (affine_relations_of_eventual_factorization hP) hg.1 hl h h₂ hz.pow_mul_mem_of_span_mul_le hz.pow_mul_mem_of_span_mul_le prime_exponent d.exp d.ne d.form d.below d.exi_138 hV fun i =>
    (hi i).comp (ψ := fun x : Fin 3 → ℤ => (x 0, x 1, x 2)) measurable_id Measurable.of_discrete
  have hi' : R.joint_vs_product_residue_error V ![X, X₂, exists_factor_cyclic_quotient Q X X₂] := residue_family_of_realization (hV.1 ()) l hi
  have is_adic_complete_span_singleton : R.prime_residue_bounds ![V, X] _ := prime_residue_bounds_translate hV l hi' 0 h
  have pro_100 : Inv_100 R ![V + (1 : prime_measure_index_1) • X, V] :=
    invariant_family_of_shear (.invariant_siegel_family_of_specialization (prime_residue_bounds_swap is_adic_complete_span_singleton)) d.exp d.ne (d.residue_condition_add_smul hV hi').1
  rw [one_smul] at pro_100 abv_100
  have clean : W.matrix_family_prime_weight_condition (.fin P) (Set.range (W.K ![V + X, V])) :=
    hg.2.1 _ _ is_adic_complete_span_singleton (Fin.forall_fin_two.2 ⟨(hl.1 0 r.zero_le).1, hz.pow_mul_mem_of_span_mul_le⟩) h_loc_15676
  have hcd : W.smooth_transition_chain_rule (.fin P) (W.ζ 1 V) (W.ζ r (V + X)) = 0 := clean _ (invariant_family_action_mem_range W pro_100 r 0) _ (invariant_family_action_mem_range W pro_100 1 1)
  rw [hcd, mul_zero, add_zero, ← scaled_parameter_square R.n hr, ← Real.sq_sqrt W.cardinality_bound_nonneg, ← mul_pow] at abv_100
  exact (pow_le_pow_iff_left₀ dist_nonneg
    (mul_nonneg (mul_nonneg (epsilon_nonneg_1 _ _) r.cast_nonneg) (Real.sqrt_nonneg _)) two_ne_zero).1 abv_100

private theorem prime_residue_bounds_compare {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.exists_group_factorization i) (hg : W.Num_100 𝔖 P) {x y}
    (hx : Tow_100 R 𝔖 x) (hy : Tow_100 R 𝔖 y) {X X' Y : prime_residue_family} (h : R.prime_residue_bounds ![X, Y] ![x, y])
    (h' : R.prime_residue_bounds ![X', Y] ![x, y]) {r : ℕ} (hr : 0 < r) (hc : R.SubmodulePreorder (fun i => P i ^ r) X X') :
    dist (W.ν (.fin P) (W.ζ r X ⊞ W.ζ r Y)) (W.ν (.fin P) (W.ζ r X' ⊞ W.ζ r Y)) ≤
      √(8 * exi_112 R.n r + 4 * exi_112 R.n r ^ 2) * r * √W.determinant_product_equations_of_fintype := by
  have pro_100 := Inv_100.invariant_siegel_family_of_specialization h
  have p : matrix_family_bilinear_form (W.ζ r X) (W.ζ r Y) = 0 := pairing_scaled_generators_zero W pro_100 zero_ne_one r r
  have p' : matrix_family_bilinear_form (W.ζ r X') (W.ζ r Y) = 0 := pairing_scaled_generators_zero W (.invariant_siegel_family_of_specialization h') zero_ne_one r r
  have hcd : W.smooth_transition_chain_rule (.fin P) (W.ζ r Y) (W.ζ r X) = 0 :=
    hg.1 _ _ h (Fin.forall_fin_two.2 ⟨hx.pow_mul_mem_of_span_mul_le, hy.pow_mul_mem_of_span_mul_le⟩) _ (invariant_family_action_mem_range W pro_100 r 0) _ (invariant_family_action_mem_range W pro_100 r 1)
  have h4 := valuation_square_error_bound W (affine_relations_of_eventual_factorization hP) (p.trans p'.symm).le (W.locus_weight_preorder_bound hP hg hx (h.specialization_add_smul 0) (h'.specialization_add_smul 0) hr hc)
  rw [hcd, show isi_100 (W.ζ r Y) = _ from W.zeta_size_eq_mul_sqrt (h.specialization_add_smul 1) r, NNReal.coe_natCast] at h4
  have h0 := epsilon_nonneg_1 R.n r
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 (h4.trans_eq ?_)
  rw [mul_assoc √_, mul_pow √_, Real.sq_sqrt (by positivity)]
  ring

private theorem binary_residue_comparison {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.exists_group_factorization i) (hg : W.Num_100 𝔖 P) {x y}
    (hx : Tow_100 R 𝔖 x) (hy : Tow_100 R 𝔖 y) {X Y X₂ Y₂ : prime_residue_family} (h : R.prime_residue_bounds ![X, Y] ![x, y])
    (h₂ : R.prime_residue_bounds ![X₂, Y₂] ![x, y]) {r : ℕ} (hr : 0 < r) (hX : R.SubmodulePreorder (fun i => P i ^ r) X X₂)
    (hY : R.SubmodulePreorder (fun i => P i ^ r) Y Y₂) :
    dist (W.ν (.fin P) (W.ζ r X ⊞ W.ζ r Y)) (W.ν (.fin P) (W.ζ r X₂ ⊞ W.ζ r Y₂)) ≤ prime_scale_factor R.n r * r * √W.determinant_product_equations_of_fintype := by
  obtain ⟨X₃, c₁, c₂, e₁, e₂⟩ := exists_residue_bound_extension h h₂ _ (eventually_prime_pow_le_exp hP (h.2.1 0) r) hX
  have s₁ := W.prime_residue_bounds_compare hP hg hx hy h c₁ hr e₁
  have s₂ := W.prime_residue_bounds_compare hP hg hy hx (prime_residue_bounds_swap c₁) (prime_residue_bounds_swap c₂) hr hY
  have s₃ := W.prime_residue_bounds_compare hP hg hx hy c₂ h₂ hr e₂
  rw [MetricConeWithPairing.binary_sum_comm (W.ζ r Y), MetricConeWithPairing.binary_sum_comm (W.ζ r Y₂)] at s₂
  refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three s₁ s₂ s₃).trans_eq ?_)
  rw [prime_scale_factor]
  ring

theorem prime_power_tower_estimate {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.exists_group_factorization i) (hg : W.Num_100 𝔖 P) {σ : Type}
    [Fintype σ] (hσ : Fintype.card σ ≤ 2) {z : σ → ℕ → ℝ} (hz : ∀ α, Tow_100 R 𝔖 (z α) ∧ 0 < R.hom_100 (z α))
    {Z Z₂ : σ → prime_residue_family} (h : R.prime_residue_bounds Z z) (h₂ : R.prime_residue_bounds Z₂ z) {r : ℕ} (hr : 0 < r)
    (hc : ∀ α, R.SubmodulePreorder (fun i => P i ^ r) (Z α) (Z₂ α)) :
    dist (W.ν (.fin P) ((r : ℝ≥0) • W.K Z fun p => top R.n 1 p.2))
      (W.ν (.fin P) ((r : ℝ≥0) • W.K Z₂ fun p => top R.n 1 p.2)) ≤ prime_scale_factor R.n r * r * √W.determinant_product_equations_of_fintype := by
  have scale : ∀ {Z : σ → prime_residue_family}, Inv_100 R Z →
      (r : ℝ≥0) • W.K Z (fun p => top R.n 1 p.2) = W.K Z fun p => top R.n r p.2 := fun int_109 => by
    rw [← W.kernel_smul int_109]
    exact congrArg (W.K _) (funext fun p => by simp [top])
  have pro_100 := Inv_100.invariant_siegel_family_of_specialization h
  have h_loc_6492 := Inv_100.invariant_siegel_family_of_specialization h₂
  rw [scale pro_100, scale h_loc_6492]
  have hcases : Fintype.card σ = 0 ∨ Fintype.card σ = 1 ∨ Fintype.card σ = 2 := by omega
  rcases hcases with hk | hk | hk
  · have := Fintype.card_eq_zero_iff.1 hk
    rw [Subsingleton.elim Z₂ Z, dist_self]
    exact mul_nonneg (mul_nonneg ((epsilon_nonneg_1 _ _).trans (left_identity_le_prime_scale _ _)) r.cast_nonneg) (Real.sqrt_nonneg _)
  · let e : Unit ≃ σ := Fintype.equivOfCardEq (by simp [hk])
    rw [← W.invariant_family_reindex pro_100 e, ← W.invariant_family_reindex h_loc_6492 e]
    refine (W.locus_weight_preorder_bound hP hg (hz (e ())).1 (h.specialization_add_smul _) (h₂.specialization_add_smul _) hr (hc _)).trans ?_
    gcongr
    exact left_identity_le_prime_scale _ _
  · let e : Fin 2 ≃ σ := Fintype.equivOfCardEq (by simp [hk])
    have pair : ∀ {β : Type} (f : σ → β), f ∘ e = ![f (e 0), f (e 1)] := fun f =>
      funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    have c : R.prime_residue_bounds (Z ∘ e) (z ∘ e) := h.comp e.toEmbedding
    have c₂ : R.prime_residue_bounds (Z₂ ∘ e) (z ∘ e) := h₂.comp e.toEmbedding
    rw [← W.invariant_family_reindex pro_100 e, ← W.invariant_family_reindex h_loc_6492 e]
    rw [pair, pair] at c c₂
    rw [pair, pair, pair_kernel_eq_sum W (.invariant_siegel_family_of_specialization c), pair_kernel_eq_sum W (.invariant_siegel_family_of_specialization c₂)]
    exact W.binary_residue_comparison hP hg (hz _).1 (hz _).1 c c₂ hr (hc _) (hc _)
end EquivariantCone
theorem prime_scale_tendsto_zero (n : ℕ) : Tendsto (prime_scale_factor n) atTop (𝓝 0) := by
  have inner : Tendsto (fun r : ℕ => (32 * n / r + 64 * n ^ 2 / r ^ 2 : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (32 * n : ℝ)).add
      (tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp (tendsto_natCast_atTop_atTop (R := ℝ))))
  have h : Tendsto (exi_112 n) atTop (𝓝 0) := by
    unfold exi_112
    simpa using inner.sqrt
  unfold prime_scale_factor
  simpa using ((h.const_mul 8).add ((h.pow 2).const_mul 4)).sqrt.const_mul 3

end Ari_102.number_field_zeta_condition
