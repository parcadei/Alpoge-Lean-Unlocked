module

public import P.ScaledFiltrationEquivariantLe_M07581
public import P.FinitePolynomialSystemEstimate_M29879

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace Ari_102.number_field_zeta_condition.UltrafilterConeEstimates
open UltrafilterScale EquivariantCone FiniteMeasures L2

variable {R : UltrafilterScale} {W : EquivariantCone R} {w : ℕ → Fin R.n → ℝ≥0}

theorem weight_subsequence_estimate (hw : ∀ i, weight_vector_condition (w (i + 1)) (w i)) {σ : Type} [Fintype σ]
    [DecidableEq σ] {𝔭 : PadicComplexValuation} {s : σ → ℕ → ℝ} {a : σ × Fin R.n → ℝ≥0} {𝔖 r z}
    (hl : W.admissible_sequence_family 𝔭 𝔖 r z) (hs : ∀ δ, s δ ∈ 𝔖) (e : ℕ → σ)
    (he : ∀ k k', k < k' → k' ≤ r → e k ≠ e k') (hz : ∀ k ≤ r, s (e k) = z k)
    (ha : ∀ k ≤ r, (fun j => a (e k, j)) = w (r - k)) (k : ℕ) (hk : k < r) :
    weighted_witt_matrix_condition W 𝔭 s a (e 0) (e (k + 1)) (𝔭.encard_ge_of_short_vector ^ (k + 1)) ∧
      weighted_witt_matrix_condition W 𝔭 s a (e 0) (e (k + 1)) (-𝔭.encard_ge_of_short_vector ^ (k + 1)) := by
  have step : ∀ j < r, weighted_witt_matrix_condition W 𝔭 s a (e j) (e (j + 1)) 𝔭.encard_ge_of_short_vector ∧
      weighted_witt_matrix_condition W 𝔭 s a (e j) (e (j + 1)) (-𝔭.encard_ge_of_short_vector) := fun j hj => by
    have hi := hw (r - (j + 1))
    rw [show r - (j + 1) + 1 = r - j by omega, ← ha j hj.le, ← ha _ hj] at hi
    exact siegel_step_weight_comparison hs (he j _ (by omega) hj) (by rw [hz j hj.le, hz _ hj]; exact (hl.2 j hj).1)
      (by rw [hz j hj.le, hz _ hj]; exact (hl.2 j hj).2) hi
  induction k with
  | zero => simpa using step 0 hk
  | succ k ih =>
    obtain ⟨hu, hu'⟩ := ih (by omega)
    obtain ⟨wed_100, hv'⟩ := step (k + 1) hk
    have h0 := he 0 (k + 1) (by omega) (by omega)
    have h1 := he (k + 1) (k + 2) (by omega) hk
    have h2 := he 0 (k + 2) (by omega) hk
    exact ⟨by simpa [← pow_succ] using weighted_witt_matrix_condition.weighted_matrix_condition_mul h0 h1 h2 hu hu' wed_100 hv',
      by simpa [← pow_succ] using weighted_witt_matrix_condition.weighted_matrix_condition_mul h0 h1 h2 hu hu' hv' (by rwa [neg_neg])⟩

def paired_weight_1 {n : ℕ} (w : ℕ → Fin n → ℝ≥0) (r : ℕ) (p : Fin 2 × Fin n) : ℝ≥0 :=
  w (![r, 0] p.1) p.2

private def scaled_filtration_equivariant_le {m : ℕ} (r : ℕ) (l : Fin m) (k : ℕ) : Fin 2 ⊕ Fin m × Fin r :=
  if k = 0 then .inl 0 else if h : k < r then .inr (l, ⟨k, h⟩) else .inl 1

private def block_coordinate_weight_1 {n : ℕ} (w : ℕ → Fin n → ℝ≥0) (r : ℕ) {m : ℕ} (l : Fin m)
    (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim 0 fun q => if q.1 = l then w (r - q.2) p.2 else 0

private def block_coordinate_weight {n : ℕ} (w : ℕ → Fin n → ℝ≥0) (r m : ℕ) (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) :
    ℝ≥0 :=
  p.1.elim (fun α => paired_weight_1 w r (α, p.2)) 0

private def large_degree_power_bounds (z : ℕ → ℕ → ℝ) (r m : ℕ) : Fin 2 ⊕ Fin m × Fin r → ℕ → ℝ :=
  Sum.elim ![z 0, z r] fun q => z q.2

private theorem approximation_mem {𝔭 : PadicComplexValuation} {𝔖 r z} (hl : W.admissible_sequence_family 𝔭 𝔖 r z) (m : ℕ) :
    ∀ δ, large_degree_power_bounds z r m δ ∈ 𝔖 := by
  rintro (α | q)
  · fin_cases α
    exacts [(hl.1 0 (Nat.zero_le _)).1, (hl.1 r le_rfl).1]
  · exact (hl.1 q.2 q.2.2.le).1

private theorem weight_sequence_estimate (hw : ∀ i, weight_vector_condition (w (i + 1)) (w i)) {𝔭 : PadicComplexValuation} {𝔖 r z}
    (hr : 0 < r) (hl : W.admissible_sequence_family 𝔭 𝔖 r z) {m : ℕ} (l : Fin m) :
    weighted_witt_matrix_condition W 𝔭 (large_degree_power_bounds z r m) (block_coordinate_weight w r m + block_coordinate_weight_1 w r l) (.inl 0) (.inl 1) (𝔭.encard_ge_of_short_vector ^ r) := by
  have he : ∀ k k', k < k' → k' ≤ r → scaled_filtration_equivariant_le r l k ≠ scaled_filtration_equivariant_le r l k' := fun k k' _ _ => by
    unfold scaled_filtration_equivariant_le; split_ifs <;> simp <;> omega
  have key := weight_subsequence_estimate (a := block_coordinate_weight w r m + block_coordinate_weight_1 w r l) hw hl (approximation_mem hl m) (scaled_filtration_equivariant_le r l)
    he
    (fun k hk => by unfold scaled_filtration_equivariant_le; split_ifs <;> simp [large_degree_power_bounds, *]; congr; omega)
    (fun k hk => by
      funext j; unfold scaled_filtration_equivariant_le
      by_cases matrix_comparison_of_local_data : k = 0
      · simp [matrix_comparison_of_local_data, block_coordinate_weight, block_coordinate_weight_1, paired_weight_1]
      by_cases h_le_3296 : k < r
      · simp [matrix_comparison_of_local_data, h_le_3296, block_coordinate_weight, block_coordinate_weight_1]
      obtain rfl : k = r := by omega
      simp [block_coordinate_weight, block_coordinate_weight_1, paired_weight_1, hr.ne'])
    (r - 1) (by omega)
  rw [Nat.sub_add_cancel hr] at key
  simpa [scaled_filtration_equivariant_le, hr.ne'] using key.1

private theorem paired_weight_orthogonality {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → prime_residue_family} (h : Inv_100 R Z)
    (l l' : Fin m) : matrix_family_bilinear_form (W.K Z (block_coordinate_weight_1 w r l)) (W.K Z (block_coordinate_weight_1 w r l')) = if l = l' then
      ∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
        (w (r - k) j : ℝ) * w (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ) else 0 := by
  rw [W.bilinear_form_eq_sum_min h, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [block_coordinate_weight_1, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, NNReal.coe_zero, zero_mul,
    Finset.sum_const_zero, zero_add]
  split_ifs with hll
  · subst hll
    rw [Finset.sum_eq_single l (fun b _ hb => by simp [hb]) (by simp)]
    simp
  · refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero
      fun j _ => Finset.sum_eq_zero fun j' _ => ?_
    by_cases hb : b = l
    · subst hb; simp [hll]
    · simp [hb]

private theorem block_weight_eq_paired_weight {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → prime_residue_family} (h : Inv_100 R Z) :
    W.K Z (block_coordinate_weight w r m) = W.K (Z ∘ .inl) (paired_weight_1 w r) := by
  rw [W.restrict_weights_to_embedding Z Function.Embedding.inl (block_coordinate_weight w r m) h.1 h.2]
  · rfl
  · rintro ⟨α | q, j⟩ hp
    · exact absurd ⟨α, rfl⟩ hp
    · rfl

theorem prime_residue_chain_bound (hw : ∀ i, weight_vector_condition (w (i + 1)) (w i)) {𝔭 : PadicComplexValuation} (h_prime_4 : 𝔭.AffineRelationSystem R) {𝔖}
    (hc : W.valuation_sequence_condition_1 𝔭 𝔖) {r z} (hr : 0 < r) (hl : W.admissible_sequence_family 𝔭 𝔖 r z) {Z Y : prime_residue_family}
    (h : R.prime_residue_bounds ![Z, Y] ![z 0, z r]) :
    R.prime_residue_bounds ![Z + (𝔭.encard_ge_of_short_vector ^ r) • Y, Y] ![z 0, z r] ∧
    W.ν 𝔭 (W.K ![Z, Y] (paired_weight_1 w r)) = W.ν 𝔭 (W.K ![Z + (𝔭.encard_ge_of_short_vector ^ r) • Y, Y] (paired_weight_1 w r)) := by
  have exi_138 : ∀ m : ℕ, ∃ V : Fin m × Fin r → prime_residue_family,
      R.prime_residue_bounds (Sum.elim ![Z, Y] V) (large_degree_power_bounds z r m) ∧
      (R.prime_residue_bounds ![Z + (𝔭.encard_ge_of_short_vector ^ r) • Y, Y] ![z 0, z r] →
        R.prime_residue_bounds (Sum.elim ![Z + (𝔭.encard_ge_of_short_vector ^ r) • Y, Y] V) (large_degree_power_bounds z r m)) := by
    intro m
    obtain ⟨V, -, -, hV⟩ := R.exists_residue_family_realization h.1 (w := fun q : Fin m × Fin r => z q.2)
      fun q => (hl.1 q.2 q.2.2.le).2
    refine ⟨V, hV (fun γ _ v => v γ) ![z 0, z r] h, fun h' => ?_⟩
    have hf : (fun (γ : Fin 2) i ω => ![Z i ω + 𝔭.encard_ge_of_short_vector i ^ r * Y i ω, Y i ω] γ) =
        ![Z + (𝔭.encard_ge_of_short_vector ^ r) • Y, Y] := by
      funext γ i ω; fin_cases γ <;> simp
    have := hV (fun γ i v => ![v 0 + 𝔭.encard_ge_of_short_vector i ^ r * v 1, v 1] γ) ![z 0, z r] (by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; rw [hf]; exact h')
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
    rwa [hf] at this
  have h_loc_5857 : ∀ {m : ℕ} (V : Fin m × Fin r → prime_residue_family),
      finite_polynomial_system_estimate (.inl 0) (.inl 1) (𝔭.encard_ge_of_short_vector ^ r) (Sum.elim ![Z, Y] V) =
        Sum.elim ![Z + (𝔭.encard_ge_of_short_vector ^ r) • Y, Y] V := by
    intro m V
    funext α
    rcases α with α | q
    · fin_cases α <;> simp [finite_polynomial_system_estimate, Function.update]
    · simp [finite_polynomial_system_estimate]
  have h_loc_16461 : R.prime_residue_bounds ![Z + (𝔭.encard_ge_of_short_vector ^ r) • Y, Y] ![z 0, z r] := by
    obtain ⟨V, hV, -⟩ := exi_138 1
    have := ((weight_sequence_estimate hw hr hl (m := 1) 0) _ hV).1
    rw [h_loc_5857] at this
    exact this.comp Function.Embedding.inl
  refine ⟨h_loc_16461, dist_le_zero.mp ?_⟩
  refine W.exists_invariant_siegel_families h_prime_4 _ _ 0 (√(∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
      (w (r - k) j : ℝ) * w (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ))) fun m => ?_
  obtain ⟨V, hV, hV'⟩ := exi_138 m
  have hV' := hV' h_loc_16461
  have hF := Inv_100.invariant_siegel_family_of_specialization hV
  have hF' := Inv_100.invariant_siegel_family_of_specialization hV'
  refine ⟨Fin 2 ⊕ Fin m × Fin r, inferInstance, _, _, block_coordinate_weight w r m, block_coordinate_weight w r m,
    fun l => block_coordinate_weight_1 w r l, fun l => block_coordinate_weight_1 w r l, hF, hF', hc _ _ hV (approximation_mem hl m),
    hc _ _ hV' (approximation_mem hl m), by rw [block_weight_eq_paired_weight hF]; rfl, by rw [block_weight_eq_paired_weight hF']; rfl, fun l => ?_,
    fun l => ?_, fun l l' hll => ?_, fun l => ?_⟩
  · refine W.kernel_congr_on_support hF hF' _ fun α hα => ?_
    rcases α with α | q
    · simp [block_coordinate_weight_1] at hα
    · rfl
  · beta_reduce
    calc isi_100 (W.K _ (block_coordinate_weight_1 w r l)) = √(isi_100 (W.K _ (block_coordinate_weight_1 w r l)) ^ 2) :=
          (Real.sqrt_sq dist_nonneg).symm
      _ ≤ _ := by rw [MetricConeWithPairing.norm_sq_eq_step_sum, paired_weight_orthogonality hF]; simp
  · simp only [paired_weight_orthogonality hF, hll, ite_false]
  · rw [← h_loc_5857, ((weight_sequence_estimate hw hr hl l) _ hV).2, dist_self]

theorem residue_family_of_local {Z Y : prime_residue_family} (int_109 : ∀ i, Loc (Z i)) (hY : ∀ i, Loc (Y i))
    (hi : R.admissible_error_sequence fun i =>
      valuation_bound_weighted_family (IntegralFieldRealization.map fun ω => (Z i ω, Y i ω)) ((IntegralFieldRealization.map (Z i)).prod (IntegralFieldRealization.map (Y i)))) :
    R.joint_vs_product_residue_error Z fun _ : Unit => Y := by
  have mea_102 : ∀ {Γ : Type} [MeasurableSpace Γ] [Countable Γ] [MeasurableSingletonClass Γ]
      (f : characteristic_locus → Γ), Loc f → Measurable f := fun f hf => measurable_to_countable' fun x =>
    Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.measurable_set_of_local (hf.comp fun g => g = x)
  unfold UltrafilterScale.joint_vs_product_residue_error
  refine hi.mono (fun i => measure_weight_nonneg_1 _ _) fun i => ?_
  have hZ' := mea_102 _ (int_109 i)
  have hY' := mea_102 _ (hY i)
  have hg : Measurable fun y : ℤ => fun _ : Unit => y :=
    measurable_pi_iff.mpr fun _ => measurable_id
  have e1 : IntegralFieldRealization.map (fun ω => (Z i ω, fun _ : Unit => Y i ω)) =
      (IntegralFieldRealization.map fun ω => (Z i ω, Y i ω)).map (Prod.map id fun y _ => y) := by
    rw [Measure.map_map (measurable_id.prodMap hg) (hZ'.prodMk hY')]; rfl
  have e2 : (IntegralFieldRealization.map (Z i)).prod (IntegralFieldRealization.map fun ω (_ : Unit) => Y i ω) =
      ((IntegralFieldRealization.map (Z i)).prod (IntegralFieldRealization.map (Y i))).map (Prod.map id fun y _ => y) := by
    rw [← Measure.map_prod_map _ _ measurable_id hg, Measure.map_id, Measure.map_map hg hY']; rfl
  beta_reduce
  rw [e1, e2]
  exact weight_distance_map_le _ _ (Prod.map (id : ℤ → ℤ) fun (y : ℤ) (_ : Unit) => y)

theorem prime_residue_bounds_pair {X Y : prime_residue_family} {x y} (hX : R.locus_weight_bound X x) (hY : R.locus_weight_bound Y y)
    (h : R.joint_vs_product_residue_error Y fun _ : Unit => X) : R.prime_residue_bounds ![X, Y] ![x, y] := by
  have hC := hX.option hY h
  let e : Fin 2 ↪ Option Unit := ⟨![some (), none], by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all⟩
  convert hC.comp e using 1 <;> funext i <;> fin_cases i <;> rfl

end Ari_102.number_field_zeta_condition.UltrafilterConeEstimates
