module
public import P.SiegelUniformizationCompEquiv_M37323
import P.AdjointRelationOfTraceSqEq_M88747

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition.ResidueDistributions
open MetricCone PrimeLocalAnalysis

section Weights
variable {n : ℕ} {σ : Type}
def independence_bounds_of_model_lifting_jump (n : ℕ) (t : σ → ℝ≥0) : σ × Fin n → ℝ≥0 := fun q => top n (t q.1) q.2

theorem top_succ_apply (t : ℝ≥0) (j : Fin (n + 1)) : top (n + 1) t j = if j = Fin.last n then t else 0 := by
  simp only [top, Fin.ext_iff, Fin.val_last, Nat.add_right_cancel_iff]
theorem lifting_jump_add (s t : σ → ℝ≥0) : independence_bounds_of_model_lifting_jump n (s + t) = independence_bounds_of_model_lifting_jump n s + independence_bounds_of_model_lifting_jump n t := by
  funext q
  simp only [independence_bounds_of_model_lifting_jump, top, Pi.add_apply]
  split_ifs <;> simp
theorem sum_top_one_le_one : ∑ j, top n 1 j ≤ 1 := by
  cases n with
  | zero => simp
  | succ n => simp [top_succ_apply]
theorem paired_integrals_top (κ : ℝ) : paired_integrals_eq_diagonal n κ (top n 1) = n * κ := by
  cases n with
  | zero => simp [paired_integrals_eq_diagonal]
  | succ n => simp [paired_integrals_eq_diagonal, top_succ_apply, apply_ite (fun x : ℝ≥0 => (x : ℝ)), ite_mul]
theorem jump_pairing_eq_sum [Fintype σ] [DecidableEq σ] (κ : ℝ) (s t : σ → ℝ≥0) :
    ∑ x, ∑ y, (independence_bounds_of_model_lifting_jump n s x : ℝ) * sum_100 σ n κ x y * independence_bounds_of_model_lifting_jump n t y = (∑ α, (s α : ℝ) * t α) * (n * κ) := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [Fintype.sum_prod_type, independence_bounds_of_model_lifting_jump, top_succ_apply, sum_100, apply_ite (fun x : ℝ≥0 => (x : ℝ)), NNReal.coe_zero,
      ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Fin.val_last, min_self, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by
      push_cast
      ring
end Weights

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} {n : ℕ} {ζ : IndependentSum W n} {κ κ₁ : ℝ} {l : ℝ≥0}
def zeta (ζ : IndependentSum W n) (E : characteristic_locus → ZMod (p ^ n)) : W.M.F := ζ (fun _ : Unit => E) fun q => top n 1 q.2

omit [NeZero p] in
private theorem mem_closure_iff_is_algebraic {U : W.M.Sub Unit} (hU : U ∈ W.arithmetic_bounds_of_common_scale) : U ∈ W.M.SubspaceDivisorData W.arithmetic_bounds_of_common_scale Unit :=
  fun _ hε => ⟨U, int_102.GeneratedSublattice.gen hU, by rwa [Con_101.controlled_product_self]⟩
omit [NeZero p] in
private theorem integrability_condition_zero : integrable_vector_condition W (0 : W.M.F) := fun t => by
  rw [Mri_100.zero_step]
  split_ifs
  · exact mem_closure_iff_is_algebraic W.top_mem_place_system
  · exact mem_closure_iff_is_algebraic W.bottom_satisfies_arithmetic_bounds
omit [NeZero p] in
theorem bounded_observable_scaled_pair_sum (c : ℝ≥0) {Δ : Type} {Z : characteristic_locus → Δ} (h : Loc Z) : bounded_observable W Z (scaled_pair_sum W c Z) := by
  refine ⟨fun t => ?_, fun g hg => ?_⟩
  · by_cases hc : c = 0
    · subst hc
      rw [scaled_pair_sum, MetricCone.zero_smul']
      exact integrability_condition_zero t
    · rw [scaled_pair_sum, Mri_100.smul_step_bounds hc]
      exact mem_closure_iff_is_algebraic ⟨_, _, eventual_residue_model_of_local h, rfl⟩
  · rw [scaled_pair_sum, residue_smul_comm, ← witt_lift_matrix_condition, smul_local_observable g h, hg]
omit [NeZero p] in
theorem zero_observable_bounded {Δ : Type} (Z : characteristic_locus → Δ) : bounded_observable W Z 0 := ⟨integrability_condition_zero, fun g _ => pri_109 g⟩

variable (h : IndependentSumAdditivity ζ κ κ₁ l)
include h

section Family
variable {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 fun ω α => E α ω)
include hE
theorem zeta_zero : ζ E 0 = 0 := by
  calc ζ E 0 = ζ E ((0 : ℝ≥0) • 0) := by rw [_root_.smul_zero]
    _ = 0 := by rw [h.smul E 0 0 hE, MetricCone.zero_smul']
theorem pairing_jump_eq_weighted_sum (s t : σ → ℝ≥0) :
    MetricCone.matrix_family_bilinear_form (ζ E (independence_bounds_of_model_lifting_jump n s)) (ζ E (independence_bounds_of_model_lifting_jump n t)) = (∑ α, (s α : ℝ) * t α) * (n * κ) := by rw [h.gram E _ _ hE, jump_pairing_eq_sum]
theorem bilinear_transform_identity (a b c : σ × Fin n → ℝ≥0) :
    MetricCone.matrix_family_bilinear_form (ζ E a) (ζ E (b + c)) = MetricCone.matrix_family_bilinear_form (ζ E a) (ζ E b) + MetricCone.matrix_family_bilinear_form (ζ E a) (ζ E c) := by
  simp only [h.gram E _ _ hE, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]
theorem zeta_single (α : σ) : ζ E (independence_bounds_of_model_lifting_jump n (Pi.single α 1)) = zeta ζ (E α) := by
  rw [h.sub E ⟨fun _ : Unit => α, fun _ _ _ => Subsingleton.elim _ _⟩ _ hE]
  · show ζ (fun _ : Unit => E α) (fun q => top n ((Pi.single α (1 : ℝ≥0) : σ → ℝ≥0) α) q.2) = _
    rw [Pi.single_eq_same]
    rfl
  · rintro ⟨β, j⟩ hβ
    have eva_108 : β ≠ α := fun e => hβ ⟨(), e.symm⟩
    simp [independence_bounds_of_model_lifting_jump, top, eva_108]

variable {Δ : Type} {Z : characteristic_locus → Δ} (hi : Indep (fun ω α => E α ω) Z) {y y' : W.M.F}
include hi
private theorem cone_norm_sq_add {u : W.M.F} (hu : bounded_observable W Z u) (c : σ × Fin n → ℝ≥0) :
    MetricCone.isi_100 (ζ E c ⊞₂ u) ^ 2 = MetricCone.isi_100 (ζ E c) ^ 2 + MetricCone.isi_100 u ^ 2 := by
  have := h.prod E Z c 0 u 0 hE hi hu (zero_observable_bounded Z)
  rwa [zeta_zero h hE, MetricCone.box_zero_eq_top] at this
theorem orthogonal_pairing_add (hy : bounded_observable W Z y) (hy' : bounded_observable W Z y') (a b : σ × Fin n → ℝ≥0) :
    MetricCone.matrix_family_bilinear_form (ζ E a ⊞₂ y) (ζ E b ⊞₂ y') = MetricCone.matrix_family_bilinear_form (ζ E a) (ζ E b) + MetricCone.matrix_family_bilinear_form y y' := by
  simp only [MetricCone.matrix_family_bilinear_form]
  rw [cone_norm_sq_add h hE hi hy, cone_norm_sq_add h hE hi hy', h.prod E Z a b y y' hE hi hy hy']
  ring
theorem translate_add_translate (hy : bounded_observable W Z y) (a b : σ × Fin n → ℝ≥0) : ζ E a ⊞₂ y ⊞₂ ζ E b = ζ E (a + b) ⊞₂ y := by
  have h0 : bounded_observable W Z (0 : W.M.F) := zero_observable_bounded Z
  have self_pairing_nonzero : ∀ c c' (u u' : W.M.F), bounded_observable W Z u → bounded_observable W Z u' →
      MetricCone.matrix_family_bilinear_form (ζ E c ⊞₂ u) (ζ E c' ⊞₂ u') = MetricCone.matrix_family_bilinear_form (ζ E c) (ζ E c') + MetricCone.matrix_family_bilinear_form u u' :=
    fun c c' u u' hu hu' => orthogonal_pairing_add h hE hi hu hu' c c'
  have hz := zeta_zero h hE
  have e₁ : MetricCone.matrix_family_bilinear_form (ζ E a ⊞₂ y) (ζ E b) = MetricCone.matrix_family_bilinear_form (ζ E a) (ζ E b) := by
    simpa [MetricCone.box_zero_eq_top, MetricCone.bilinear_form_zero_right] using self_pairing_nonzero a b y 0 hy h0
  have e₂ : MetricCone.matrix_family_bilinear_form (ζ E (a + b)) (ζ E a ⊞₂ y) = MetricCone.matrix_family_bilinear_form (ζ E (a + b)) (ζ E a) := by
    simpa [MetricCone.box_zero_eq_top, MetricCone.bilinear_form_zero_left] using self_pairing_nonzero (a + b) a 0 y h0 hy
  have e₃ : MetricCone.matrix_family_bilinear_form y (ζ E a ⊞₂ y) = MetricCone.isi_100 y ^ 2 := by
    simpa [hz, MetricCone.binary_sum_comm 0 y, MetricCone.box_zero_eq_top, MetricCone.bilinear_form_zero_left, MetricCone.pairing_self_eq_norm_sq]
      using self_pairing_nonzero 0 a y y hy hy
  have e₄ : MetricCone.matrix_family_bilinear_form y (ζ E b) = 0 := by
    simpa [hz, MetricCone.binary_sum_comm 0 y, MetricCone.box_zero_eq_top, MetricCone.bilinear_form_zero_left, MetricCone.bilinear_form_zero_right]
      using self_pairing_nonzero 0 b y 0 hy h0
  have hab := bilinear_transform_identity h hE (a + b) a b
  have hsq : MetricCone.isi_100 (ζ E (a + b)) ^ 2 = MetricCone.isi_100 (ζ E a) ^ 2 + MetricCone.isi_100 (ζ E b) ^ 2 +
      2 * MetricCone.matrix_family_bilinear_form (ζ E a) (ζ E b) := by
    rw [← MetricCone.pairing_self_eq_norm_sq, ← MetricCone.pairing_self_eq_norm_sq, ← MetricCone.pairing_self_eq_norm_sq, bilinear_transform_identity h hE, MetricCone.matrix_family_pairing_comm (ζ E (a + b)),
      MetricCone.matrix_family_pairing_comm (ζ E (a + b)), bilinear_transform_identity h hE, bilinear_transform_identity h hE, MetricCone.matrix_family_pairing_comm (ζ E b) (ζ E a)]
    ring
  have hw : MetricCone.isi_100 (ζ E a ⊞₂ y ⊞₂ ζ E b) ^ 2 = MetricCone.isi_100 (ζ E (a + b) ⊞₂ y) ^ 2 := by
    rw [MetricCone.norm_add_sq_1, cone_norm_sq_add h hE hi hy, cone_norm_sq_add h hE hi hy, e₁, hsq]
    ring
  apply MetricCone.add_of_eventual_residue_model
  · exact ((pow_left_inj₀ (MetricCone.matrix_norm_nonneg _) (MetricCone.matrix_norm_nonneg _) two_ne_zero).1 hw).le
  · rw [cone_norm_sq_add h hE hi hy]
    have i₁ := MetricCone.pairing_box_add_of_opposite (ζ E (a + b)) (ζ E a ⊞₂ y) (ζ E b)
    have i₂ := MetricCone.pairing_box_add_of_opposite y (ζ E a ⊞₂ y) (ζ E b)
    rw [MetricCone.matrix_family_pairing_comm (ζ E a ⊞₂ y ⊞₂ ζ E b), MetricCone.matrix_family_pairing_comm (ζ E a ⊞₂ y ⊞₂ ζ E b)]
    rw [e₂, e₃, e₄, MetricCone.pairing_self_eq_norm_sq] at *
    linarith
end Family

section One
variable {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E)
include hE
theorem norm_sq_eq_gram_sum : MetricCone.isi_100 (zeta ζ E) ^ 2 = n * κ := by
  rw [← MetricCone.pairing_self_eq_norm_sq, show zeta ζ E = ζ (fun _ : Unit => E) (independence_bounds_of_model_lifting_jump n 1) from rfl,
    pairing_jump_eq_weighted_sum h (uniform_single_coordinate hE)]
  simp
theorem zeta_norm_eq_sqrt : MetricCone.isi_100 (zeta ζ E) = √(n * κ) := by
  rw [← norm_sq_eq_gram_sum h hE, Real.sqrt_sq (MetricCone.matrix_norm_nonneg _)]
theorem smul_zeta_eq_reindex (g : configuration_permutation_subgroup) : g • zeta ζ E = zeta ζ (prime_power_lift_condition_reindex g E) := h.modular_action_equivariance (fun _ : Unit => E) _ g (uniform_single_coordinate hE)
theorem zeta_bounded_observable {Δ : Type} {Z : characteristic_locus → Δ} (int_109 : observable_relation E Z) : bounded_observable W Z (zeta ζ E) := by
  refine ⟨h.target_mem_of_evaluation (fun _ : Unit => E) _ (uniform_single_coordinate hE), fun g hg => ?_⟩
  rw [smul_zeta_eq_reindex h hE]
  congr 1
  funext ω
  exact int_109 _ _ (congrFun hg ω)
theorem zeta_add_observable_cancel {Δ : Type} {Z : characteristic_locus → Δ} (hi : Indep E Z) (f : Δ → ZMod (p ^ n)) :
    zeta ζ (fun ω => E ω + f (Z ω)) ⊞₂ scaled_pair_sum W l Z = zeta ζ E ⊞₂ scaled_pair_sum W l Z := h.independent_residue_law E Z f _ hE hi sum_top_one_le_one
theorem dist_zeta_le {E' : characteristic_locus → ZMod (p ^ n)} (hle_121 : siegel_uniformization_1 E') :
    dist (zeta ζ E) (zeta ζ E') ≤ 4 * l * √(H fun ω => E ω - E' ω) := by
  refine (h.mod E E' _ hE hle_121).trans ?_
  gcongr
  calc _ ≤ (l : ℝ) * 1 := by
        gcongr
        exact_mod_cast sum_top_one_le_one
    _ = l := mul_one _
theorem zeta_scaled_pairing {Δ : Type} {Z : characteristic_locus → Δ} (hi : Indep E Z) (c : ℝ≥0) :
    MetricCone.matrix_family_bilinear_form (zeta ζ E) (scaled_pair_sum W c (exi_114 E Z)) = c * (n * κ₁) := by
  rw [show scaled_pair_sum W c (exi_114 E Z) = c • scaled_pair_sum W 1 (exi_114 E Z) by simp only [scaled_pair_sum, one_smul],
    MetricCone.matrix_family_bilinear_form_smul_right]
  rw [show zeta ζ E = ζ (fun _ : Unit => E) fun q => top n 1 q.2 from rfl, h.independent_residue_estimate E Z _ hE hi,
    paired_integrals_top]
end One

section Two
theorem zeta_add_eq_jump {E : Fin 2 → characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 fun ω α => E α ω) :
    zeta ζ (E 0) ⊞₂ zeta ζ (E 1) = ζ E (independence_bounds_of_model_lifting_jump n 1) := by
  have e : (1 : Fin 2 → ℝ≥0) = Pi.single 0 1 + Pi.single 1 1 := by
    funext i
    fin_cases i <;> simp
  rw [e, lifting_jump_add, h.add E _ _ hE, zeta_single h hE, zeta_single h hE]
theorem zeta_add_absorption {A B : characteristic_locus → ZMod (p ^ n)} (hu : siegel_uniformization_1 (exi_114 A B)) :
    zeta ζ (fun ω => A ω + B ω) ⊞₂ zeta ζ B = zeta ζ A ⊞₂ zeta ζ B := by
  have hAB : siegel_uniformization_1 fun ω α => (![A, B] : Fin 2 → characteristic_locus → ZMod (p ^ n)) α ω := uniformization_pair_of_ne.2 hu
  have hSB : siegel_uniformization_1 fun ω α => (![fun ω => A ω + B ω, B] : Fin 2 → characteristic_locus → ZMod (p ^ n)) α ω :=
    uniformization_pair_of_ne.2 (uniformization_add_left hu)
  have height_linear_forms_le : Function.update ![A, B] 0 (fun ω => 1 * (![A, B] : Fin 2 → characteristic_locus → ZMod (p ^ n)) 0 ω +
      1 * (![A, B] : Fin 2 → characteristic_locus → ZMod (p ^ n)) 1 ω) = ![fun ω => A ω + B ω, B] := by
    funext i
    fin_cases i <;> simp
  have := h.finite_polynomial_system_estimate ![A, B] (independence_bounds_of_model_lifting_jump n 1) 0 1 1 1 (by decide) isUnit_one hAB fun _ => le_rfl
  rw [height_linear_forms_le] at this
  have l₁ := zeta_add_eq_jump h hSB
  have l₂ := zeta_add_eq_jump h hAB
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at l₁ l₂
  rw [l₁, l₂, this]
end Two

end Ari_102.number_field_zeta_condition.ResidueDistributions
