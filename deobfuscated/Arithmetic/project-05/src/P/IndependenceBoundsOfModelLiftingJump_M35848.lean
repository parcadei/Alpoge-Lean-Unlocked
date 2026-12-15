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
  simp [top, Fin.ext_iff]
theorem lifting_jump_add (s t : σ → ℝ≥0) : independence_bounds_of_model_lifting_jump n (s + t) = independence_bounds_of_model_lifting_jump n s + independence_bounds_of_model_lifting_jump n t := by
  funext q
  simp only [independence_bounds_of_model_lifting_jump, top, Pi.add_apply]
  split_ifs <;> simp
theorem sum_top_one_le_one : ∑ j, top n 1 j ≤ 1 := by
  cases n <;> simp [top_succ_apply]
theorem paired_integrals_top (κ : ℝ) : paired_integrals_eq_diagonal n κ (top n 1) = n * κ := by
  cases n <;> simp [paired_integrals_eq_diagonal, top_succ_apply, apply_ite NNReal.toReal]
theorem jump_pairing_eq_sum [Fintype σ] [DecidableEq σ] (κ : ℝ) (s t : σ → ℝ≥0) :
    ∑ x, ∑ y, (independence_bounds_of_model_lifting_jump n s x : ℝ) * sum_100 σ n κ x y * independence_bounds_of_model_lifting_jump n t y = (∑ α, (s α : ℝ) * t α) * (n * κ) := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [Fintype.sum_prod_type, independence_bounds_of_model_lifting_jump, top_succ_apply, apply_ite NNReal.toReal, sum_100, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp
    ring
end Weights

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} {n : ℕ} {ζ : IndependentSum W n} {κ κ₁ : ℝ} {l : ℝ≥0}
def zeta (ζ : IndependentSum W n) (E : characteristic_locus → ZMod (p ^ n)) : W.M.F := ζ (fun _ : Unit => E) fun q => top n 1 q.2

omit [NeZero p] in
theorem bounded_observable_scaled_pair_sum (c : ℝ≥0) {Δ : Type} {Z : characteristic_locus → Δ} (h : Loc Z) : bounded_observable W Z (scaled_pair_sum W c Z) :=
  ⟨(subspace_divisor_bounded_sublattice _).smul_step_bounds c fun t => Fin_101.generated_sublattice_mem_divisor_data_1 (.gen ⟨_, t, eventual_residue_model_of_local h, rfl⟩),
    fun g hg => by rw [scaled_pair_sum_reindex_1 W g c h, hg]⟩
omit [NeZero p] in
theorem zero_observable_bounded {Δ : Type} (Z : characteristic_locus → Δ) : bounded_observable W Z 0 := ⟨(subspace_divisor_bounded_sublattice _).zero_step, fun g _ => pri_109 g⟩

variable (h : IndependentSumAdditivity ζ κ κ₁ l)
include h

section Family
variable {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 fun ω α => E α ω)
include hE
theorem zeta_zero : ζ E 0 = 0 := by
  rw [← MetricCone.nnreal_zero_smul (ζ E 0), ← h.smul E 0 0 hE, _root_.smul_zero]
theorem pairing_jump_eq_weighted_sum (s t : σ → ℝ≥0) :
    MetricCone.matrix_family_bilinear_form (ζ E (independence_bounds_of_model_lifting_jump n s)) (ζ E (independence_bounds_of_model_lifting_jump n t)) = (∑ α, (s α : ℝ) * t α) * (n * κ) := by
  rw [h.gram E _ _ hE, jump_pairing_eq_sum]
theorem bilinear_transform_identity (a b c : σ × Fin n → ℝ≥0) :
    MetricCone.matrix_family_bilinear_form (ζ E a) (ζ E (b + c)) = MetricCone.matrix_family_bilinear_form (ζ E a) (ζ E b) + MetricCone.matrix_family_bilinear_form (ζ E a) (ζ E c) := by
  simp only [h.gram E _ _ hE, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]
theorem zeta_single (α : σ) : ζ E (independence_bounds_of_model_lifting_jump n (Pi.single α 1)) = zeta ζ (E α) := by
  rw [h.sub E ⟨fun _ : Unit => α, fun _ _ _ => rfl⟩ _ hE fun q hq => ?_]
  · exact congrArg (ζ _) (funext fun q => congrArg (top n · q.2) (Pi.single_eq_same α 1))
  · have : q.1 ≠ α := fun e => hq ⟨(), e.symm⟩
    simp [independence_bounds_of_model_lifting_jump, top, this]

variable {Δ : Type} {Z : characteristic_locus → Δ} (hi : Indep (fun ω α => E α ω) Z) {y y' : W.M.F}
include hi
theorem orthogonal_pairing_add (hy : bounded_observable W Z y) (hy' : bounded_observable W Z y') (a b : σ × Fin n → ℝ≥0) :
    MetricCone.matrix_family_bilinear_form (ζ E a ⊞₂ y) (ζ E b ⊞₂ y') = MetricCone.matrix_family_bilinear_form (ζ E a) (ζ E b) + MetricCone.matrix_family_bilinear_form y y' := by
  have norm : ∀ a {y}, bounded_observable W Z y → MetricCone.isi_100 (ζ E a ⊞₂ y) ^ 2 = MetricCone.isi_100 (ζ E a) ^ 2 + MetricCone.isi_100 y ^ 2 := by
    intro a y hy
    have := h.prod E Z a 0 y 0 hE hi hy (zero_observable_bounded Z)
    rwa [zeta_zero h hE, box_zero_eq_top] at this
  rw [MetricCone.matrix_family_bilinear_form, MetricCone.matrix_family_bilinear_form, MetricCone.matrix_family_bilinear_form, norm a hy, norm b hy', h.prod E Z a b y y' hE hi hy hy']
  ring
theorem translate_add_translate (hy : bounded_observable W Z y) (a b : σ × Fin n → ℝ≥0) : ζ E a ⊞₂ y ⊞₂ ζ E b = ζ E (a + b) ⊞₂ y := by
  have left := fun a => orthogonal_pairing_add h hE hi hy hy a
  have right := fun a b => orthogonal_pairing_add h hE hi hy (zero_observable_bounded Z) a b
  simp only [box_zero_eq_top, bilinear_form_zero_right, add_zero] at right
  have add := bilinear_transform_identity h hE (a + b) a b
  have sq : MetricCone.isi_100 (ζ E a ⊞₂ y ⊞₂ ζ E b) ^ 2 = MetricCone.isi_100 (ζ E (a + b) ⊞₂ y) ^ 2 := by
    rw [norm_add_sq_1, ← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq (_ ⊞₂ y), left, left, right, pairing_self_eq_norm_sq (ζ E (a + b)), h.add E a b hE,
      norm_add_sq_1, pairing_self_eq_norm_sq]
    ring
  refine (add_of_eventual_residue_model ((sq_le_sq₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _)).1 sq.ge) (le_of_eq ?_)).symm
  rw [sq, ← pairing_self_eq_norm_sq, left, left, right, add]
  ring
end Family

section One
variable {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E)
include hE
theorem norm_sq_eq_gram_sum : MetricCone.isi_100 (zeta ζ E) ^ 2 = n * κ := by
  simpa [pairing_self_eq_norm_sq] using! pairing_jump_eq_weighted_sum h (E := fun _ : Unit => E) (uniform_single_coordinate hE) 1 1
theorem zeta_norm_eq_sqrt : MetricCone.isi_100 (zeta ζ E) = √(n * κ) := by
  rw [← norm_sq_eq_gram_sum h hE, Real.sqrt_sq (matrix_norm_nonneg _)]
theorem smul_zeta_eq_reindex (g : configuration_permutation_subgroup) : g • zeta ζ E = zeta ζ (prime_power_lift_condition_reindex g E) := h.modular_action_equivariance _ _ g (uniform_single_coordinate hE)
theorem zeta_bounded_observable {Δ : Type} {Z : characteristic_locus → Δ} (int_109 : observable_relation E Z) : bounded_observable W Z (zeta ζ E) :=
  ⟨h.target_mem_of_evaluation _ _ (uniform_single_coordinate hE), bou_100.mono (fun g hg => by rw [smul_zeta_eq_reindex h hE, hg]) int_109⟩
theorem zeta_add_observable_cancel {Δ : Type} {Z : characteristic_locus → Δ} (hi : Indep E Z) (f : Δ → ZMod (p ^ n)) :
    zeta ζ (fun ω => E ω + f (Z ω)) ⊞₂ scaled_pair_sum W l Z = zeta ζ E ⊞₂ scaled_pair_sum W l Z := h.independent_residue_law E Z f _ hE hi sum_top_one_le_one
theorem dist_zeta_le {E' : characteristic_locus → ZMod (p ^ n)} (hle_121 : siegel_uniformization_1 E') :
    dist (zeta ζ E) (zeta ζ E') ≤ 4 * l * √(H fun ω => E ω - E' ω) := by
  refine (h.mod E E' _ hE hle_121).trans ?_
  have : ((∑ j, top n 1 j : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast sum_top_one_le_one
  gcongr
  exact mul_le_of_le_one_right l.2 this
theorem zeta_scaled_pairing {Δ : Type} {Z : characteristic_locus → Δ} (hi : Indep E Z) (c : ℝ≥0) :
    MetricCone.matrix_family_bilinear_form (zeta ζ E) (scaled_pair_sum W c (exi_114 E Z)) = c * (n * κ₁) := by
  have := h.independent_residue_estimate E Z (fun q => top n 1 q.2) hE hi
  rw [scaled_pair_sum, one_smul, paired_integrals_top] at this
  rw [scaled_pair_sum, matrix_family_bilinear_form_smul_right, ← this]
  rfl
end One

section Two
theorem zeta_add_eq_jump {E : Fin 2 → characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 fun ω α => E α ω) :
    zeta ζ (E 0) ⊞₂ zeta ζ (E 1) = ζ E (independence_bounds_of_model_lifting_jump n 1) := by
  rw [← zeta_single h hE, ← zeta_single h hE, ← h.add E _ _ hE, ← lifting_jump_add]
  congr 2
  funext α
  fin_cases α <;> simp
theorem zeta_add_absorption {A B : characteristic_locus → ZMod (p ^ n)} (hu : siegel_uniformization_1 (exi_114 A B)) :
    zeta ζ (fun ω => A ω + B ω) ⊞₂ zeta ζ B = zeta ζ A ⊞₂ zeta ζ B := by
  have h₁ : siegel_uniformization_1 fun ω α => ![A, B] α ω := uniformization_pair_of_ne.2 hu
  have h₂ : siegel_uniformization_1 fun ω α => ![fun ω => A ω + B ω, B] α ω := uniformization_pair_of_ne.2 (uniformization_add_left hu)
  refine (zeta_add_eq_jump h h₂).trans (Eq.trans ?_ (zeta_add_eq_jump h h₁).symm)
  rw [← h.finite_polynomial_system_estimate ![A, B] (independence_bounds_of_model_lifting_jump n 1) 0 1 1 1 zero_ne_one isUnit_one h₁ fun _ => le_rfl]
  congr 1
  funext α
  fin_cases α <;> simp
end Two

end Ari_102.number_field_zeta_condition.ResidueDistributions
