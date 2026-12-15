module

public import P.IntegralBlockFormInjective_M84051
public import P.ExistsBoundedIndexSpanningFamily_M49599
public import P.Core_M77016
public import P.ZeroOneNeZero_M02445
import P.UniformizationAddLeft_M71135
import P.AlgebraicIndependentOfAdjoinEqTop_M78089

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition
open MetricCone

def stable_under_fiber_extension (q l : ℕ) : characteristic_locus → ℕ := fun ω => ω (PrimeLocalAnalysis.sum_sq_norm_inner_matrix_mul_vec_eq q l)
def image_kernel_factorizations {K : Type} [Field K] (W : NormalizedMeasureAction K) (l : ℝ≥0) (q l₁ l₂ : ℕ) : Fin 3 → W.M.F :=
  ![scaled_pair_sum W l (stable_under_fiber_extension q l₁), scaled_pair_sum W l fun ω => (stable_under_fiber_extension q l₁ ω + stable_under_fiber_extension q l₂ ω) % q, scaled_pair_sum W l (stable_under_fiber_extension q l₂)]
def local_measure_element {K : Type} [Field K] (W : NormalizedMeasureAction K) (l : ℝ≥0) (q l₁ l₂ : ℕ) : W.M.F :=
  scaled_pair_sum W (3 / 2 * l) (PrimeLocalAnalysis.exi_114 (stable_under_fiber_extension q l₁) (stable_under_fiber_extension q l₂))

def characteristic_exponents (q l₁ l₂ : ℕ) : Fin 3 → characteristic_locus → ℕ := ![stable_under_fiber_extension q l₁, fun ω => (stable_under_fiber_extension q l₁ ω + stable_under_fiber_extension q l₂ ω) % q, stable_under_fiber_extension q l₂]
def degree_product_le (q l₁ l₂ : ℕ) : Finset prime_measure_index := {PrimeLocalAnalysis.sum_sq_norm_inner_matrix_mul_vec_eq q l₁, PrimeLocalAnalysis.sum_sq_norm_inner_matrix_mul_vec_eq q l₂}
section IndexedClassPresentation
variable {q l₁ l₂ : ℕ} {l : ℝ≥0}
theorem period_vector_identity {K : Type} [Field K] (W : NormalizedMeasureAction K) (v : Fin 3) : image_kernel_factorizations W l q l₁ l₂ v = scaled_pair_sum W l (characteristic_exponents q l₁ l₂ v) := by
  fin_cases v <;> rfl
theorem depends_on_pair_union : DependsOn (PrimeLocalAnalysis.exi_114 (stable_under_fiber_extension q l₁) (stable_under_fiber_extension q l₂)) (degree_product_le q l₁ l₂ : Set prime_measure_index) := fun ω ω' h => by
  simp only [PrimeLocalAnalysis.exi_114, stable_under_fiber_extension, h (PrimeLocalAnalysis.sum_sq_norm_inner_matrix_mul_vec_eq q l₁) (by simp [degree_product_le]), h (PrimeLocalAnalysis.sum_sq_norm_inner_matrix_mul_vec_eq q l₂) (by simp [degree_product_le])]
theorem depends_on_pair_indices (v : Fin 3) : DependsOn (characteristic_exponents q l₁ l₂ v) (degree_product_le q l₁ l₂ : Set prime_measure_index) := fun ω ω' h => by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj (depends_on_pair_union h)
  fin_cases v <;> simp [characteristic_exponents, h₁, h₂]

theorem residue_image_kernel_factorizations {A : DenseRationalPlaceSystem} (P : Nat.Primes) (v : Fin 3) :
    A.map_105 P (image_kernel_factorizations A.toNormalizedMeasureAction l q l₁ l₂ v) = image_kernel_factorizations (A.res P) l q l₁ l₂ v := by
  rw [period_vector_identity, period_vector_identity, residue_scaled_pair_sum P ⟨_, depends_on_pair_indices v⟩]
theorem residue_local_measure_element {A : DenseRationalPlaceSystem} (P : Nat.Primes) :
    A.map_105 P (local_measure_element A.toNormalizedMeasureAction l q l₁ l₂) = local_measure_element (A.res P) l q l₁ l₂ :=
  residue_scaled_pair_sum P ⟨_, depends_on_pair_union⟩

private theorem generator_function_eq_val (hq : 2 ≤ q) (a : ℕ) : stable_under_fiber_extension q a = fun ω => (PrimeLocalAnalysis.exists_geometric_bound_of_generators q a ω).val := funext fun ω => by
  have lt : (ω (PrimeLocalAnalysis.sum_sq_norm_inner_matrix_mul_vec_eq q a) : ℕ) < q - 2 + 2 := (ω (PrimeLocalAnalysis.sum_sq_norm_inner_matrix_mul_vec_eq q a)).2
  exact (ZMod.val_cast_of_lt (lt.trans_eq (Nat.sub_add_cancel hq))).symm
private theorem uniformization_pair_of_ne_1 [NeZero q] (hq : 2 ≤ q) (h : l₁ ≠ l₂) : siegel_uniformization_1 (PrimeLocalAnalysis.exi_114 (PrimeLocalAnalysis.exists_geometric_bound_of_generators q l₁) (PrimeLocalAnalysis.exists_geometric_bound_of_generators q l₂)) :=
  PrimeSet.uniform_of_surjective_additive (PrimeLocalAnalysis.uniformization_row_sum hq ⟨![l₁, l₂], by simp [h]⟩) (fun w => (w 0, w 1)) (fun _ _ => rfl)
    fun c => ⟨![c.1, c.2], rfl⟩

variable {K : Type} [Field K] (W : NormalizedMeasureAction K)
private theorem scaled_pair_sum_injective_relabel {Γ Δ : Type} (Z : characteristic_locus → Γ) {f : Γ → Δ} (hf : Function.Injective f) :
    scaled_pair_sum W l (fun ω => f (Z ω)) = scaled_pair_sum W l Z :=
  congrArg (l • ·) (PrimeLocalAnalysis.valuation_matrix_eq_of_same_fibers (fun _ _ e => congrArg f e) fun _ _ e => hf e)
private theorem scaled_pair_sum_comparison [NeZero q] (hq : 2 ≤ q) : image_kernel_factorizations W l q l₁ l₂ =
    ![scaled_pair_sum W l (PrimeLocalAnalysis.exists_geometric_bound_of_generators q l₁), scaled_pair_sum W l (PrimeLocalAnalysis.exists_geometric_bound_of_generators q l₁ + PrimeLocalAnalysis.exists_geometric_bound_of_generators q l₂), scaled_pair_sum W l (PrimeLocalAnalysis.exists_geometric_bound_of_generators q l₂)] := by
  simp only [image_kernel_factorizations, generator_function_eq_val hq, ← ZMod.val_add, scaled_pair_sum_injective_relabel W _ (ZMod.val_injective q)]
  rfl
private theorem generator_distance_bound [NeZero q] (hq : 2 ≤ q) :
    local_measure_element W l q l₁ l₂ = scaled_pair_sum W (3 / 2 * l) (PrimeLocalAnalysis.exi_114 (PrimeLocalAnalysis.exists_geometric_bound_of_generators q l₁) (PrimeLocalAnalysis.exists_geometric_bound_of_generators q l₂)) := by
  rw [local_measure_element, generator_function_eq_val hq, generator_function_eq_val hq]
  exact scaled_pair_sum_injective_relabel W (PrimeLocalAnalysis.exi_114 (PrimeLocalAnalysis.exists_geometric_bound_of_generators q l₁) (PrimeLocalAnalysis.exists_geometric_bound_of_generators q l₂)) ((ZMod.val_injective q).prodMap (ZMod.val_injective q))
end IndexedClassPresentation

theorem image_kernel_norm_sq_bound {K : Type} [Field K] (W : NormalizedMeasureAction K) (l : ℝ≥0) {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (h : l₁ ≠ l₂) :
    MetricCone.isi_100 (local_measure_element W l q l₁ l₂) ^ 2 = 9 / 2 * (l ^ 2 * Real.log q) ∧
    ∀ v, MetricCone.isi_100 (image_kernel_factorizations W l q l₁ l₂ v) ^ 2 = l ^ 2 * Real.log q ∧
      MetricCone.matrix_family_bilinear_form (image_kernel_factorizations W l q l₁ l₂ v) (local_measure_element W l q l₁ l₂) = 3 / 2 * (l ^ 2 * Real.log q) := by
  have : NeZero q := ⟨by omega⟩
  have eventually_norm_sub_fderiv_le_second_variable := uniformization_pair_of_ne_1 hq h
  have nested : ∀ {Z : characteristic_locus → ZMod q}, siegel_uniformization_1 Z → PrimeLocalAnalysis.observable_relation Z (PrimeLocalAnalysis.exi_114 (PrimeLocalAnalysis.exists_geometric_bound_of_generators q l₁) (PrimeLocalAnalysis.exists_geometric_bound_of_generators q l₂)) →
      MetricCone.isi_100 (scaled_pair_sum W l Z) ^ 2 = l ^ 2 * Real.log q ∧
        MetricCone.matrix_family_bilinear_form (scaled_pair_sum W l Z) (local_measure_element W l q l₁ l₂) = 3 / 2 * (l ^ 2 * Real.log q) := fun int_109 fn => by
    rw [generator_distance_bound W hq, MetricCone.matrix_family_pairing_comm, scaled_pair_bilinear W _ _ eventually_norm_sub_fderiv_le_second_variable.1 fn, int_109.H, ZMod.card]
    exact ⟨PrimeSet.scaled_pair_norm_sq W l int_109, by push_cast; ring⟩
  refine ⟨?_, fun v => ?_⟩
  · rw [generator_distance_bound W hq, scaled_pair_norm_sq_1 W _ eventually_norm_sub_fderiv_le_second_variable.1, eventually_norm_sub_fderiv_le_second_variable.H, Fintype.card_prod, ZMod.card, Nat.cast_mul,
      Real.log_mul (NeZero.ne _) (NeZero.ne _)]
    push_cast
    ring
  · rw [scaled_pair_sum_comparison W hq]
    fin_cases v
    · exact nested (PrimeLocalAnalysis.uniform_pair_iff.1 eventually_norm_sub_fderiv_le_second_variable).1 fun _ _ e => congrArg Prod.fst e
    · exact nested (PrimeSet.uniformization_add_left eventually_norm_sub_fderiv_le_second_variable) fun _ _ e => congrArg (fun a => a.1 + a.2) e
    · exact nested (PrimeLocalAnalysis.uniform_pair_iff.1 eventually_norm_sub_fderiv_le_second_variable).2.1 fun _ _ e => congrArg Prod.snd e
theorem local_factorization_card_bound {K : Type} [Field K] (W : NormalizedMeasureAction K) {l : ℝ≥0} {q l₁ l₂ ρ : ℕ} (hq : 2 ≤ q) (h : l₁ ≠ l₂)
    (hρ : 0 < ρ) (v : Fin 3) :
    dist (exists_nonzero_twisted_power_sum ρ (image_kernel_factorizations W l q l₁ l₂ v)) (image_kernel_factorizations W l q l₁ l₂ v) ≤ 2 + 2 * (l ^ 2 * Real.log q) / ρ := by
  have loc : Loc (characteristic_exponents q l₁ l₂ v) := ⟨_, depends_on_pair_indices v⟩
  rw [← ((image_kernel_norm_sq_bound W l hq h).2 v).1, period_vector_identity, scaled_pair_norm_sq_1 _ _ loc, dist_comm]
  exact scaled_pair_estimate_1 _ l loc hρ
theorem interpolant_norm_estimate {K : Type} [Field K] [Infinite K] [CharP K 2] [PerfectRing K 2] (W : NormalizedMeasureAction K) (l : ℝ≥0)
    {q l₁ l₂ : ℕ} (hq : 3 ≤ q) (ho : Odd q) (h : l₁ ≠ l₂) (s : OnePoint K) :
    MetricCone.isi_100 (perfect_field_interpolant 2 (integral_block_form K) (image_kernel_factorizations W l q l₁ l₂) s) ^ 2 ≤ 9 / 2 * (l ^ 2 * Real.log q) := by
  have : NeZero q := ⟨by omega⟩
  rw [scaled_pair_sum_comparison W (by omega), PrimeSet.cone_norm_eq 2 W.mass]
  exact PrimeSet.scaled_triangle_sq_le W l (by omega) ho (uniformization_pair_of_ne_1 (by omega) h)
theorem twisted_power_sum_factorization {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C} (hA : d.UniformBoxBounds C) (l : ℝ≥0) {q l₁ l₂ ρ : ℕ} (hq : 3 ≤ q)
    (ho : Odd q) (h : l₁ ≠ l₂) (hρ : 0 < ρ) :
    MetricCone.isi_100 (affine_pair_value A.mass (integral_block_form ℚ) (fun v => exists_nonzero_twisted_power_sum ρ (image_kernel_factorizations A.toNormalizedMeasureAction l q l₁ l₂ v)) (0, 1)) ≤
      √(9 / 2 * (l ^ 2 * Real.log q)) + 3 * (2 + 2 * (l ^ 2 * Real.log q) / ρ) := by
  let P : Nat.Primes := ⟨2, Nat.prime_two⟩
  have red := affine_pair_norm_le hA (y := fun v => exists_nonzero_twisted_power_sum ρ (image_kernel_factorizations A.toNormalizedMeasureAction l q l₁ l₂ v))
    (fun v => period_vector_identity A.toNormalizedMeasureAction v ▸ twisted_pair_sum_parity hA ⟨_, depends_on_pair_indices v⟩) (fun v => twisted_sum_bounded_filtration ρ _) P
  simp only [residue_map_twisted_power_sum, residue_image_kernel_factorizations] at red
  have mab_100 := (interpolate_dist_and_size_le (A.res P).mass P integral_block_form_injective (fun v => exists_nonzero_twisted_power_sum ρ (image_kernel_factorizations (A.res P) l q l₁ l₂ v))
    (image_kernel_factorizations (A.res P) l q l₁ l₂) (0 : prime_field_alg_closure P)).1.trans
    (Finset.sum_le_card_nsmul _ _ _ fun v _ => local_factorization_card_bound (A.res P) (by omega) h hρ v)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at mab_100
  have h_loc_15011 := Real.le_sqrt_of_sq_le (interpolant_norm_estimate (K := AlgebraicClosure (ZMod 2)) (A.res P) l hq ho h (0 : prime_field_alg_closure P))
  exact red.trans ((dist_triangle _ _ 0).trans ((add_le_add mab_100 h_loc_15011).trans_eq (add_comm _ _)))

end Ari_102.number_field_zeta_condition
