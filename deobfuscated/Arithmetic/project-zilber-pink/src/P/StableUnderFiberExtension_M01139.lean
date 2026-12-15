module

public import P.IntegralBlockFormInjective_M89237
public import P.ExistsBoundedIndexSpanningFamily_M49599
public import P.Core_M77016
public import P.ZeroOneNeZero_M98952
import P.UniformizationAddLeft_M11025
import P.AlgebraicIndependentOfAdjoinEqTop_M78089

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.CompatibleLevelOperators.Ari_102.number_field_zeta_condition
open _root_.Ari_102 _root_.Ari_102.number_field_zeta_condition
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
theorem period_vector_identity {K : Type} [Field K] (W : NormalizedMeasureAction K) (v : Fin 3) :
    image_kernel_factorizations W l q l₁ l₂ v = scaled_pair_sum W l (characteristic_exponents q l₁ l₂ v) := by
  fin_cases v <;> rfl
theorem depends_on_pair_union : DependsOn (PrimeLocalAnalysis.exi_114 (stable_under_fiber_extension q l₁) (stable_under_fiber_extension q l₂)) (degree_product_le q l₁ l₂ : Set prime_measure_index) :=
  fun _ _ h => by
    simp [degree_product_le] at h
    simp [PrimeLocalAnalysis.exi_114, stable_under_fiber_extension, h]
theorem depends_on_pair_indices (v : Fin 3) : DependsOn (characteristic_exponents q l₁ l₂ v) (degree_product_le q l₁ l₂ : Set prime_measure_index) :=
  fun _ _ h => by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj (depends_on_pair_union h)
    fin_cases v <;> simp [characteristic_exponents, h₁, h₂]
theorem residue_image_kernel_factorizations {A : DenseRationalPlaceSystem} (P : Nat.Primes) (v : Fin 3) :
    A.map_105 P (image_kernel_factorizations A.toNormalizedMeasureAction l q l₁ l₂ v) = image_kernel_factorizations (A.res P) l q l₁ l₂ v := by
  simp only [period_vector_identity]
  exact residue_scaled_pair_sum P ⟨_, depends_on_pair_indices v⟩
theorem residue_local_measure_element {A : DenseRationalPlaceSystem} (P : Nat.Primes) :
    A.map_105 P (local_measure_element A.toNormalizedMeasureAction l q l₁ l₂) = local_measure_element (A.res P) l q l₁ l₂ :=
  residue_scaled_pair_sum P ⟨_, depends_on_pair_union⟩
private theorem generator_function_eq_val (hq : 2 ≤ q) (a : ℕ) : stable_under_fiber_extension q a = fun ω => (PrimeLocalAnalysis.exists_geometric_bound_of_generators q a ω).val := by
  funext ω
  simp only [stable_under_fiber_extension, PrimeLocalAnalysis.exists_geometric_bound_of_generators, ZMod.val_natCast]
  exact (Nat.mod_eq_of_lt ((ω _).2.trans_eq (Nat.sub_add_cancel hq))).symm
private theorem uniformization_pair_of_ne_1 [NeZero q] (hq : 2 ≤ q) (h : l₁ ≠ l₂) :
    siegel_uniformization_1 (PrimeLocalAnalysis.exi_114 (PrimeLocalAnalysis.exists_geometric_bound_of_generators q l₁) (PrimeLocalAnalysis.exists_geometric_bound_of_generators q l₂)) :=
  PrimeSet.uniform_of_surjective_additive (PrimeLocalAnalysis.uniformization_row_sum hq ⟨![l₁, l₂], fun a b e => by
    fin_cases a <;> fin_cases b <;> simp_all⟩) (fun w => (w 0, w 1)) (fun _ _ => rfl)
    fun c => ⟨![c.1, c.2], rfl⟩
private theorem uniform_observable_of_uniform_pair [NeZero q] {U V : characteristic_locus → ZMod q} (h : siegel_uniformization_1 (PrimeLocalAnalysis.exi_114 U V))
    (v : Fin 3) :
    siegel_uniformization_1 (![U, U + V, V] v) ∧ PrimeLocalAnalysis.observable_relation (![U, U + V, V] v) (PrimeLocalAnalysis.exi_114 U V) := by
  refine ⟨?_, fun a b e => ?_⟩
  · obtain ⟨hU, hV, -⟩ := PrimeLocalAnalysis.uniform_pair_iff.1 h
    fin_cases v
    exacts [hU, PrimeSet.uniformization_add_left h, hV]
  · fin_cases v <;> simp_all
variable {K : Type} [Field K] (W : NormalizedMeasureAction K)
private theorem scaled_pair_sum_injective_relabel {Γ Δ : Type} (Z : characteristic_locus → Γ) {f : Γ → Δ} (hf : Function.Injective f) :
    scaled_pair_sum W l (fun ω => f (Z ω)) = scaled_pair_sum W l Z :=
  congrArg (fun s => l • W.F (configuration_space.F s)) (Setoid.ext fun _ _ => ⟨fun e => hf e, congrArg f⟩)
private theorem bounded_integral_triple {U V : characteristic_locus → ZMod q} (v : Fin 3) :
    ![scaled_pair_sum W l U, scaled_pair_sum W l (U + V), scaled_pair_sum W l V] v = scaled_pair_sum W l (![U, U + V, V] v) := by
  fin_cases v <;> rfl
private theorem scaled_pair_sum_comparison [NeZero q] (hq : 2 ≤ q) : image_kernel_factorizations W l q l₁ l₂ =
    ![scaled_pair_sum W l (PrimeLocalAnalysis.exists_geometric_bound_of_generators q l₁), scaled_pair_sum W l (PrimeLocalAnalysis.exists_geometric_bound_of_generators q l₁ + PrimeLocalAnalysis.exists_geometric_bound_of_generators q l₂),
      scaled_pair_sum W l (PrimeLocalAnalysis.exists_geometric_bound_of_generators q l₂)] := by
  funext v
  fin_cases v <;>
  · refine (congrArg (scaled_pair_sum W l) ?_).trans (scaled_pair_sum_injective_relabel W _ (ZMod.val_injective q))
    funext ω
    simp [generator_function_eq_val hq, ZMod.val_add]
private theorem generator_distance_bound [NeZero q] (hq : 2 ≤ q) :
    local_measure_element W l q l₁ l₂ =
      scaled_pair_sum W (3 / 2 * l) (PrimeLocalAnalysis.exi_114 (PrimeLocalAnalysis.exists_geometric_bound_of_generators q l₁) (PrimeLocalAnalysis.exists_geometric_bound_of_generators q l₂)) := by
  refine Eq.trans ?_ (scaled_pair_sum_injective_relabel W _ ((ZMod.val_injective q).prodMap (ZMod.val_injective q)))
  rw [local_measure_element, generator_function_eq_val hq, generator_function_eq_val hq]
  rfl
end IndexedClassPresentation

theorem image_kernel_norm_sq_bound {K : Type} [Field K] (W : NormalizedMeasureAction K) (l : ℝ≥0) {q l₁ l₂ : ℕ} (hq : 2 ≤ q)
    (h : l₁ ≠ l₂) :
    MetricCone.isi_100 (local_measure_element W l q l₁ l₂) ^ 2 = 9 / 2 * (l ^ 2 * Real.log q) ∧
    ∀ v, MetricCone.isi_100 (image_kernel_factorizations W l q l₁ l₂ v) ^ 2 = l ^ 2 * Real.log q ∧
      MetricCone.matrix_family_bilinear_form (image_kernel_factorizations W l q l₁ l₂ v) (local_measure_element W l q l₁ l₂) = 3 / 2 * (l ^ 2 * Real.log q) := by
  haveI : NeZero q := ⟨by omega⟩
  have h2 := uniformization_pair_of_ne_1 hq h
  rw [generator_distance_bound W hq, scaled_pair_sum_comparison W hq]
  refine ⟨?_, fun v => ?_⟩
  · rw [scaled_pair_norm_sq_1 W _ h2.1, h2.H, Fintype.card_prod, ZMod.card, ← sq, Nat.cast_pow, Real.log_pow]
    push_cast
    ring
  obtain ⟨u, f⟩ := uniform_observable_of_uniform_pair h2 v
  rw [bounded_integral_triple, scaled_pair_norm_sq_1 W _ u.1, MetricCone.matrix_family_pairing_comm, scaled_pair_bilinear W _ _ h2.1 f, u.H, ZMod.card]
  exact ⟨rfl, by push_cast; ring⟩
theorem local_factorization_card_bound {K : Type} [Field K] (W : NormalizedMeasureAction K) {l : ℝ≥0} {q l₁ l₂ ρ : ℕ} (hq : 2 ≤ q)
    (h : l₁ ≠ l₂) (hρ : 0 < ρ) (v : Fin 3) :
    dist (exists_nonzero_twisted_power_sum ρ (image_kernel_factorizations W l q l₁ l₂ v)) (image_kernel_factorizations W l q l₁ l₂ v) ≤ 2 + 2 * (l ^ 2 * Real.log q) / ρ := by
  haveI : NeZero q := ⟨by omega⟩
  have u := (uniform_observable_of_uniform_pair (uniformization_pair_of_ne_1 hq h) v).1
  rw [scaled_pair_sum_comparison W hq, bounded_integral_triple, dist_comm]
  simpa [u.H] using scaled_pair_estimate_1 W l u.1 hρ
theorem interpolant_norm_estimate {K : Type} [Field K] [Infinite K] [CharP K 2] [PerfectRing K 2]
    (W : NormalizedMeasureAction K) (l : ℝ≥0) {q l₁ l₂ : ℕ} (hq : 3 ≤ q) (ho : Odd q) (h : l₁ ≠ l₂)
    (s : OnePoint K) :
    MetricCone.isi_100 (perfect_field_interpolant 2 (integral_block_form K) (image_kernel_factorizations W l q l₁ l₂) s) ^ 2 ≤ 9 / 2 * (l ^ 2 * Real.log q) := by
  haveI : NeZero q := ⟨by omega⟩
  rw [scaled_pair_sum_comparison W (by omega), PrimeSet.cone_norm_eq 2 W.mass]
  exact PrimeSet.scaled_triangle_sq_le W l (by omega) ho (uniformization_pair_of_ne_1 (by omega) h)
theorem twisted_power_sum_factorization {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C} (hA : d.UniformBoxBounds C) (l : ℝ≥0) {q l₁ l₂ ρ : ℕ}
    (hq : 3 ≤ q) (ho : Odd q) (h : l₁ ≠ l₂) (hρ : 0 < ρ) :
    MetricCone.isi_100 (affine_pair_value A.mass (integral_block_form ℚ) (fun v => exists_nonzero_twisted_power_sum ρ (image_kernel_factorizations A.toNormalizedMeasureAction l q l₁ l₂ v)) (0, 1)) ≤
      √(9 / 2 * (l ^ 2 * Real.log q)) + 3 * (2 + 2 * (l ^ 2 * Real.log q) / ρ) := by
  refine (affine_pair_norm_le hA (fun v => by simp only [period_vector_identity]; exact twisted_pair_sum_parity hA ⟨_, depends_on_pair_indices v⟩)
    (fun v => twisted_sum_bounded_filtration ρ _) ⟨2, Nat.prime_two⟩).trans
    ((dist_triangle _ (perfect_field_interpolant 2 (integral_block_form _) (image_kernel_factorizations (A.res ⟨2, Nat.prime_two⟩) l q l₁ l₂) (.some 0)) 0).trans ?_)
  rw [add_comm]
  refine add_le_add ((le_abs_self _).trans (Real.abs_le_sqrt (interpolant_norm_estimate _ l hq ho h _)))
    ((interpolate_dist_and_size_le (A.res ⟨2, Nat.prime_two⟩).mass 2 integral_block_form_injective _ _ _).1.trans
      ((Finset.sum_le_sum fun v _ => (congrArg (dist · _) ((residue_map_twisted_power_sum _ _).trans
        (congrArg (exists_nonzero_twisted_power_sum ρ) (residue_image_kernel_factorizations _ v)))).trans_le (local_factorization_card_bound _ (by omega) h hρ v)).trans_eq ?_))
  simp
  ring
end Ari_102.CompatibleLevelOperators.Ari_102.number_field_zeta_condition
