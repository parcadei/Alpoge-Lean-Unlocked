module

public import P.LieRepresentationOfAdjointGeneration_M73236
public import P.AdSqSubTwoISmulAdEqZero_M74502
public import P.PrimrecCoordinateEqZero_M42804

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition
open MetricCone

theorem exists_odd_nat_near (x : ℝ) : ∃ q : ℕ, Odd q ∧ (0 < x → 3 ≤ q ∧ x ≤ q ∧ (q : ℝ) ≤ x + 3) := by
  refine ⟨2 * ⌈x / 2⌉₊ + 1, odd_two_mul_add_one _, fun hx => ?_⟩
  have h₀ : 1 ≤ ⌈x / 2⌉₊ := Nat.one_le_ceil_iff.2 (by linarith)
  have h₁ := Nat.le_ceil (x / 2)
  have h₂ := Nat.ceil_lt_add_one (by linarith : 0 ≤ x / 2)
  refine ⟨by omega, ?_, ?_⟩ <;> push_cast <;> linarith

theorem exists_reindex_disjoint_dependencies (q : ℕ) (I : Finset prime_measure_index) : ∃ l₁ l₂, l₁ ≠ l₂ ∧ Disjoint I (degree_product_le q l₁ l₂) := by
  refine ⟨I.sup Prod.snd + 1, I.sup Prod.snd + 2, by omega, Finset.disjoint_left.2 fun m hm h => ?_⟩
  have le : m.2 ≤ I.sup Prod.snd := Finset.le_sup (f := Prod.snd) hm
  rcases Finset.mem_insert.1 h with e | e
  · have : m.2 = I.sup Prod.snd + 1 := congrArg Prod.snd e
    omega
  · have : m.2 = I.sup Prod.snd + 2 := congrArg Prod.snd (Finset.mem_singleton.1 e)
    omega

namespace UltrafilterScale
variable {R : UltrafilterScale}
theorem log_modulus_le {q : ℕ → ℕ} (h : ∀ᶠ i in (R.U : Filter ℕ), (q i : ℝ) ≤ R.J i * (2 * R.P₀ i) ^ R.n + 3) :
    ∀ᶠ i in (R.U : Filter ℕ), Real.log (q i) ≤ (11 * R.n + 2) * Real.log (R.J i) := by
  filter_upwards [h, index_tendsto_at_top.eventually_ge_atTop 4] with i h orthogonal_projection_differential_condition
  have complex_sequence_estimate : 1 ≤ R.J i := by linarith
  have P : (2 * R.P₀ i : ℝ) ≤ R.J i ^ 11 := by
    have h₁ : (R.P₀ i : ℝ) < R.J i ^ 10 + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith [mul_pow_le_pow_of_lt orthogonal_projection_differential_condition complex_sequence_estimate (by norm_num : 10 < 11), one_le_pow₀ (n := 10) complex_sequence_estimate]
  have le : (q i : ℝ) ≤ R.J i ^ (11 * R.n + 2) := by
    have h₁ : R.J i * (2 * R.P₀ i) ^ R.n ≤ R.J i ^ (11 * R.n + 1) := by
      rw [pow_succ', pow_mul]; gcongr
    linarith [mul_pow_le_pow_of_lt orthogonal_projection_differential_condition complex_sequence_estimate (by norm_num : 11 * R.n + 1 < 11 * R.n + 2), one_le_pow₀ (n := 11 * R.n + 1) complex_sequence_estimate]
  rcases Nat.eq_zero_or_pos (q i) with e | pos
  · rw [e, Nat.cast_zero, Real.log_zero]
    exact mul_nonneg (by positivity) (Real.log_nonneg complex_sequence_estimate)
  · simpa using Real.log_le_log (by exact_mod_cast pos) le

theorem prime_power_residue_family_condition.exists_reindex_disjoint_dependencies {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → prime_residue_family} {E} (h : R.prime_power_residue_family_condition Z E) :
    ∃ I : ℕ → Finset prime_measure_index, ∀ᶠ p in R.prime_scale_filter, DependsOn (fun ω α => E p α ω) (I p.1 : Set prime_measure_index) := by
  obtain ⟨I, hI⟩ := (h.1.mono fun p hp => hp.1).choice
  refine ⟨fun i => ((R.exists_group_factorization i).subtype Nat.Prime : Finset Nat.Primes).biUnion fun P => I (i, P), ?_⟩
  filter_upwards [hI, tendsto_comap.eventually R.eventually_mem_factorization] with p hp hw
  refine hp.mono fun m hm => ?_
  exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨p.2, Finset.mem_subtype.2 hw, hm⟩)

variable {Z : Fin 2 → prime_residue_family} {z : Fin 2 → ℕ → ℝ}
theorem prime_residue_bounds.alg_of_size_add_1 (int_109 : R.prime_residue_bounds Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) : R.locus_weight_bound (Z 0 + Z 1) (z 0) := by
  have below : R.rooted_direction_relation (Z 1) fun i => 1 * Real.exp (z 0 i) / R.J i := by
    refine IsBigO.trans (IsBigO.of_bound 1 ?_) (int_109.specialization_add_smul 1).rank_preserving_evaluation_bound
    filter_upwards [hz, index_tendsto_at_top.eventually_ge_atTop 1] with i hz complex_sequence_estimate
    have le : Real.exp (z 1 i) ≤ 1 * Real.exp (z 0 i) / R.J i := by
      rw [one_mul, ← Real.exp_log (by linarith : 0 < R.J i), ← Real.exp_sub]
      exact Real.exp_le_exp.2 (by linarith [Real.log_nonneg complex_sequence_estimate])
    rw [Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg measureReal_nonneg, one_mul (IntegralFieldRealization.real _)]
    exact measureReal_mono (fun ω hω => le.trans_lt hω) (measure_ne_top IntegralFieldRealization _)
  exact (filtered_model_exponential_bound int_109 0 (fun _ w => w 1) (fun _ _ _ h => h 1 (by simp)) ⟨1, below⟩).1.specialization_add_smul 0

def filtered_piece_le_homogeneous_image (Z : Fin 2 → prime_residue_family) : Fin 3 → prime_residue_family := ![Z 0, Z 0 + Z 1, Z 1]
theorem prime_residue_bounds.exists_locus_weight_witness (int_109 : R.prime_residue_bounds Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) (v : Fin 3) :
    ∃ y, R.locus_weight_bound (filtered_piece_le_homogeneous_image Z v) y := by
  fin_cases v
  exacts [⟨_, int_109.specialization_add_smul 0⟩, ⟨_, int_109.alg_of_size_add_1 hz⟩, ⟨_, int_109.specialization_add_smul 1⟩]
theorem prime_power_residue_family_condition.filtered_piece_le_homogeneous_image {E} (h : R.prime_power_residue_family_condition Z E) (v : Fin 3) :
    R.prime_power_residue_family_condition (fun _ : Unit => filtered_piece_le_homogeneous_image Z v) fun p _ => ![E p 0, E p 0 + E p 1, E p 1] v := by
  let e (α : Fin 2) : Unit ↪ Fin 2 := ⟨fun _ => α, fun _ _ _ => rfl⟩
  fin_cases v
  · exact h.comp (e 0)
  · have := (h.finite_polynomial_system_estimate (α := 0) (γ := 1) (by decide) (β := fun _ => 1) (χ := fun _ => 1) (finite_family_count_const 1)
      (.of_forall fun _ => one_ne_zero)).comp (e 0)
    have he : ∀ u, e 0 u = 0 := fun _ => rfl
    convert this using 2 <;> ext <;> simp [he, UltrafilterScale.filtered_piece_le_homogeneous_image]
  · exact h.comp (e 1)
end UltrafilterScale

namespace ResidueDerivationData
variable {R : UltrafilterScale} (S : ResidueDerivationData R) {Z : Fin 2 → prime_residue_family} {z : Fin 2 → ℕ → ℝ}
def local_parameter (Z : Fin 2 → prime_residue_family) (v : Fin 3) : S.X := S.K (fun _ : Unit => UltrafilterScale.filtered_piece_le_homogeneous_image Z v) fun p => top R.n 1 p.2
theorem frobenius_lift_of_residue_bounds (int_109 : R.prime_residue_bounds Z z) (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) {E}
    (hE : R.prime_power_residue_family_condition Z E) (v : Fin 3) :
    S.SquareCornerBounds (fun p => S.A.map_105 p.2 (S.rep (S.local_parameter Z v) p.1)) fun p => homogeneous_frobenius_lift (S.ζ p) (E p) v :=
  (compatible_residues_of_limit (S.rep_limit_model _)).mab_100 (S.compatible_valuation_family_of_residues (fun _ => int_109.exists_locus_weight_witness hz v) (hE.filtered_piece_le_homogeneous_image v) _)
end ResidueDerivationData

end Ari_102.number_field_zeta_condition
