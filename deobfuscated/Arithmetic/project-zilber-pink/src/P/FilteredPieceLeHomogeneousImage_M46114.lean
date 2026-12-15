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
  by_cases hx : 0 < x
  · have h1 : 0 < ⌈x / 2⌉₊ := Nat.ceil_pos.2 (by positivity)
    have h2 := Nat.le_ceil (x / 2)
    have h3 := Nat.ceil_lt_add_one (by positivity : 0 ≤ x / 2)
    refine ⟨2 * ⌈x / 2⌉₊ + 1, odd_two_mul_add_one _, fun _ => ⟨by omega, ?_, ?_⟩⟩ <;> push_cast <;> linarith
  · exact ⟨1, odd_one, fun h => absurd h hx⟩

theorem exists_reindex_disjoint_dependencies (q : ℕ) (I : Finset prime_measure_index) : ∃ l₁ l₂, l₁ ≠ l₂ ∧ Disjoint I (degree_product_le q l₁ l₂) := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ a ∈ I, (a : ℕ × ℕ).2 < M :=
    ⟨I.sup (fun a => (a : ℕ × ℕ).2) + 1, fun a ha =>
      Nat.lt_succ_of_le (Finset.le_sup (f := fun a => (a : ℕ × ℕ).2) ha)⟩
  refine ⟨M, M + 1, by omega, ?_⟩
  simp only [degree_product_le, Finset.disjoint_insert_right, Finset.disjoint_singleton_right]
  exact ⟨fun h => absurd (hM _ h) (by simp [PrimeLocalAnalysis.sum_sq_norm_inner_matrix_mul_vec_eq]),
    fun h => absurd (hM _ h) (by simp [PrimeLocalAnalysis.sum_sq_norm_inner_matrix_mul_vec_eq])⟩

namespace UltrafilterScale
variable {R : UltrafilterScale}
theorem log_modulus_le {q : ℕ → ℕ} (h : ∀ᶠ i in (R.U : Filter ℕ), (q i : ℝ) ≤ R.J i * (2 * R.P₀ i) ^ R.n + 3) :
    ∀ᶠ i in (R.U : Filter ℕ), Real.log (q i) ≤ (11 * R.n + 2) * Real.log (R.J i) := by
  filter_upwards [h, index_tendsto_at_top.eventually_ge_atTop 4] with i hq blo_104
  have ht : 1 ≤ R.J i ^ 10 := one_le_pow₀ (by linarith)
  have hc : (R.P₀ i : ℝ) < R.J i ^ 10 + 1 := Nat.ceil_lt_add_one (pow_nonneg (by linarith) _)
  have hP : (2 * R.P₀ i : ℝ) ≤ R.J i ^ 11 := by
    rw [show R.J i ^ 11 = R.J i * R.J i ^ 10 by ring]
    nlinarith
  have hA : 1 ≤ R.J i ^ (11 * R.n + 1) := one_le_pow₀ (by linarith)
  have hq' : (q i : ℝ) ≤ R.J i ^ (11 * R.n + 2) := by
    have := pow_le_pow_left₀ (by positivity) hP R.n
    rw [← pow_mul] at this
    rw [pow_succ, pow_succ] at *
    nlinarith
  rcases (q i).eq_zero_or_pos with h0 | h0
  · simp only [h0, Nat.cast_zero, Real.log_zero]
    exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
  · calc Real.log (q i) ≤ Real.log (R.J i ^ (11 * R.n + 2)) := Real.log_le_log (by exact_mod_cast h0) hq'
      _ = _ := by rw [Real.log_pow]; push_cast; ring

theorem prime_power_residue_family_condition.exists_reindex_disjoint_dependencies {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → prime_residue_family} {E} (h : R.prime_power_residue_family_condition Z E) :
    ∃ I : ℕ → Finset prime_measure_index, ∀ᶠ p in R.prime_scale_filter, DependsOn (fun ω α => E p α ω) (I p.1 : Set prime_measure_index) := by
  classical
  let I₀ : ℕ × Nat.Primes → Finset prime_measure_index := fun p =>
    if hp : Loc (fun ω α => E p α ω) then hp.choose else ∅
  refine ⟨fun i => (R.exists_group_factorization i).biUnion fun P => if hP : P.Prime then I₀ (i, ⟨P, hP⟩) else ∅, ?_⟩
  filter_upwards [h.1, tendsto_comap.eventually R.eventually_mem_factorization] with p hp hw
  have hl : Loc (fun ω α => E p α ω) := hp.1
  refine (hl.choose_spec).mono ?_
  intro a ha
  refine Finset.mem_biUnion.2 ⟨p.2, hw, ?_⟩
  simp only [show (p.2 : ℕ).Prime from p.2.2, ↓reduceDIte]
  change a ∈ I₀ p
  simpa only [I₀, hl, ↓reduceDIte, Finset.mem_coe] using ha

variable {Z : Fin 2 → prime_residue_family} {z : Fin 2 → ℕ → ℝ}
theorem prime_residue_bounds.alg_of_size_add_1 (int_109 : R.prime_residue_bounds Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) : R.locus_weight_bound (Z 0 + Z 1) (z 0) := by
  have hb : R.rooted_direction_relation (Z 1) fun i => 1 * Real.exp (z 0 i) / R.J i := by
    refine admissible_error_sequence.mono' (int_109.specialization_add_smul 1).rank_preserving_evaluation_bound (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    filter_upwards [hz, index_tendsto_at_top.eventually_ge_atTop 1] with i hi blo_104
    refine measureReal_mono (fun ω (hω : _ < _) => show _ < _ from lt_of_le_of_lt ?_ hω)
    have hl : 0 ≤ Real.log (R.J i) := Real.log_nonneg blo_104
    rw [one_mul, le_div_iff₀ (by linarith), ← Real.exp_log (by linarith : 0 < R.J i), ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have := (filtered_model_exponential_bound int_109 0 (fun _ v => v 1) (fun _ x y hxy => hxy 1 (by simp)) ⟨1, hb⟩).1.specialization_add_smul 0
  simp only [Function.update_self] at this
  exact this

def filtered_piece_le_homogeneous_image (Z : Fin 2 → prime_residue_family) : Fin 3 → prime_residue_family := ![Z 0, Z 0 + Z 1, Z 1]
theorem prime_residue_bounds.exists_locus_weight_witness (int_109 : R.prime_residue_bounds Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) (v : Fin 3) :
    ∃ y, R.locus_weight_bound (filtered_piece_le_homogeneous_image Z v) y := by
  fin_cases v
  exacts [⟨_, int_109.specialization_add_smul 0⟩, ⟨_, int_109.alg_of_size_add_1 hz⟩, ⟨_, int_109.specialization_add_smul 1⟩]
theorem prime_power_residue_family_condition.filtered_piece_le_homogeneous_image {E} (h : R.prime_power_residue_family_condition Z E) (v : Fin 3) :
    R.prime_power_residue_family_condition (fun _ : Unit => filtered_piece_le_homogeneous_image Z v) fun p _ => ![E p 0, E p 0 + E p 1, E p 1] v := by
  let L : ∀ m : ℕ, (Fin 2 → ZMod m) →+ (Unit → ZMod m) := fun m =>
    AddMonoidHom.mk' (fun x _ => ![x 0, x 0 + x 1, x 1] v) fun x y => by
      funext; fin_cases v <;> simp [add_add_add_comm]
  have hL : ∀ m, Function.Surjective (L m) := fun m y => by
    fin_cases v
    exacts [⟨![y (), 0], by funext; simp [L]⟩, ⟨![y (), 0], by funext; simp [L]⟩, ⟨![0, y ()], by funext; simp [L]⟩]
  refine ⟨h.1.mono fun p hp => ?_, (isBigO_of_le _ fun p => ?_).trans h.2⟩
  · convert hp.comp (PrimeLocalAnalysis.prime_condition_of_surjective (L _) (hL _)) using 1
    funext ω u; fin_cases v <;> rfl
  · unfold PrimeLocalAnalysis.thi_100
    rw [Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg measureReal_nonneg]
    refine measureReal_mono fun ω hω => ?_
    by_contra hc
    simp only [Set.mem_ofPred_eq, not_exists, not_not] at hc
    obtain ⟨_, hu⟩ := hω
    apply hu
    fin_cases v <;> simp [UltrafilterScale.filtered_piece_le_homogeneous_image, hc]
end UltrafilterScale

namespace ResidueDerivationData
variable {R : UltrafilterScale} (S : ResidueDerivationData R) {Z : Fin 2 → prime_residue_family} {z : Fin 2 → ℕ → ℝ}
def local_parameter (Z : Fin 2 → prime_residue_family) (v : Fin 3) : S.X := S.K (fun _ : Unit => UltrafilterScale.filtered_piece_le_homogeneous_image Z v) fun p => top R.n 1 p.2
theorem frobenius_lift_of_residue_bounds (int_109 : R.prime_residue_bounds Z z) (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) {E}
    (hE : R.prime_power_residue_family_condition Z E) (v : Fin 3) :
    S.SquareCornerBounds (fun p => S.A.map_105 p.2 (S.rep (S.local_parameter Z v) p.1)) fun p => homogeneous_frobenius_lift (S.ζ p) (E p) v :=
  CompatibleValuationFamily.mab_100 (compatible_residues_of_limit (S.rep_limit_model _)) (S.compatible_valuation_family_of_residues (fun _ => int_109.exists_locus_weight_witness hz v) (hE.filtered_piece_le_homogeneous_image v) _)
end ResidueDerivationData

end Ari_102.number_field_zeta_condition
