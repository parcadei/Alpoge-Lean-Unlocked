module
public import P.PrimePowerMulCircuit_M37994
import P.EventuallyNormSubFderivLeSecondVariabl_M94378
import P.EventuallyNormSubFderivLeSecondVariabl_M36795
import P.EventuallyExistsAlgebraicModel_M85481

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101.ResidueSubspaces
open MetricCone PrimeLocalAnalysis
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W} {γ γ' : ℝ → ℝ≥0}

theorem exists_lipschitz_remainder (h : InseparableResidueComparison p γ) : ∃ lam : ℝ≥0, ∀ μ, γ μ ≤ lam := by
  obtain ⟨lam, homogeneous_pred⟩ := h.1.det_imaginary_part_transform
  refine ⟨lam, fun μ => ?_⟩
  by_cases hμ : μ ∈ ima_100 p
  · exact homogeneous_pred μ ⟨by linarith [hμ.1], hμ.2.trans_le (half_le_self (by positivity))⟩
  · simp [h.2 μ hμ]

theorem finite_approximation_finset_sum {Γ Δ σ : Type} [Fintype Γ] [AddCommGroup Γ] {x : (characteristic_locus → Γ) → W.M.F}
    {Z : characteristic_locus → Δ} {y : W.M.F} {s : Finset σ} {f : σ → Δ → Γ}
    (h : ∀ l ∈ s, finite_group_approximation_condition 0 x Z (f l) y) : finite_group_approximation_condition 0 x Z (fun z => ∑ l ∈ s, f l z) y := by
  classical
  induction s using Finset.induction_on with
  | empty => intro E _ _; simp
  | insert a s ha ih =>
    intro E hE hi
    obtain ⟨hle_121, hi'⟩ := FiniteWeights_9.shift hE hi (f a)
    simp only [Finset.sum_insert ha, ← add_assoc]
    rw [dist_le_zero.1 (ih (fun l hl => h l (Finset.mem_insert_of_mem hl)) _ hle_121 hi'),
      dist_le_zero.1 (h a (Finset.mem_insert_self a s) E hE hi), dist_self]

variable (S : DerivationEmbeddingInvariance D) [W.IsDense] {n i : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
  {Z : σ → characteristic_locus → ZMod (p ^ n)} {j j' : σ → ℕ}

omit [W.IsDense] in
theorem cone_of_inseparable_residue_comparison (hγ : InseparableResidueComparison p γ) (hi : i ≤ n) (E : characteristic_locus → ZMod (p ^ n)) :
    Cone (S.exists_finite_bihomogeneous_relations n E) (S.G γ n i E) := .gen (Or.inl ⟨γ, i, hγ, hi, rfl⟩)
omit [W.IsDense] in
theorem valuation_matrix_mem_cone (E : characteristic_locus → ZMod (p ^ n)) : Cone (S.exists_finite_bihomogeneous_relations n E) (witt_lift_matrix_condition W E) := .gen (Or.inr (Or.inr rfl))

variable (int_109 : siegel_uniformization_1 fun ω l => Z l ω)
include int_109

theorem bilinear_finset_sum {x y : σ → W.M.F} (hx : ∀ l, Cone (S.exists_finite_bihomogeneous_relations n (Z l)) (x l))
    (hy : ∀ l, Cone (S.exists_finite_bihomogeneous_relations n (Z l)) (y l)) :
    matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum Finset.univ x) (prime_power_fiber_scaling_finset_sum Finset.univ y) = ∑ l, matrix_family_bilinear_form (x l) (y l) := by
  obtain ⟨K, hK, mem, -, ske_100⟩ := S.exists_additive_pairing_cone_2 int_109
  rw [hK.exists_compatible_parameter_fibers (fun l _ => mem l _ (hx l)) fun l _ => mem l _ (hy l)]
  exact Finset.sum_congr rfl fun l _ =>
    Finset.sum_eq_single l (fun k _ hk => ske_100 l k _ _ (Ne.symm hk) (hx l) (hy k)) (by simp)

theorem prime_profile_pairing_sum_1 (hγ : InseparableResidueComparison p γ) (hγ' : InseparableResidueComparison p γ') (hj : ∀ l, j l ≤ n) (hj' : ∀ l, j' l ≤ n) :
    matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum Finset.univ fun l => S.G γ n (j l) (Z l))
             (prime_power_fiber_scaling_finset_sum Finset.univ fun l => S.G γ' n (j' l) (Z l)) =
      pri_101 p γ γ' * ∑ l, ((min (j l) (j' l) : ℕ) : ℝ) := by
  rw [bilinear_finset_sum S int_109 (fun l => cone_of_inseparable_residue_comparison S hγ (hj l) _) (fun l => cone_of_inseparable_residue_comparison S hγ' (hj' l) _),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by
    rw [S.gram γ γ' n _ _ _ hγ hγ' (hj l) (hj' l) ((joint_iff_marginals_and_independence.1 int_109).1 l), mul_comm]

theorem profile_sum_value (hγ : InseparableResidueComparison p γ) (hj : ∀ l, j l ≤ n) :
    matrix_family_bilinear_form (witt_lift_matrix_condition W fun ω l => Z l ω) (prime_power_fiber_scaling_finset_sum Finset.univ fun l => S.G γ n (j l) (Z l)) =
      prime_profile_value p γ * ∑ l, (j l : ℝ) := by
  rw [valuation_condition_joint_eq_sum int_109 Finset.univ (by simp [funext_iff]),
    bilinear_finset_sum S int_109 (fun l => valuation_matrix_mem_cone S _) (fun l => cone_of_inseparable_residue_comparison S hγ (hj l) _), Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by
    rw [S.pairing_eq_index_mul hγ (hj l) ((joint_iff_marginals_and_independence.1 int_109).1 l), mul_comm]

theorem character_sum_parameter_bound (hγ : InseparableResidueComparison p γ) (hj : ∀ l, j l ≤ n) :
    mem_polar_cone_1 (prime_power_fiber_scaling_finset_sum Finset.univ fun l => S.G γ n (j l) (Z l)) ∧
      bou_100 (fun ω l => Z l ω) (prime_power_fiber_scaling_finset_sum Finset.univ fun l => S.G γ n (j l) (Z l)) := by
  obtain ⟨K, hK, mem, hN, -⟩ := S.exists_additive_pairing_cone_2 int_109
  exact hN _ (hK.finset_sum_mem_cone fun l _ => mem l _ (cone_of_inseparable_residue_comparison S hγ (hj l) _))

theorem character_sum_reindex (hγ : InseparableResidueComparison p γ) (hj : ∀ l, j l ≤ n) {τ : Type} [Fintype τ] (e : τ ↪ σ)
    (h0 : ∀ l ∉ Set.range e, j l = 0) : (prime_power_fiber_scaling_finset_sum Finset.univ fun l => S.G γ n (j l) (Z l)) =
      prime_power_fiber_scaling_finset_sum Finset.univ fun k => S.G γ n (j (e k)) (Z (e k)) := by
  obtain ⟨K, hK, mem, -, -⟩ := S.exists_additive_pairing_cone_2 int_109
  exact hK.sum_character_equiv e (fun l => mem l _ (cone_of_inseparable_residue_comparison S hγ (hj l) _)) fun l hl => by
    rw [h0 l hl, S.residue_sum_zero_index hγ ((joint_iff_marginals_and_independence.1 int_109).1 l)]

theorem character_sum_approximation (hγ : InseparableResidueComparison p γ) (hj : ∀ l, j l ≤ n) (hi : i ≤ n) (l : σ) {c : ZMod (p ^ n)}
    (hc : (p : ZMod (p ^ n)) ^ (i - j l) ∣ c) : finite_group_approximation_condition 0 (S.G γ n i) (fun ω l => Z l ω)
      (fun z => c * z l) (prime_power_fiber_scaling_finset_sum Finset.univ fun k => S.G γ n (j k) (Z k)) := by
  obtain ⟨χ, rfl⟩ := hc
  have hu := (joint_iff_marginals_and_independence.1 int_109).1
  obtain ⟨K, hK, mem, hN, -⟩ := S.exists_additive_pairing_cone_2 int_109
  have hs := fun k => mem k _ (cone_of_inseparable_residue_comparison S hγ (hj k) _)
  have of : observable_relation (Z l) fun ω l => Z l ω := fun _ _ h => congrFun h l
  rw [← Finset.insert_erase (Finset.mem_univ l),
    uniformized_polar_family_bound hK (Finset.notMem_erase l _) fun k _ => hs k]
  refine finite_group_approximation_condition.box (S.equivariant_filtration_of_le hγ hi) (((S.equivariant_filtration_of_le hγ (hj l)).eqv.exists_base_coordinates_of_galois_stable_line (hu l)).mono of)
    (hN _ (hK.finset_sum_mem_cone fun k _ => hs k)).2 fun E hE hi' => ?_
  dsimp only
  rw [S.prime_power_mul_circuit hγ hi (hj l) (by omega : i ≤ j l + (i - j l)) χ E (Z l)
    (uniform_pair_iff.2 ⟨hE, hu l, hi'.mono (FiniteWeights_9.random_variable_relation_refl E) of⟩), dist_self]

theorem profile_pairing_le (hγ : InseparableResidueComparison p γ) (hj : ∀ l, j l ≤ n) (hi : i ≤ n) {c : σ → ZMod (p ^ n)}
    (hc : ∀ l, (p : ZMod (p ^ n)) ^ (i - j l) ∣ c l) (hA : siegel_uniformization_1 fun ω => ∑ l, c l * Z l ω) :
    i * pri_101 p γ γ ≤ matrix_family_bilinear_form (S.G γ n i fun ω => ∑ l, c l * Z l ω)
      (prime_power_fiber_scaling_finset_sum Finset.univ fun l => S.G γ n (j l) (Z l)) := by
  obtain ⟨lam, homogeneous_pred⟩ := exists_lipschitz_remainder hγ
  have h := equivariant_filtration_local_estimate (S.equivariant_filtration_of_le hγ hi) (S.le_smul_of_weight_le hγ homogeneous_pred hi) int_109.1
    (f := fun z => ∑ l, c l * z l) hA (character_sum_parameter_bound S int_109 hγ hj).2
    (finite_approximation_finset_sum fun l _ => character_sum_approximation S int_109 hγ hj hi l (hc l))
  have sq := S.gram γ γ n i i _ hγ hγ hi hi hA
  rw [min_self, pairing_self_eq_norm_sq] at sq
  rw [zero_mul, sub_zero] at h
  rw [← sq]
  exact h

end Ari_102.Pri_101.ResidueSubspaces
