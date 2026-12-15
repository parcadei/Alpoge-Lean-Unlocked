import P.FiniteResidueCriterion_M14673
import P.UniformizationCoord_M98738
import P.FiniteSumRealBound_M53846

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds_1.meromorphic_valuation_condition_2

open Ari_102 Ari_102.number_field_zeta_condition MetricCone

def residue_subset_condition : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : PrimeCutoffData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → residue_measure) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ),
    prime_cutoff_bound S Z a y e p m → prime_cutoff_bound S Z a y.exists_maximal_ideal_of_valuation e p m

theorem residue_finset_card_bound : residue_subset_condition := by
  intro A d n S σ _ _ Z a y e p m h
  obtain ⟨B, hB, hq⟩ := finite_residue_field_criterion S Z _ y e p m h
  refine ⟨B, hB, fun P hP h_loc_24806 E hE => ?_⟩
  have hc : (S.exists_nonsingular_derivative_matrix P E a).exists_maximal_ideal_of_valuation = S.exists_nonsingular_derivative_matrix P E a := by
    simp [Mri_100.exists_maximal_ideal_of_valuation, (S.local_bound P hP).mean E a hE.1]
  simpa only [hc] using hq P hP h_loc_24806 E hE

def prime_cutoff_bound_of_zero_off_range : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : PrimeCutoffData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      {τ : Type} [Fintype τ] [DecidableEq τ] (i : τ ↪ σ) (Z : σ → residue_measure) (a : σ × Fin n → ℝ≥0)
      (y : A.M.F) (e p m : ℝ),
    prime_cutoff_bound S (Z ∘ i) (fun x => a (i x.1, x.2)) y e p m →
        (∀ x, x.1 ∉ Set.range i → a x = 0) → prime_cutoff_bound S Z a y e p m

theorem residue_index_estimate : prime_cutoff_bound_of_zero_off_range := by
  intro A d n S σ _ _ τ _ _ i Z a y e p m ⟨B, hB, hq⟩ ha
  refine ⟨B, hB, fun P hP h_loc_24806 E hE => ?_⟩
  dsimp only
  rw [(S.local_bound P hP).sub E i a hE.1 ha]
  exact hq P hP h_loc_24806 (E ∘ i) (finite_residue_measure_bound_1 _ Z E p hE i)

def modular_set_condition : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : PrimeCutoffData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → residue_measure) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) (ξ : ℝ≥0),
    prime_cutoff_bound S Z a y e p m → prime_cutoff_bound S Z (ξ • a) (ξ • y) (ξ * e) p m

theorem residue_coordinate_estimate : modular_set_condition := by
  intro A d n S σ _ _ Z a y e p m ξ ⟨B, hB, hq⟩
  refine ⟨B, hB, fun P hP h_loc_24806 E hE => ?_⟩
  dsimp only
  rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2, (S.local_bound P hP).smul E ξ a hE.1, MetricCone.dist_smul_smul]
  exact mul_le_mul_of_nonneg_left (hq P hP h_loc_24806 E hE) ξ.coe_nonneg

def modular_partition_condition : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : PrimeCutoffData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → residue_measure) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ),
    prime_cutoff_bound S Z a y e p m →
        period_derivation_condition S Z (fun P E => S.weight_eq P E a) y (e + S.prime_scale * ∑ x, (a x : ℝ)) p m

theorem finite_residue_family_bound : modular_partition_condition := by
  intro A d n S σ _ _ Z a y e p m ⟨B, hB, hq⟩
  refine ⟨B, hB, fun P hP h_loc_24806 E hE => ?_⟩
  calc dist (A.map_105 P y) (S.weight_eq P E a)
      ≤ dist (A.map_105 P y) (S.exists_nonsingular_derivative_matrix P E a) + dist (S.exists_nonsingular_derivative_matrix P E a) (S.weight_eq P E a) := dist_triangle
          _ _ _
    _ ≤ e + S.prime_scale * ∑ x, (a x : ℝ) := add_le_add (hq P hP h_loc_24806 E hE)
        ((dist_comm _ _).le.trans (S.local_bound_1 P hP E a hE.1))

def modular_sum_bound : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : PrimeCutoffData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → residue_measure) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) (α γ : σ) (β χ : ℤ) (T :
          ℝ),
    α ≠ γ → β ≠ 0 → |(β : ℝ)| ≤ Real.exp T →
        (∀ l, norm_kronecker_eq_mul (fun j => a (α, j)) l ≤ norm_kronecker_eq_mul (fun j => a (γ, j)) l) →
    (prime_cutoff_bound S Z a y e p m → prime_cutoff_bound S (residue_pair_transform Z α γ β χ) a y e p (m + 2 *
        T)) ∧
      (prime_cutoff_bound S (residue_pair_transform Z α γ β χ) a y e p m → prime_cutoff_bound S Z a y e p (m + 2 *
          T))

theorem residue_exponential_sum_bound : modular_sum_bound := by
  intro A d n S σ _ _ Z a y e p m α γ β χ T eva_108 hβ hT h_loc_9611
  have hunit := residue_exponential_estimate S β T hβ (by simpa [Int.cast_abs] using hT)
  refine ⟨fun h => prime_index_criterion S _ _ _ _ (prime_cutoff_condition_holds S _ _ _ _ h hunit) le_rfl ?_,
    fun h => prime_index_criterion S _ _ _ _ (prime_cutoff_condition_holds S _ _ _ _ h hunit) le_rfl ?_⟩
  · rintro P hP ⟨h, -, hu⟩ E' hle_121
    obtain ⟨E, hE, rfl⟩ := residue_measure_criterion _ Z E' p α γ β χ eva_108 hu hle_121
    dsimp only
    rw [(S.local_bound P hP).finite_polynomial_system_estimate E a α γ _ _ eva_108 hu hE.1 h_loc_9611]
    exact h E hE
  · rintro P hP ⟨h, -, hu⟩ E hE
    dsimp only
    rw [← (S.local_bound P hP).finite_polynomial_system_estimate E a α γ _ _ eva_108 hu hE.1 h_loc_9611]
    exact h _ (finite_residue_principle _ Z E p α γ β χ hE eva_108 hu)

def residue_set_cardinality_bound : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : PrimeCutoffData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → residue_measure) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) (β : σ → ℤ) (T : ℝ),
    prime_cutoff_bound S Z a y e p m → ∏ α, β α ≠ 0 → |((∏ α, β α : ℤ) : ℝ)| ≤ Real.exp T →
    prime_cutoff_bound S (fun α ω => β α * Z α ω) a y e p (m + 2 * T)

theorem residue_exponential_tail_bound : residue_set_cardinality_bound := by
  intro A d n S σ _ _ Z a y e p m β T h hβ hT
  have hunit := residue_exponential_estimate S (∏ α, β α) T hβ (by simpa [Int.cast_abs] using hT)
  refine prime_index_criterion S _ _ _ _ (prime_cutoff_condition_holds S _ _ _ _ h hunit) le_rfl ?_
  rintro P hP ⟨h, -, hu⟩ E' hle_121
  have hu' (α : σ) : IsUnit ((β α : ℤ) : ZMod ((P : ℕ) ^ n)) :=
    isUnit_of_dvd_unit (map_dvd (Int.castRingHom _) (Finset.dvd_prod_of_mem β
      (Finset.mem_univ α))) hu
  let u (α : σ) : (ZMod ((P : ℕ) ^ n))ˣ := (hu' α).unit
  let Φ : (σ → ZMod ((P : ℕ) ^ n)) →+ (σ → ZMod ((P : ℕ) ^ n)) :=
    { toFun := fun v α => ((u α)⁻¹ : (ZMod ((P : ℕ) ^ n))ˣ) * v α
      map_zero' := funext fun _ => mul_zero _
      map_add' := fun v w => by funext α; simp [mul_add] }
  have hE := residue_mass_condition_holds _ (fun α ω => β α * Z α ω) E' p Z Φ hle_121
    (fun w => ⟨fun α => u α * w α, funext fun α => (u α).inv_mul_cancel_left (w α)⟩)
    (fun ω => funext fun α => by
      simp only [Φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Int.cast_mul]
      rw [← (hu' α).unit_spec]
      exact (u α).inv_mul_cancel_left _)
  have h_loc_5482 : (fun α ω => (u α : ZMod ((P : ℕ) ^ n)) * Φ (fun α' => E' α' ω) α) = E' :=
    funext fun α => funext fun ω => (u α).mul_inv_cancel_left (E' α ω)
  dsimp only
  rw [← h_loc_5482, S.local_estimate P hP _ a u hE.1]
  exact h _ hE

end ExplicitBounds_1.meromorphic_valuation_condition_2
