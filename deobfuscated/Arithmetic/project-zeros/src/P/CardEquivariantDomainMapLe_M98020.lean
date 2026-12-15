module

public import P.UltrascaleParameterBounds_M71440
public import P.ResidueDerivationData_M92805
public import P.UltrascalePowerBounds_M06661
public import P.GaloisFieldMeasure_M55327
public import P.NumberFieldApproximationData_M04769
public import P.ResidueMeasureOfGalois_M86618
public import P.TransformEqIffRestrictionEq_M82399
import P.SiegelUniformizationFstOfProd_M67785
import P.MatrixFamilyPairingComm_M10674
import P.SumCharacterEqJointCondition_M70864
import P.BoxConeOfObservable_M48550
import P.CharacteristicFamilyPostcomp_M47067
import P.FinsetSumMemCone_M52545
import P.PrimePowerLiftConditionReindex_M74183
import P.ExistsUniformTraceBound_M17797
import P.BoundedParameterSetOfLoc_M68071

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities.SignedPairingCounts

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1 ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.SignedPairingIdentities ExtendedRiemannHypothesis_1.PrimeMeasureTheory

open Classical

variable {w : com_125.FlatUltrafilterModel}

def equivariant_residue_weight {G : Type} {κ r : ℕ} (𝓔 : Finset (NormalizedWeightCoordinates κ r → ℤ)) (N : ℕ) (γ : G → EquivariantDomainMap 𝓔 N) : residue_family G κ r → ℤ :=
  fun α => domain_weight_vector 𝓔 N (γ α.1.1) (α.1.2, α.2)

theorem card_equivariant_domain_map_le {κ r : ℕ} (𝓔 : Finset (NormalizedWeightCoordinates κ r → ℤ)) (N : ℕ) [NeZero N] (b : ℕ)
    (hinj : Function.Injective (domain_weight_vector 𝓔 N)) (hb : ∀ x α, |domain_weight_vector 𝓔 N x α| ≤ (b : ℤ)) :
    Fintype.card (EquivariantDomainMap 𝓔 N) ≤ (2 * b + 1) ^ Fintype.card (NormalizedWeightCoordinates κ r) := by
  have hsub : Finset.univ.image (domain_weight_vector 𝓔 N) ⊆
      Fintype.piFinset fun _ : NormalizedWeightCoordinates κ r => Finset.Icc (-(b : ℤ)) b := by
    intro y hy
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hy
    exact Fintype.mem_piFinset.2 fun α => Finset.mem_Icc.2 (abs_le.1 (hb x α))
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Fintype.card_piFinset, Finset.card_univ] at h1
  refine h1.trans (le_of_eq ?_)
  rw [Finset.prod_const, Finset.card_univ, Int.card_Icc]
  congr 1
  omega

theorem loc_comp {Γ Δ : Type} {X : characteristic_locus → Γ} (hX : Loc X) (f : Γ → Δ) : Loc (f ∘ X) := by
  obtain ⟨I, hI⟩ := hX
  exact ⟨I, fun x y h => by simp only [Function.comp_apply, hI h]⟩

theorem bounded_parameter_of_local_composition {Γ Δ : Type} {X : characteristic_locus → Γ} (hX : Loc X) (f : Γ → Δ) :
    bou_100 X (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (f ∘ X)) := by
  intro g hg
  refine bounded_parameter_set_of_loc (loc_comp hX f) g ?_
  change f ∘ X ∘ g.1.symm = f ∘ X
  exact congrArg (f ∘ ·) hg

theorem valuation_comp_mem_parameter_fiber {Γ Δ : Type} [Fintype Γ] {X : characteristic_locus → Γ} (hX : Loc X) (f : Γ → Δ) :
    witt_lift_matrix_condition w.A.toNormalizedMeasureAction (f ∘ X) ∈ parameter_fiber_set w.A X := by
  refine ⟨bounded_parameter_of_local_composition hX f, ?_⟩
  have e : witt_lift_matrix_condition w.A.toNormalizedMeasureAction (f ∘ X) = witt_lift_matrix_condition w.A.toNormalizedMeasureAction (Set.rangeFactorization f ∘ X) :=
    valuation_matrix_eq_of_same_fibers (fun _ _ h => congrArg Subtype.val h) (fun _ _ h => Subtype.ext h)
  rw [e]
  exact projection_coloring_eq_zero_2 _ (loc_comp hX _)

theorem fold_box_mem_fiber {Γ ι : Type} (Z : characteristic_locus → Γ) (l : List ι) (u : ι → w.A.M.F)
    (hu : ∀ i, u i ∈ parameter_fiber_set w.A Z) : (l.map u).foldr (· ⊞₂ ·) 0 ∈ parameter_fiber_set w.A Z := by
  induction l with
  | nil => exact (box_cone_of_observable w.A Z).zero
  | cons i l ih => exact (box_cone_of_observable w.A Z).box _ (hu i) _ ih

theorem parameter_fiber_sum_identity {κ ι : Type} [Fintype κ] {Γ : κ → Type} {Z : ∀ k, characteristic_locus → Γ k} (int_109 : joint_observable_condition Z)
    (l : List ι) (u : κ → ι → w.A.M.F) (hu : ∀ k i, u k i ∈ parameter_fiber_set w.A (Z k)) :
    prime_power_fiber_scaling_finset_sum Finset.univ (fun k => (l.map (u k)).foldr (· ⊞₂ ·) 0) =
      (l.map fun i => prime_power_fiber_scaling_finset_sum Finset.univ fun k => u k i).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil =>
    show (Finset.univ.toList.map fun _ : κ => (0 : w.A.M.F)).foldr (· ⊞₂ ·) 0 = 0
    induction (Finset.univ : Finset κ).toList with
    | nil => rfl
    | cons k l ih =>
      show (0 : w.A.M.F) ⊞₂ (l.map fun _ : κ => (0 : w.A.M.F)).foldr (· ⊞₂ ·) 0 = 0
      rw [ih, MetricCone.box_zero_eq_top]
  | cons i l ih =>
    show prime_power_fiber_scaling_finset_sum Finset.univ (fun k => u k i ⊞₂ (l.map (u k)).foldr (· ⊞₂ ·) 0) =
      prime_power_fiber_scaling_finset_sum Finset.univ (fun k => u k i) ⊞₂ (l.map fun i => prime_power_fiber_scaling_finset_sum Finset.univ fun k => u k i).foldr (· ⊞₂ ·) 0
    rw [← ih]
    exact ((dist_character_sum_le_1 w.A int_109 (fun k => hu k i)
      fun k => fold_box_mem_fiber (Z k) l (u k) fun j => hu k j).2).symm

theorem marked_fiber_square_bounds {G : Type} [Fintype G] [DecidableEq G] {κ r : ℕ} (𝓔 : Finset (NormalizedWeightCoordinates κ r → ℤ)) (N : ℕ)
    [NeZero N] (hinj : Function.Injective (domain_weight_vector 𝓔 N)) (v : marked_geometric_fiber) (ρ : ℝ≥0) :
    SquareCornerBounds (complex_period_condition.invariant_fiber_family (w := w) r v ρ (equivariant_residue_weight (G := G) 𝓔 N))
      (Inv_100.wei_100 fun _ : G => FiniteIndexData.square_corner_bounds_map ρ id (invariant_family_of_fiber (w := w) r v (domain_weight_vector 𝓔 N))) 0 := by
  intro X hX
  refine (dist_eq_zero.2 ?_).le
  obtain ⟨h_loc_9987, hI⟩ := (joint_iff_marginals_and_independence (E := fun g o => X o g)).1 hX
  have hL : ∀ g, Loc (fun o => X o g) := fun g => (h_loc_9987 g).1
  have height_bihomogeneous_le : ∀ i, witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => restrict_initial_coordinates v i (equivariant_residue_weight (G := G) 𝓔 N (X o))) =
      prime_power_fiber_scaling_finset_sum Finset.univ fun g => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_initial_coordinates v i (domain_weight_vector 𝓔 N (X o g)) := by
    intro i
    refine Eq.trans ?_
      (sum_character_eq_joint_condition w.A (characteristic_family_postcomp hI fun _ x => restrict_initial_coordinates v i (domain_weight_vector 𝓔 N x)) fun g => loc_comp (hL g) _).symm
    refine valuation_matrix_eq_of_same_fibers ?_ ?_
    · intro o o' e
      funext p
      exact congrFun (congrFun e p.1.1) (p.1.2, p.2)
    · intro o o' e
      funext g p
      exact congrFun e ((g, p.1), p.2)
  have h_loc_4946 : witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => equivariant_residue_weight (G := G) 𝓔 N (X o)) =
      prime_power_fiber_scaling_finset_sum Finset.univ fun g => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => id (X o g) := by
    have e : witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => equivariant_residue_weight (G := G) 𝓔 N (X o)) = witt_lift_matrix_condition w.A.toNormalizedMeasureAction X := by
      refine valuation_matrix_eq_of_same_fibers ?_ ?_
      · intro o o' e
        exact congrArg (equivariant_residue_weight (G := G) 𝓔 N) e
      · intro o o' e
        funext g
        apply hinj
        funext p
        exact congrFun e ((g, p.1), p.2)
    rw [e]
    exact (sum_character_eq_joint_condition w.A hI hL).symm
  have hmem : ∀ g i, (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_initial_coordinates v i (domain_weight_vector 𝓔 N (X o g))) ∈
      parameter_fiber_set w.A (fun o => X o g) := fun g i => valuation_comp_mem_parameter_fiber (hL g) (fun x => restrict_initial_coordinates v i (domain_weight_vector 𝓔 N x))
  have hA : ∀ g, (prime_power_fiber_scaling_finset_sum (Finset.range r) fun i => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_initial_coordinates v i (domain_weight_vector 𝓔 N (X o g))) ∈
      parameter_fiber_set w.A (fun o => X o g) := fun g => fold_box_mem_fiber _ _ _ fun i => hmem g i
  have hB : ∀ g, (ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => id (X o g)) ∈ parameter_fiber_set w.A (fun o => X o g) :=
    fun g => (box_cone_of_observable w.A _).smul ρ _ (valuation_comp_mem_parameter_fiber (hL g) id)
  have e1 : (prime_power_fiber_scaling_finset_sum (Finset.range r) fun i => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_initial_coordinates v i (equivariant_residue_weight (G := G) 𝓔 N (X o))) =
      prime_power_fiber_scaling_finset_sum Finset.univ fun g => prime_power_fiber_scaling_finset_sum (Finset.range r) fun i =>
        witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_initial_coordinates v i (domain_weight_vector 𝓔 N (X o g)) := by
    rw [show (fun i => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_initial_coordinates v i (equivariant_residue_weight (G := G) 𝓔 N (X o))) =
      fun i => prime_power_fiber_scaling_finset_sum Finset.univ fun g => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_initial_coordinates v i (domain_weight_vector 𝓔 N (X o g)) from funext height_bihomogeneous_le]
    exact (parameter_fiber_sum_identity hI (Finset.range r).toList
      (fun g i => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_initial_coordinates v i (domain_weight_vector 𝓔 N (X o g))) hmem).symm
  have e2 : ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => equivariant_residue_weight (G := G) 𝓔 N (X o)) =
      prime_power_fiber_scaling_finset_sum Finset.univ fun g => ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => id (X o g) := by
    rw [h_loc_4946, com_125.smul_finset_sum_character]
  show (prime_power_fiber_scaling_finset_sum (Finset.range r) fun i => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_initial_coordinates v i (equivariant_residue_weight (G := G) 𝓔 N (X o))) ⊞₂
      ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => equivariant_residue_weight (G := G) 𝓔 N (X o)) =
    prime_power_fiber_scaling_finset_sum Finset.univ fun g => (prime_power_fiber_scaling_finset_sum (Finset.range r) fun i =>
      witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_initial_coordinates v i (domain_weight_vector 𝓔 N (X o g))) ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => id (X o g)
  rw [e1, e2]
  exact (dist_character_sum_le_1 w.A hI hA hB).2

theorem injective_weight_vector_bound {sc : RationalUltrascale} (aev_102 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) (v : marked_geometric_fiber) {G : Type} [Fintype G] [DecidableEq G]
    {κ r : ℕ} (𝓔 : Finset (NormalizedWeightCoordinates κ r → ℤ)) (N : ℕ) [NeZero N] (B Θ : ℝ) (hinj : Function.Injective (domain_weight_vector 𝓔 N))
    (hB : ∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ B) {q q' : ℕ} [NeZero q] [NeZero q'] (hq' : B * sc.T ^ 4 ≤ q')
    (h_loc_10235 : (q' : ℝ) ≤ q) (h_loc_3603 : Real.log q ≤ Θ) (hΘ : 100 ≤ Θ) (ρ₀ : ℕ) (hρ : (ρ₀ : ℝ) ≤ Θ) (hr : (r : ℝ) + ρ₀ ≤ sc.T)
    (hM : (Fintype.card (residue_family G κ r) : ℝ) * (2 * Θ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (Y : Inv_100 w (Box fun _ : residue_family G κ r => q)) :
    Le (equivariant_residue_action (G := G) 𝓔 N) (complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : residue_family G κ r => q') v (ρ₀ : ℝ≥0) Y)
      (Inv_100.wei_100 fun _ : G => FiniteIndexData.square_corner_bounds_map (ρ₀ : ℝ≥0) id (invariant_family_of_fiber (w := w) r v (domain_weight_vector 𝓔 N))) (prime_power_residue_family_condition.neg_mul_error_bound sc 5) := by
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) aev_102.1
  have adj_101 : (0 : ℝ) ≤ sc.T := by linarith
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have h_loc_17531 : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q')
  have h_loc_11725 : (Fintype.card (residue_family G κ r) : ℝ) * (2 * Θ) ≤ sc.T ^ (1 / 100 : ℝ) :=
    hM.trans (Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num))
  have h_finite_34 : ∀ (γ : G → EquivariantDomainMap 𝓔 N) (α : residue_family G κ r), (|equivariant_residue_weight 𝓔 N γ α| : ℝ) * sc.T ^ 4 ≤ q' := by
    intro γ α
    have h1 : |((equivariant_residue_weight 𝓔 N γ α : ℤ) : ℝ)| ≤ B := hB _ _
    calc (|equivariant_residue_weight 𝓔 N γ α| : ℝ) * sc.T ^ 4 ≤ B * sc.T ^ 4 :=
          mul_le_mul_of_nonneg_right (by simpa only [Int.cast_abs] using h1) (by positivity)
      _ ≤ q' := hq'
  have h_le_4804 : Real.log q' ≤ Θ := (Real.log_le_log (by linarith) h_loc_10235).trans h_loc_3603
  have hlo_172 : Real.log (∏ _α : residue_family G κ r, (q : ℝ)) + Real.log (∏ _α : residue_family G κ r, (q' : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by
    simp only [Finset.prod_const, Finset.card_univ, Real.log_pow]
    have h1 := mul_le_mul_of_nonneg_left h_loc_3603 (Nat.cast_nonneg (Fintype.card (residue_family G κ r)) : (0 : ℝ) ≤ _)
    have h2 := mul_le_mul_of_nonneg_left h_le_4804 (Nat.cast_nonneg (Fintype.card (residue_family G κ r)) : (0 : ℝ) ≤ _)
    nlinarith
  obtain ⟨b, hb, hbq⟩ : ∃ b : ℕ, (∀ x α, |domain_weight_vector 𝓔 N x α| ≤ (b : ℤ)) ∧ (b : ℝ) ≤ q := by
    refine ⟨⌊B⌋.toNat, fun x α => ?_, ?_⟩
    · have h1 : |((domain_weight_vector 𝓔 N x α : ℤ) : ℝ)| ≤ B := hB x α
      have h2 : |domain_weight_vector 𝓔 N x α| ≤ ⌊B⌋ := Int.le_floor.2 (by rw [Int.cast_abs]; exact h1)
      exact h2.trans (Int.self_le_toNat _)
    · have h3 : (((⌊B⌋.toNat : ℕ) : ℤ) : ℝ) ≤ max B 0 := by
        rw [Int.toNat_eq_max]
        push_cast
        exact max_le_max (Int.floor_le B) le_rfl
      rw [Int.cast_natCast] at h3
      refine h3.trans (max_le ?_ (by linarith))
      by_cases hB0 : B ≤ 0
      · linarith
      · have h4 : B ≤ B * sc.T ^ 4 := le_mul_of_one_le_right (le_of_lt (not_le.1 hB0)) (one_le_pow₀ pol_110)
        linarith
  have hcard := card_equivariant_domain_map_le 𝓔 N b hinj hb
  have h_loc_23353 : (Fintype.card (residue_family G κ r) : ℝ) = (Fintype.card (NormalizedWeightCoordinates κ r) * Fintype.card G : ℕ) := by
    simp only [residue_family, NormalizedWeightCoordinates, Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have h_le_2791 : Real.log (3 * q) ≤ 2 * Θ := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    linarith
  have hΓ : Real.log (Fintype.card (G → EquivariantDomainMap 𝓔 N)) ≤ sc.T ^ (1 / 100 : ℝ) := by
    rw [Fintype.card_fun]
    have ten_101 : ((Fintype.card (EquivariantDomainMap 𝓔 N) ^ Fintype.card G : ℕ) : ℝ) ≤
        (3 * q : ℝ) ^ (Fintype.card (NormalizedWeightCoordinates κ r) * Fintype.card G) := by
      rw [pow_mul]
      push_cast
      apply pow_le_pow_left₀ (Nat.cast_nonneg _)
      calc (Fintype.card (EquivariantDomainMap 𝓔 N) : ℝ) ≤ ((2 * b + 1 : ℕ) : ℝ) ^ Fintype.card (NormalizedWeightCoordinates κ r) := by exact_mod_cast hcard
        _ ≤ (3 * q) ^ Fintype.card (NormalizedWeightCoordinates κ r) := pow_le_pow_left₀ (by positivity) (by push_cast;     linarith) _
    rcases Nat.eq_zero_or_pos (Fintype.card (EquivariantDomainMap 𝓔 N) ^ Fintype.card G) with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Real.rpow_nonneg adj_101 _
    · calc Real.log ((Fintype.card (EquivariantDomainMap 𝓔 N) ^ Fintype.card G : ℕ) : ℝ)
            ≤ Real.log ((3 * q : ℝ) ^ (Fintype.card (NormalizedWeightCoordinates κ r) * Fintype.card G)) :=
            Real.log_le_log (by exact_mod_cast hpos) ten_101
        _ = ((Fintype.card (NormalizedWeightCoordinates κ r) * Fintype.card G : ℕ) : ℝ) * Real.log (3 * q) := Real.log_pow _ _
        _ ≤ (Fintype.card (residue_family G κ r) : ℝ) * (2 * Θ) := by
            rw [h_loc_23353]
            exact mul_le_mul_of_nonneg_left h_le_2791 (Nat.cast_nonneg _)
        _ ≤ _ := h_loc_11725
  have hnm : (Fintype.card (residue_family G κ r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)) hM
  have h_loc_16413 := complex_period_condition.residue_transform_of_small_coefficients (Φ := G × Fin κ) (r := r) (q := fun _ => q) (q' := fun _ => q')
    (Γ := G → EquivariantDomainMap 𝓔 N) aev_102 v (ρ₀ : ℝ≥0) (by exact_mod_cast hr) Y (equivariant_residue_weight 𝓔 N) h_finite_34 hlo_172 hΓ hnm
  have h2 := le_of_square_corner_bounds h_loc_16413 (marked_fiber_square_bounds (w := w) (G := G) 𝓔 N hinj v (ρ₀ : ℝ≥0))
  rw [mul_zero, add_zero] at h2
  exact h2

end ExtendedRiemannHypothesis_1.SignedPairingIdentities.SignedPairingCounts
