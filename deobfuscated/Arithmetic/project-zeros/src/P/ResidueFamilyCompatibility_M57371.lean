module
public import P.WeightedResiduePairSum_M94630
public import P.FinsetSumMemCone_M52545
public import P.ProjectionZeroImp_M08508
public import P.FiltrationEstimateOfIndep_M23301
public import P.BilinearFormLowerBound_M15707
public import P.IndepConstOfLoc_M06101
public import P.ObservableRelationTrans_M86170
public import P.EntropyLeLogCardOfLoc_M03106
public import P.UniformizationCoord_M01095
public import P.SumCharacterMap_M52599
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.FinitePolynomialSystemEstimate_M26091

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.PrimeDensityBounds

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1

theorem prime_incidence_weight_factorization {σ : Type} [DecidableEq σ] {m : ℕ} {Q : Fin m → Nat.Primes}
    (hQ : Function.Injective Q) (A : Fin m → Finset σ) {j : Fin m} {α : σ} (hα : α ∈ A j) :
    (Q j : ℕ) * (prime_incidence_weight Q A α / Q j) = prime_incidence_weight Q A α ∧
      Nat.Coprime (Q j) (prime_incidence_weight Q A α / Q j) := by
  classical
  have hj : j ∈ Finset.univ.filter (fun i => α ∈ A i) := by simp [hα]
  have hsplit : prime_incidence_weight Q A α = (Q j : ℕ) * ∏ i ∈ (Finset.univ.filter (fun i => α ∈ A i)).erase j, (Q i : ℕ) := by
    unfold prime_incidence_weight
    exact (Finset.mul_prod_erase _ (fun i => (Q i : ℕ)) hj).symm
  have hpos : 0 < (Q j : ℕ) := (Q j).2.pos
  have height_ratio_le : prime_incidence_weight Q A α / Q j = ∏ i ∈ (Finset.univ.filter (fun i => α ∈ A i)).erase j, (Q i : ℕ) := by
    rw [hsplit, Nat.mul_div_cancel_left _ hpos]
  refine ⟨by rw [height_ratio_le, ← hsplit], ?_⟩
  rw [height_ratio_le]
  refine Nat.Coprime.prod_right fun i hi => ?_
  have hij : i ≠ j := Finset.ne_of_mem_erase hi
  exact (Nat.coprime_primes (Q j).2 (Q i).2).2 fun h => hij (hQ (Subtype.ext h.symm))

def split_residue_coordinates_1 (q n P D Ω : ℕ) [NeZero q] [NeZero n] (h_mem_2487 : 0 < Ω) (hq : Ω ∣ q) :
    ZMod q × ZMod n → (ZMod P × Fin (q / Ω)) × (Fin Ω × ZMod D) := fun p =>
  (((((p.1.val + p.2.val : ℕ)) : ZMod P), ⟨p.1.val / Ω, Nat.div_lt_div_of_lt_of_dvd hq (ZMod.val_lt p.1)⟩),
    (⟨p.1.val % Ω, Nat.mod_lt _ h_mem_2487⟩, ((p.1.val + p.2.val : ℕ) : ZMod D)))

theorem residue_encoding_injective (q n P D Ω : ℕ) [NeZero q] [NeZero n] (h_mem_2487 : 0 < Ω) (hq : Ω ∣ q)
    (h_loc_22298 : P * D = n) (hcop : Nat.Coprime P D) : Function.Injective (split_residue_coordinates_1 q n P D Ω h_mem_2487 hq) := by
  rintro ⟨x, e⟩ ⟨x', e'⟩ h
  simp only [split_residue_coordinates_1, Prod.mk.injEq, Fin.mk.injEq] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have hx : x.val = x'.val := by rw [← Nat.div_add_mod x.val Ω, ← Nat.div_add_mod x'.val Ω, h2, h3]
  have hxx : x = x' := ZMod.val_injective q hx
  subst hxx
  rw [ZMod.natCast_eq_natCast_iff] at h1 h4
  have hm : x.val + e.val ≡ x.val + e'.val [MOD n] := by
    have := (Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨h1, h4⟩
    rwa [h_loc_22298] at this
  have he : e.val ≡ e'.val [MOD n] := Nat.ModEq.add_left_cancel' _ hm
  have lie_bracket_eq_zero_of_ne : e.val = e'.val := by
    unfold Nat.ModEq at he
    rwa [Nat.mod_eq_of_lt (ZMod.val_lt e), Nat.mod_eq_of_lt (ZMod.val_lt e')] at he
  exact Prod.ext rfl (ZMod.val_injective n lie_bracket_eq_zero_of_ne)

theorem residue_decomposition_bijective (q n P D Ω : ℕ) [NeZero q] [NeZero n] [NeZero P] [NeZero D] (h_mem_2487 : 0 < Ω)
    (hq : Ω ∣ q) (h_loc_22298 : P * D = n) (hcop : Nat.Coprime P D) : Function.Bijective (split_residue_coordinates_1 q n P D Ω h_mem_2487 hq) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨residue_encoding_injective q n P D Ω h_mem_2487 hq h_loc_22298 hcop, ?_⟩
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_fin]
  obtain ⟨r, rfl⟩ := hq
  rw [Nat.mul_div_cancel_left _ h_mem_2487, ← h_loc_22298]
  ring

theorem indep_pi_of_coordinatewise {ι : Type} [Fintype ι] {Γ Δ : ι → Type} {U : ∀ k, characteristic_locus → Γ k}
    {R : ∀ k, characteristic_locus → Δ k} (hW : joint_observable_condition fun k => exi_114 (U k) (R k)) (hU : joint_observable_condition U) (hR : joint_observable_condition R)
    (h : ∀ k, Indep (U k) (R k)) : Indep (fun ω k => U k ω) (fun ω k => R k ω) := by
  refine ⟨local_of_coordinatewise_local hU.1, local_of_coordinatewise_local hR.1, fun c z => ?_⟩
  have e1 : (fun ω => (fun k => U k ω) = c ∧ (fun k => R k ω) = z) =
      fun ω => ∀ k, exi_114 (U k) (R k) ω = (c k, z k) := by
    funext ω; apply propext; simp only [funext_iff, exi_114, Prod.mk.injEq, forall_and]
  have e2 : (fun ω => (fun k => U k ω) = c) = fun ω => ∀ k, U k ω = c k := by
    funext ω; exact propext funext_iff
  have spe_100 : (fun ω => (fun k => R k ω) = z) = fun ω => ∀ k, R k ω = z k := by
    funext ω; exact propext funext_iff
  rw [e1, e2, spe_100, hW.2 (fun k => (c k, z k)), hU.2 c, hR.2 z, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  have finite_prime_condition_of_max_valuation_diff : (fun ω => exi_114 (U k) (R k) ω = (c k, z k)) = fun ω => U k ω = c k ∧ R k ω = z k := by
    funext ω; exact propext Prod.ext_iff
  rw [finite_prime_condition_of_max_valuation_diff]
  exact (h k).2.2 (c k) (z k)

theorem residue_family_compatibility {κ : Type} [Fintype κ] [DecidableEq κ] {q n q' : κ → ℕ} [∀ k, NeZero (q k)]
    [∀ k, NeZero (n k)] [∀ k, NeZero (q' k)] {X₁ : ∀ k, characteristic_locus → ZMod (q k)} {E : ∀ k, characteristic_locus → ZMod (n k)}
    {X' : ∀ k, characteristic_locus → ZMod (q' k)} (hU : siegel_uniformization_1 fun ω k => (X₁ k ω, E k ω, X' k ω)) :
    joint_observable_condition (fun k => exi_114 (X₁ k) (exi_114 (E k) (X' k))) ∧ (∀ k, siegel_uniformization_1 (exi_114 (X₁ k) (exi_114 (E k) (X' k)))) ∧
      ∀ k, siegel_uniformization_1 (exi_114 (X₁ k) (E k)) := by
  have h := (joint_iff_marginals_and_independence (E := fun k => exi_114 (X₁ k) (exi_114 (E k) (X' k)))).1 hU
  refine ⟨h.2, h.1, fun k => ?_⟩
  obtain ⟨h1, h2, h3⟩ := uniform_pair_iff.1 (h.1 k)
  obtain ⟨h4, -, -⟩ := uniform_pair_iff.1 h2
  exact uniform_pair_iff.2 ⟨h1, h4, h3.mono (FiniteMeasureModels.random_variable_relation_refl _) fun ω ω' e => by
    simp only [exi_114, Prod.mk.injEq] at e; exact e.1⟩

theorem coprime_residue_decomposition {q n : ℕ} [NeZero q] [NeZero n] {x : characteristic_locus → ZMod q} {e : characteristic_locus → ZMod n}
    (hxe : siegel_uniformization_1 (exi_114 x e)) (P D Ω : ℕ) [NeZero P] [NeZero D] (h_mem_2487 : 0 < Ω) (hq : Ω ∣ q) (h_loc_22298 : P * D = n)
    (hcop : Nat.Coprime P D) :
    Indep (fun ω => ((((x ω).val + (e ω).val : ℕ) : ZMod P), (x ω).val / Ω))
        (fun ω => ((x ω).val % Ω, ((x ω).val + (e ω).val) % D)) ∧
      observable_relation (exi_114 x e) (exi_114 (fun ω => ((((x ω).val + (e ω).val : ℕ) : ZMod P), (x ω).val / Ω))
        (fun ω => ((x ω).val % Ω, ((x ω).val + (e ω).val) % D))) := by
  have hb := residue_decomposition_bijective q n P D Ω h_mem_2487 hq h_loc_22298 hcop
  have hI := indep_projections_of_uniform_equiv hxe (Equiv.ofBijective _ hb)
  refine ⟨hI.mono (fun ω ω' h => ?_) (fun ω ω' h => ?_), fun ω ω' h => ?_⟩
  · simp only [Equiv.ofBijective_apply, split_residue_coordinates_1, exi_114, Prod.mk.injEq, Fin.mk.injEq] at h ⊢
    exact h
  · simp only [Equiv.ofBijective_apply, split_residue_coordinates_1, exi_114, Prod.mk.injEq, Fin.mk.injEq] at h ⊢
    refine ⟨h.1, ?_⟩
    rw [← ZMod.natCast_eq_natCast_iff']
    exact h.2
  · apply residue_encoding_injective q n P D Ω h_mem_2487 hq h_loc_22298 hcop
    simp only [exi_114, Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    simp only [split_residue_coordinates_1, Prod.mk.injEq, Fin.mk.injEq]
    refine ⟨⟨h1, h2⟩, h3, ?_⟩
    rw [ZMod.natCast_eq_natCast_iff']
    exact h4

theorem sum_filter_eq_of_neutral {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {𝒦 : Set X} (h : AdditivePairingCone 𝒦)
    {κ : Type} [Fintype κ] (p : κ → Prop) [DecidablePred p] {u : κ → X} (hu : ∀ k, p k → u k ∈ 𝒦) :
    prime_power_fiber_scaling_finset_sum (Finset.univ.filter p) u = prime_power_fiber_scaling_finset_sum Finset.univ fun k => if p k then u k else 0 := by
  refine AdditivePairingCone.sum_character_congr h (fun i hi => hu i (Finset.mem_filter.1 hi).2) (fun i _ => ?_) fun z _ => ?_
  · split_ifs with hp
    · exact hu i hp
    · exact h.zero
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp [bilinear_form_zero_right]

theorem zero_projection_scaling {A : DenseRationalPlaceSystem} (hI : masked_coefficient_condition_1 A) (ℓ : Nat.Primes) {Γ Δ : Type} {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ}
    (int_109 : Indep Z Z') {x : A.M.F} (hx : bou_100 Z' x) (hx0 : x.mul_volume_ball_le_lintegral_of_circle_average = 0) {y : A.M.F} (hy : y.mul_volume_ball_le_lintegral_of_circle_average = 0) (c : ℝ≥0) :
    (A.pl ℓ).b y ((A.pl ℓ).exists_fixed_tripotent_of_idempotent x) + c * matrix_family_bilinear_form y (witt_lift_matrix_condition A.toNormalizedMeasureAction Z) ≤
      (A.pl ℓ).b y ((A.pl ℓ).exists_fixed_tripotent_of_idempotent (x ⊞₂ c • witt_lift_matrix_condition A.toNormalizedMeasureAction Z)) := by
  by_cases hc : c = 0
  · subst hc
    simp [box_zero_eq_top]
  · have hc' : (0 : ℝ) < c := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)
    have hp : ((configuration_space.F (Setoid.ker Z)).eval_weighted_homogeneous_scale (c : ℝ)).EventualResidueModel := (eventual_residue_model_of_local int_109.1).imp fun _ h => h.eval_weighted_homogeneous_scale hc'
    have hF : A.F ((configuration_space.F (Setoid.ker Z)).eval_weighted_homogeneous_scale (c : ℝ)) = c • witt_lift_matrix_condition A.toNormalizedMeasureAction Z :=
      A.toNormalizedMeasureAction.scale c _ hc (eventual_residue_model_of_local int_109.1)
    have hu : bou_100 Z (A.F ((configuration_space.F (Setoid.ker Z)).eval_weighted_homogeneous_scale (c : ℝ))) := by
      rw [hF]; exact (box_cone_and_is_closed_of_bounded_parameters Z).1.smul c _ (bounded_parameter_set_of_loc int_109.1)
    have h := projection_zero_imp hI ℓ int_109 hp hu hx hx0 hy
    rwa [hF, matrix_family_bilinear_form_smul_right] at h

theorem sum_smul_valuation_matrix {K : Type} [Field K] (W : NormalizedMeasureAction K) {ι : Type} [Fintype ι] {Γ : ι → Type}
    {V : ∀ k, characteristic_locus → Γ k} (hV : joint_observable_condition V) (hL : ∀ k, Loc (V k)) (c : ℝ≥0) :
    prime_power_fiber_scaling_finset_sum Finset.univ (fun k => c • witt_lift_matrix_condition W (V k)) = c • witt_lift_matrix_condition W (fun ω k => V k ω) := by
  rw [← first_iterate_eq_joint_value W hV hL, com_125.exists_iterate_close_to_constant, com_125.smul_finset_sum_character]
  simp only [Pi.one_apply, one_smul]

theorem scaled_product_le_div_sq {T β e z S t M : ℝ} (hT : 100 ≤ T) (hS : 100 ≤ S) (h_mem_158 : z ≤ S) (hST : S ≤ T)
    (he0 : 0 ≤ e) (he : e * T ^ 6 ≤ 1) (hβ : 0 ≤ β) (ht : t ≤ 2 * z * β) (hM : 0 ≤ M) :
    t * (M * (100 * e * T)) ≤ M * β / (2 * S ^ 2) := by
  have hS0 : 0 < S := by linarith
  have hA : 0 ≤ M * (100 * e * T) := by positivity
  have h1 : t * (M * (100 * e * T)) ≤ (2 * S * β) * (M * (100 * e * T)) :=
    mul_le_mul_of_nonneg_right (ht.trans (by nlinarith)) hA
  have root_relations : S ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ hS0.le hST 3
  have polynomial_relation_iff : 400 ≤ T ^ 2 := by nlinarith
  have h2 : 400 * S ^ 3 * e * T ≤ 1 := by
    have h3 : 400 * S ^ 3 * T ≤ T ^ 6 := by
      have : 400 * S ^ 3 * T ≤ T ^ 2 * T ^ 3 * T := by
        have adj_101 : 0 ≤ T := by linarith
        have : 400 * S ^ 3 ≤ T ^ 2 * T ^ 3 := mul_le_mul polynomial_relation_iff root_relations (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right this adj_101
      calc 400 * S ^ 3 * T ≤ T ^ 2 * T ^ 3 * T := this
        _ = T ^ 6 := by ring
    calc 400 * S ^ 3 * e * T = e * (400 * S ^ 3 * T) := by ring
      _ ≤ e * T ^ 6 := mul_le_mul_of_nonneg_left h3 he0
      _ ≤ 1 := he
  rw [le_div_iff₀ (by positivity)]
  calc t * (M * (100 * e * T)) * (2 * S ^ 2) ≤ (2 * S * β) * (M * (100 * e * T)) * (2 * S ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (400 * S ^ 3 * e * T) * (M * β) := by ring
    _ ≤ 1 * (M * β) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = M * β := one_mul _

end ExtendedRiemannHypothesis_1.PrimeDensityBounds
