module

public import P.RationalMatrixAlgebraConditions_M09698
public import P.BinomialTranslationTailSum_M44141
public import P.PositiveParameterEstimate_M70242
public import P.SiegelUniformizationFstOfProd_M67785

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_condition_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1

section invariant_set_valuation_extension_condition

variable {w : com_125.FlatUltrafilterModel}

theorem equivariant_domain_map_bijective {κ m N : ℕ} {𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)]
    (b : ℤ) (x : EquivariantDomainMap 𝓔 N) : Function.Bijective fun A : has_bounded_valuation_representation (κ := κ) Q => scale_valuation_representation b A x := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun A A' h => ?_, rfl⟩
  funext α
  have := congrFun h α
  simpa [scale_valuation_representation] using this

theorem signed_pairing_evaluation_eq {Γ Γ' : Type} [Fintype Γ] [Fintype Γ'] (f : Γ' → Γ) (hf : padic_coefficient_condition f)
    (t : ℕ → Inv_100 w Γ) (n : ℕ) (X : characteristic_locus → Γ') :
    (ExtendedRiemannHypothesis_1.SignedPairingIdentities.FiniteMeasureSum_6.value_direct_sum_ge_log_card (fun i => FiniteIndexData.exi_108 f hf (t i)) n).Y X =
      (ExtendedRiemannHypothesis_1.SignedPairingIdentities.FiniteMeasureSum_6.value_direct_sum_ge_log_card t n).Y (fun o => f (X o)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (ExtendedRiemannHypothesis_1.SignedPairingIdentities.FiniteMeasureSum_6.value_direct_sum_ge_log_card (fun i => FiniteIndexData.exi_108 f hf (t i)) n).Y X ⊞₂ (t n).Y (fun o => f (X o)) =
      (ExtendedRiemannHypothesis_1.SignedPairingIdentities.FiniteMeasureSum_6.value_direct_sum_ge_log_card t n).Y (fun o => f (X o)) ⊞₂ (t n).Y (fun o => f (X o))
    rw [ih]

def restricted_weight_fiber {κ m N : ℕ} [NeZero N] (𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)) (v : marked_geometric_fiber) (i' : ℕ) (x : EquivariantDomainMap 𝓔 N) :
    ↥(Finset.univ.image fun x : EquivariantDomainMap 𝓔 N => restrict_initial_coordinates v i' (domain_weight_vector 𝓔 N x)) :=
  ⟨restrict_initial_coordinates v i' (domain_weight_vector 𝓔 N x), Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩

def marked_fiber_weight {κ m N : ℕ} [NeZero N] (𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)) (v : marked_geometric_fiber) (i' : ℕ) (b : ℤ) (α : NormalizedWeightCoordinates κ m)
    (θ : ↥(Finset.univ.image fun x : EquivariantDomainMap 𝓔 N => restrict_initial_coordinates v i' (domain_weight_vector 𝓔 N x))) : ℤ :=
  if h : (α.2 : ℕ) ≤ i' then b * θ.1 (α.1, ⟨α.2, h⟩) else 0

theorem residue_coordinate_map_bound {sc : RationalUltrascale} {κ m N : ℕ} [NeZero N] {𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)} {Q : Fin (m + 1) → ℕ}
    [∀ i, NeZero (Q i)] {q' : NormalizedWeightCoordinates κ m → ℕ} [∀ α, NeZero (q' α)]
    (f : has_bounded_valuation_representation (κ := κ) Q → ∀ α, ZMod (q' α)) (h_loc_19390 : padic_coefficient_condition f)
    (h_loc_9233 : Fintype.card (has_bounded_valuation_representation (κ := κ) Q) = Fintype.card (∀ α, ZMod (q' α)))
    (b : ℤ) (v : marked_geometric_fiber) (st : NormalizedWeightCoordinates κ m → ℕ → ℝ → ℝ≥0) (lift_paired_indices : ∀ α, w.InvariantPairApproximation sc (q' α) (st α))
    (hinj : ∀ (S : Finset (NormalizedWeightCoordinates κ m)) x, Function.Injective fun A => translated_residue_vector f (scale_valuation_representation (𝓔 := 𝓔) (N := N) b) S A x)
    {p : ℝ} (hp : p ≤ 1 / 4)
    (h_loc_3012 : ∀ (A : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q) (X : characteristic_locus → EquivariantDomainMap 𝓔 N), siegel_uniformization_1 (exi_114 A X) → ∀ α,
      thi_100 (fun o => exists_uniform_adjoint_residual_bound (fun o => f (scale_valuation_representation b (A o) (X o)) α) o ≠
        exists_uniform_adjoint_residual_bound (fun o => f (A o) α + ((b * fiber_transform v (fun l => domain_weight_vector 𝓔 N (X o) (α.1, l)) α.2 : ℤ) : ZMod (q' α))) o) ≤ p)
    (h_loc_1740 : ∀ (A : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q) (X : characteristic_locus → EquivariantDomainMap 𝓔 N), siegel_uniformization_1 (exi_114 A X) → ∀ α,
      thi_100 (fun o => exists_uniform_adjoint_residual_bound (fun o => f (A o) α + ((b * fiber_transform v (fun l => domain_weight_vector 𝓔 N (X o) (α.1, l)) α.2 : ℤ) :
        ZMod (q' α))) o ≠ b * fiber_transform v (fun l => domain_weight_vector 𝓔 N (X o) (α.1, l)) α.2 + exists_uniform_adjoint_residual_bound (fun o => f (A o) α) o) ≤
        sc.τ / 4)
    (hrows : ∀ i', ((Finset.univ.image fun x : EquivariantDomainMap 𝓔 N => restrict_initial_coordinates v i' (domain_weight_vector 𝓔 N x)).card : ℝ) ≤
      Real.exp sc.T) :
    Le (scale_valuation_representation (𝓔 := 𝓔) (N := N) b)
      (FiniteIndexData.exi_108 f h_loc_19390 (Inv_100.wei_100 fun α => Inv_100.smul ((m : ℝ≥0) - (α.2 : ℕ)) (lift_paired_indices α).toEquivariantApproximation.toInv_100))
      (invariant_family_of_fiber m v (domain_weight_vector 𝓔 N))
      (m * (((κ * (m + 1) : ℕ) : ℝ) * (50 * sc.e + (20 * sc.e + 20 * exists_uniform_approximation_exponent (2 * p + 2 * sc.τ) sc.T)))) := by
  classical
  set CyclotomicBaseField : ∀ α : NormalizedWeightCoordinates κ m, Inv_100 w (ZMod (q' α)) := fun α => (lift_paired_indices α).toEquivariantApproximation.toInv_100 with hKf
  set δ₁ : ℝ := 50 * sc.e + (20 * sc.e + 20 * exists_uniform_approximation_exponent (2 * p + 2 * sc.τ) sc.T) with hδ₁
  have h_le_1655 : 0 ≤ δ₁ := by
    have := sc.ramification_index_pos
    have : 0 ≤ exists_uniform_approximation_exponent (2 * p + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
    positivity
  have shear_error_le_max : ∀ i' < m, Le (scale_valuation_representation (𝓔 := 𝓔) (N := N) b) (FiniteIndexData.exi_108 f h_loc_19390 (indexed_siegel_product CyclotomicBaseField i'))
      (ExtendedRiemannHypothesis_1.SignedPairingIdentities.FiniteMeasureSum_6.weighted_observable_family 1 fun x => restrict_initial_coordinates v i' (domain_weight_vector 𝓔 N x)) (((κ * (m + 1) : ℕ) : ℝ) * δ₁) := by
    intro i' _
    have h := invariant_family_residue_action_bound (sc := sc) f h_loc_19390 h_loc_9233 (scale_valuation_representation b) (equivariant_domain_map_bijective b)
      (Finset.univ.filter fun α : NormalizedWeightCoordinates κ m => (α.2 : ℕ) ≤ i')
      (fun α => if (α.2 : ℕ) ≤ i' then CyclotomicBaseField α else FiniteIndexData.exists_bounded_local_ideal_expansion)
      (fun α hα => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα; simp [hα])
      st lift_paired_indices (fun α hα => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα; simp [hα, hKf]; rfl)
      (fun x => restrict_initial_coordinates v i' (domain_weight_vector 𝓔 N x)) (restricted_weight_fiber 𝓔 v i')
      (fun x x' => by simp [restricted_weight_fiber])
      (by simpa using hrows i') (marked_fiber_weight 𝓔 v i' b) hp (hinj)
      (fun A X h_le_5470 α hα => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα
        have := h_loc_3012 A X h_le_5470 α
        simpa [marked_fiber_weight, restricted_weight_fiber, hα, restrict_initial_coordinates] using this)
      (fun A X h_le_5470 α hα => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα
        have := h_loc_1740 A X h_le_5470 α
        simpa [marked_fiber_weight, restricted_weight_fiber, hα, restrict_initial_coordinates] using this)
    refine FiniteIndexData.family_le_mono h ?_
    have hc : ((Finset.univ.filter fun α : NormalizedWeightCoordinates κ m => (α.2 : ℕ) ≤ i').card : ℝ) ≤ ((κ * (m + 1) : ℕ) : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp [Fintype.card_prod])
    exact mul_le_mul_of_nonneg_right hc h_le_1655
  have hch := ExtendedRiemannHypothesis_1.SignedPairingIdentities.FiniteMeasureSum_6.shift_box_relation_comp (equivariant_domain_map_bijective b) m shear_error_le_max
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hch
  have hN1 : FiniteIndexData.SquareCornerBounds (ExtendedRiemannHypothesis_1.SignedPairingIdentities.FiniteMeasureSum_6.value_direct_sum_ge_log_card (fun i' => FiniteIndexData.exi_108 f h_loc_19390 (indexed_siegel_product CyclotomicBaseField i')) m)
      (FiniteIndexData.exi_108 f h_loc_19390 (Inv_100.wei_100 fun α => Inv_100.smul ((m : ℝ≥0) - (α.2 : ℕ)) (CyclotomicBaseField α))) 0 := by
    intro X hX
    rw [signed_pairing_evaluation_eq, dist_comm]
    exact square_corner_bounds_weighted_product_1 CyclotomicBaseField _ (FiniteIndexData.uniformization_comp_1 h_loc_19390 X hX)
  have hN2 : FiniteIndexData.SquareCornerBounds (ExtendedRiemannHypothesis_1.SignedPairingIdentities.FiniteMeasureSum_6.value_direct_sum_ge_log_card (fun i' => ExtendedRiemannHypothesis_1.SignedPairingIdentities.FiniteMeasureSum_6.weighted_observable_family (w := w) 1
      fun x => restrict_initial_coordinates v i' (domain_weight_vector 𝓔 N x)) m) (invariant_family_of_fiber (w := w) m v (domain_weight_vector 𝓔 N)) 0 := by
    intro X hX
    rw [dist_comm]
    exact ExtendedRiemannHypothesis_1.SignedPairingIdentities.FiniteMeasureSum_6.square_corner_bounds_of_fiber (w := w) m v (domain_weight_vector 𝓔 N) X hX
  have h3 := FiniteIndexData.le_of_square_corner_bounds (FiniteIndexData.action_bound_of_square_error hch hN1) hN2
  simpa using h3

end invariant_set_valuation_extension_condition

section Main

theorem exists_domain_weight_threshold : ∃ c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), RationalMatrixAlgebraConditions c sc g →
    ∀ {κ m N : ℕ} [NeZero N] (𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)) (valuation_range : ℝ),
      (∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ valuation_range) →
      (κ : ℝ) * (m + 1) * (1 + Real.log valuation_range) ≤ sc.T ^ (1 / 2000 : ℝ) →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], denominator_growth_condition ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ b : ℤ, |(b : ℝ)| * valuation_range * (g.β * sc.T) ^ c ≤ Q (Fin.last m) →
    ∀ (n' : ℕ) (𝒥 : Set ℝ) (J : ∀ i, w.InvariantPairApproximation sc (Q i) (Cone.pri_103 n' (𝒥.indicator 1))) (v : marked_geometric_fiber),
      v = some (-1) ∨ v = some (-2) ∨ v = none →
      Le (scale_valuation_representation (𝓔 := 𝓔) (N := N) b) (siegel_family_of_pair_approximations (κ := κ) J v) (invariant_family_of_fiber m v (domain_weight_vector 𝓔 N)) (prime_power_residue_family_condition.neg_mul_error_bound sc 5) := by
  refine ⟨10, ?_⟩
  intro w sc g hE κ m N _ 𝓔 valuation_range h_loc_7091 h_le_3811 Q _ hF _ b hb n' 𝒥 J v wed_100
  classical
  have h_loc_20242 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := Real.rpow_nonneg (by linarith [sc.hundred_le_thirtieth_power]) _
  by_cases standard_coordinate_data : ∀ x α, b * domain_weight_vector 𝓔 N x α = 0
  · refine ⟨equivariant_domain_map_bijective b, fun A X _ => ?_⟩
    have local_valuation_transfer_of_variable_family : (fun o => scale_valuation_representation (𝓔 := 𝓔) (N := N) b (A o) (X o)) = A := by
      funext o α
      simp [scale_valuation_representation, standard_coordinate_data]
    rw [local_valuation_transfer_of_variable_family, dist_self]
    exact h_loc_20242
  push_neg at standard_coordinate_data
  obtain ⟨x0, α0, eva_108⟩ := standard_coordinate_data
  have hR1 : 1 ≤ valuation_range := by
    have h1 : domain_weight_vector 𝓔 N x0 α0 ≠ 0 := fun h => eva_108 (by rw [h, mul_zero])
    have h2 : (1 : ℝ) ≤ |(domain_weight_vector 𝓔 N x0 α0 : ℝ)| := by
      have : (1 : ℤ) ≤ |domain_weight_vector 𝓔 N x0 α0| := Int.one_le_abs h1
      exact_mod_cast this
    exact h2.trans (h_loc_7091 x0 α0)
  have h_le_1469 : 1 ≤ κ := Nat.pos_of_ne_zero fun h => by subst h; exact α0.1.elim0
  have h_loc_15062 : 0 ≤ Real.log valuation_range := Real.log_nonneg hR1
  have h_loc_13698 : (κ : ℝ) * (m + 1) ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have h0 : 0 ≤ (κ : ℝ) * (m + 1) := by positivity
    nlinarith
  obtain ⟨hp, h_le_5827, hlo_101⟩ := positive_parameter_estimate (c := 10) le_rfl hE h_le_1469 h_loc_13698
  have h_loc_14146 : 2 / (g.β * sc.T) ^ 10 ≤ sc.τ / 4 := by
    obtain ⟨⟨_, h_mem_1684⟩, _, _, h_loc_22088, _⟩ := hE.log_terms_le_fractional_powers
    have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
    have h_le_1699 : 1 ≤ g.β := le_trans (one_le_pow₀ (by linarith)) h_loc_22088
    have h_mem_2083 : 100 * g.β ≤ (g.β * sc.T) ^ 10 := by
      have h1 : 1 ≤ g.β * sc.T := by nlinarith
      calc 100 * g.β ≤ g.β * sc.T := by nlinarith
        _ = (g.β * sc.T) ^ 1 := (pow_one _).symm
        _ ≤ (g.β * sc.T) ^ 10 := pow_le_pow_right₀ h1 (by norm_num)
    have h_lt_1188 : 0 < g.β := by linarith
    have h_lt_112 : 0 < (g.β * sc.T) ^ 10 := by positivity
    rw [div_le_iff₀ h_lt_112]
    have h_le_4907 : 0 ≤ sc.τ := sc.tau_pos.le
    have h1 : g.β⁻¹ / 4 * (100 * g.β) ≤ sc.τ / 4 * (g.β * sc.T) ^ 10 :=
      mul_le_mul (by linarith) h_mem_2083 (by positivity) (by positivity)
    have h2 : g.β⁻¹ / 4 * (100 * g.β) = 25 := by field_simp; norm_num
    linarith
  have hrows := fun v wed_100 i' => domain_weight_estimate hE.exists_small_power_specialization 𝓔 hR1 h_loc_7091 h_le_3811 v wed_100 i'
  have h_loc_19898 : 0 ≤ (m : ℝ) / (g.β * sc.T) ^ 10 := by positivity
  refine FiniteIndexData.family_le_mono ?_ hlo_101
  rcases wed_100 with rfl | rfl | rfl
  · exact residue_coordinate_map_bound (exists_unique_controlled_labelling (-1)) (precomp_bijective_preserves_fiber_condition (controlled_labelling_bijective (-1))) rfl b (some (-1))
      (fun _ => Cone.pri_103 n' (𝒥.indicator 1)) (fun α => J α.2) (affine_coordinate_injective (-1) b) hp
      (fun A X h_le_5470 α => bounded_affine_family_comparison h_le_5827 hF (-1) b (by norm_num) h_loc_7091 hb A X h_le_5470 α)
      (fun A X h_le_5470 α => (bounded_affine_family_estimate h_le_5827 hF (-1) b (by norm_num) h_loc_7091 hb A X h_le_5470 α).trans h_loc_14146)
      (hrows _ (Or.inl rfl))
  · exact residue_coordinate_map_bound (exists_unique_controlled_labelling (-2)) (precomp_bijective_preserves_fiber_condition (controlled_labelling_bijective (-2))) rfl b (some (-2))
      (fun _ => Cone.pri_103 n' (𝒥.indicator 1)) (fun α => J α.2) (affine_coordinate_injective (-2) b) hp
      (fun A X h_le_5470 α => bounded_affine_family_comparison h_le_5827 hF (-2) b (by norm_num) h_loc_7091 hb A X h_le_5470 α)
      (fun A X h_le_5470 α => (bounded_affine_family_estimate h_le_5827 hF (-2) b (by norm_num) h_loc_7091 hb A X h_le_5470 α).trans h_loc_14146)
      (hrows _ (Or.inr (Or.inl rfl)))
  · refine residue_coordinate_map_bound bounded_residue_data (precomp_bijective_preserves_fiber_condition residue_map_bijective) (Fintype.card_of_bijective residue_map_bijective) b none
      (fun _ => Cone.pri_103 n' (𝒥.indicator 1)) (fun α => J (Fin.rev α.2)) (injective_domain_transform b) hp
      (fun A X h_le_5470 α => ?_)
      (fun A X h_le_5470 α => (bounded_lift_family h_le_5827 hF b h_loc_7091 hb A X h_le_5470 α).trans (le_trans (by
        rw [div_le_div_iff_of_pos_right (by positivity)] <;> norm_num) h_loc_14146))
      (hrows _ (Or.inr (Or.inr rfl)))
    refine le_trans (le_of_eq ?_) h_loc_19898
    unfold thi_100
    rw [show {o | exists_uniform_adjoint_residual_bound (fun o => bounded_residue_data (scale_valuation_representation (𝓔 := 𝓔) (N := N) b (A o) (X o)) α) o ≠
        exists_uniform_adjoint_residual_bound (fun o => bounded_residue_data (A o) α + ((b * fiber_transform none (fun l => domain_weight_vector 𝓔 N (X o) (α.1, l)) α.2 : ℤ) :
          ZMod (Q (Fin.rev α.2)))) o} = ∅ from
      Set.eq_empty_of_forall_notMem fun o ho => ho (by simp [exists_uniform_adjoint_residual_bound, bounded_residue_data, scale_valuation_representation, fiber_transform])]
    simp

end Main

end ExtendedRiemannHypothesis_1.prime_power_residue_condition_1

namespace ExtendedRiemannHypothesis_1.Filter.ResidueCountingMeasure

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

theorem exists_domain_weight_range_bound : ∃ c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), RationalMatrixAlgebraConditions c sc g →
    ∀ {κ m N : ℕ} [NeZero N] (𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)) (valuation_range : ℝ),
      (∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ valuation_range) →
      (κ : ℝ) * (m + 1) * (1 + Real.log valuation_range) ≤ sc.T ^ (1 / 2000 : ℝ) →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], denominator_growth_condition ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ b : ℤ, |(b : ℝ)| * valuation_range * (g.β * sc.T) ^ c ≤ Q (Fin.last m) →
    ∀ (n' : ℕ) (𝒥 : Set ℝ) (J : ∀ i, w.InvariantPairApproximation sc (Q i) (Cone.pri_103 n' (𝒥.indicator 1))) (v : marked_geometric_fiber),
      v = some (-1) ∨ v = some (-2) ∨ v = none →
      Le (scale_valuation_representation (𝓔 := 𝓔) (N := N) b) (siegel_family_of_pair_approximations (κ := κ) J v) (invariant_family_of_fiber m v (domain_weight_vector 𝓔 N)) (prime_power_residue_family_condition.neg_mul_error_bound sc 5) :=
  ExtendedRiemannHypothesis_1.prime_power_residue_condition_1.exists_domain_weight_threshold

end ExtendedRiemannHypothesis_1.Filter.ResidueCountingMeasure
