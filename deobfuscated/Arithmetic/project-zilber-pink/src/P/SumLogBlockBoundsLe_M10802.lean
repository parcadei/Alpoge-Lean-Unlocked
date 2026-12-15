module

public import P.EvalWeightedHomogeneousScale_M22195
import P.TendstoLogRatioAndDepthNonneg_M96899
import P.IntegralFactorOfCommutingTransform_M78307

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.number_field_zeta_condition
open MetricCone Con_101

namespace ResidueDerivationData
variable {R : UltrafilterScale} {S : ResidueDerivationData R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.IteratedIdealBounds}
variable {u : ℕ → ℕ} {g : ℝ}

section Index
variable {m : ℕ} {φ : ℝ} {U U' h_arg_1029 : S.A.M.Sub Unit}

private theorem sum_log_prime_factorization (m : ℕ) (φ r : ℝ) :
    Real.log m * φ * r = ∑ ℓ ∈ ultrametric_theta_torsion_criterion m, Real.log ℓ * (φ * m.factorization ℓ * r) := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization, Finset.sum_mul,
    Finset.sum_mul]
  exact Finset.sum_bij' (fun p hp => ⟨p, Nat.prime_of_mem_primeFactors hp⟩) (fun ℓ _ => ℓ.1)
    (fun _ hp => Finset.mem_subtype.2 hp) (fun _ hℓ => Finset.mem_subtype.1 hℓ)
    (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => by ring

private theorem sum_log_block_bounds_le {s : Finset Nat.Primes} {f f' : Nat.Primes → ℝ} (h : ∀ ℓ, f ℓ ≤ f' ℓ) :
    ∑ ℓ ∈ s, Real.log ℓ * f ℓ ≤ ∑ ℓ ∈ s, Real.log ℓ * f' ℓ :=
  Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h ℓ) (Real.log_natCast_nonneg _)

private theorem mul_factorization_nonneg (hφ : 0 ≤ φ) (ℓ : Nat.Primes) : 0 ≤ φ * m.factorization ℓ :=
  mul_nonneg hφ (Nat.cast_nonneg _)

theorem subobject_comparison_nonneg : 0 ≤ S.subobject_comparison_value m φ U U' :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

theorem divisible_coordinate_bound (hφ : 0 ≤ φ) : S.subobject_comparison_value m φ U U' ≤ Real.log m * φ * rel U U' := by
  rw [sum_log_prime_factorization]
  exact sum_log_block_bounds_le fun ℓ => FinitePrimeBounds_1.subspace_pair_weight_le ℓ (mul_factorization_nonneg hφ ℓ) U U'

theorem subobject_comparison_triangle (hφ : 0 ≤ φ) :
    S.subobject_comparison_value m φ U h_arg_1029 ≤ S.subobject_comparison_value m φ U U' + S.subobject_comparison_value m φ U' h_arg_1029 := by
  simp only [subobject_comparison_value, ← Finset.sum_add_distrib, ← mul_add]
  exact sum_log_block_bounds_le fun ℓ => FinitePrimeBounds_1.subspace_pair_weight_triangle ℓ (mul_factorization_nonneg hφ ℓ) U U' h_arg_1029

theorem subobject_comparison_sup_le (hφ : 0 ≤ φ) (h : S.A.GeneratedSublattice U) (h' : S.A.GeneratedSublattice U') : S.subobject_comparison_value m φ (U ⊔ U') h_arg_1029 ≤
    S.subobject_comparison_value m φ U h_arg_1029 + S.subobject_comparison_value m φ U' h_arg_1029 + ∑ ℓ ∈ ultrametric_theta_torsion_criterion m, Real.log ℓ * S.A.prime_local_discrepancy ℓ U U' := by
  simp only [subobject_comparison_value, ← Finset.sum_add_distrib, ← mul_add]
  exact sum_log_block_bounds_le fun ℓ => FinitePrimeBounds_1.pair_weight_sup_left_le ℓ S.d (mul_factorization_nonneg hφ ℓ) h h' h_arg_1029

theorem subobject_comparison_inf_le (hφ : 0 ≤ φ) (h : S.A.GeneratedSublattice U) (h' : S.A.GeneratedSublattice U') : S.subobject_comparison_value m φ h_arg_1029 (U ⊓ U') ≤
    S.subobject_comparison_value m φ h_arg_1029 U + S.subobject_comparison_value m φ h_arg_1029 U' + ∑ ℓ ∈ ultrametric_theta_torsion_criterion m, Real.log ℓ * S.A.prime_local_discrepancy ℓ U U' := by
  simp only [subobject_comparison_value, ← Finset.sum_add_distrib, ← mul_add]
  exact sum_log_block_bounds_le fun ℓ => FinitePrimeBounds_1.pair_weight_inf_right_le ℓ S.d (mul_factorization_nonneg hφ ℓ) h h' h_arg_1029

theorem log_rel_sub_comparison_le_prime_sum (hφ : 0 ≤ φ) (h : S.A.GeneratedSublattice U) (h' : S.A.GeneratedSublattice U') :
    Real.log m * φ * rel U U' - S.subobject_comparison_value m φ U U' ≤
      ∑ ℓ ∈ ultrametric_theta_torsion_criterion m, Real.log ℓ * S.A.prime_local_discrepancy ℓ U U' := by
  rw [sum_log_prime_factorization, subobject_comparison_value, sub_le_iff_le_add, ← Finset.sum_add_distrib]
  simp only [← mul_add]
  exact sum_log_block_bounds_le fun ℓ =>
    (FinitePrimeBounds_1.mul_rel_le_pair_weight_add_discrepancy ℓ S.d (mul_factorization_nonneg hφ ℓ) h h').trans_eq (add_comm _ _)

theorem prime_discrepancy_le_tsum (h : S.A.GeneratedSublattice U) (h' : S.A.GeneratedSublattice U') (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, Real.log ℓ * S.A.prime_local_discrepancy ℓ U U' ≤
      ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.prime_local_discrepancy ℓ U U' :=
  (FinitePrimeBounds_1.summable_log_prime_discrepancy S.d h h').sum_le_tsum s fun _ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

private theorem sum_log_rel_sub_comparison_bound (h : S.A.GeneratedSublattice U) (h' : S.A.GeneratedSublattice U') {ι : Type} [Fintype ι]
    {m : ι → ℕ} {φ : ι → ℝ} (hφ : ∀ f, 0 ≤ φ f)
    (hm : Pairwise fun f f' => Nat.Coprime (m f) (m f')) :
    ∑ f, (Real.log (m f) * φ f * rel U U' - S.subobject_comparison_value (m f) (φ f) U U') ≤
      ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.prime_local_discrepancy ℓ U U' := by
  classical
  have disjoint_span_image_1 : Set.PairwiseDisjoint (↑(Finset.univ : Finset ι)) fun f => ultrametric_theta_torsion_criterion (m f) :=
    fun f _ f' _ ne => Finset.disjoint_left.2 fun _ hf hf' => Finset.disjoint_left.1
      (hm ne).disjoint_primeFactors (Finset.mem_subtype.1 hf) (Finset.mem_subtype.1 hf')
  refine (Finset.sum_le_sum fun f _ => log_rel_sub_comparison_le_prime_sum (hφ f) h h').trans ?_
  rw [← Finset.sum_biUnion disjoint_span_image_1]
  exact prime_discrepancy_le_tsum h h' _

end Index

private theorem weight_pos_and_ratio_ge : ∀ᶠ i in (R.U : Filter ℕ), 0 < (S.lam i : ℝ) * R.J i :=
  S.eventually_one_le_scales.mono fun _ h => by nlinarith [h.1, h.2]

private theorem mul_lambda_nonneg (hg : 0 ≤ g) (i : ℕ) : 0 ≤ g * S.lam i :=
  mul_nonneg hg (Nat.cast_nonneg _)

private theorem le_of_scaled_limits {f f' : ℕ → ℝ} {a a' : ℝ}
    (h : Tendsto (fun i => f i / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 a))
    (h' : Tendsto (fun i => f' i / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 a'))
    (le : ∀ᶠ i in (R.U : Filter ℕ), f i ≤ f' i) : a ≤ a' :=
  le_of_tendsto_of_tendsto h h' ((le.and (weight_pos_and_ratio_ge (S := S))).mono fun _ hi =>
    div_le_div_of_nonneg_right hi.1 hi.2.le)

private theorem limit_comparison_of_tendsto (hu : (PadicComplexValuation.fin u).AffineRelationSystem R) (g : ℝ) (T T' : S.IteratedIdealBounds) :
    Tendsto (fun i => Real.log (u i) * (g * S.lam i) * rel (T i) (T' i) / (S.lam i * R.J i))
      (R.U : Filter ℕ) (𝓝 ((PadicComplexValuation.fin u).depth R * g * rel (S.exists_multiple_of_eigenvalue_mem T) (S.exists_multiple_of_eigenvalue_mem T'))) := by
  refine ((hu.tendsto_log_ratio_and_depth_nonneg.mul_const g).mul (S.exists_adic_ultraproduct_field.tendsto_rel_zero_of_map T T')).congr' ?_
  filter_upwards [weight_pos_and_ratio_ge (S := S)] with i hi
  have : (S.lam i : ℝ) ≠ 0 := fun e => by simp [e] at hi
  have : R.J i ≠ 0 := fun e => by simp [e] at hi
  simp only [PadicComplexValuation.u]
  field_simp

theorem tendsto_normalized_coefficient_sum (hu : (PadicComplexValuation.fin u).AffineRelationSystem R) (hg : 0 ≤ g) (T T' : S.IteratedIdealBounds) : Tendsto
    (fun i => S.subobject_comparison_value (u i) (g * S.lam i) (T i) (T' i) / (S.lam i * R.J i)) (R.U : Filter ℕ)
      (𝓝 (S.sum_nat_abs_coeff_le u g T T')) := by
  set b := (PadicComplexValuation.fin u).depth R * g * rel (S.exists_multiple_of_eigenvalue_mem T) (S.exists_multiple_of_eigenvalue_mem T')
  refine tendsto_ultrafilter_of_bounded_1 R.U (C := |b| + 1) ?_
  filter_upwards [weight_pos_and_ratio_ge (S := S), (limit_comparison_of_tendsto hu g T T').eventually (gt_mem_nhds
    (show b < |b| + 1 by linarith [le_abs_self b]))] with i hi hb
  rw [abs_of_nonneg (div_nonneg subobject_comparison_nonneg hi.le)]
  exact (div_le_div_of_nonneg_right (divisible_coordinate_bound (mul_lambda_nonneg hg i)) hi.le).trans hb.le

theorem exponential_scale_bound (hu : (PadicComplexValuation.fin u).AffineRelationSystem R) (hg : 0 ≤ g) (T T' : S.IteratedIdealBounds) :
    S.sum_nat_abs_coeff_le u g T T' ≤ (PadicComplexValuation.fin u).depth R * g * rel (S.exists_multiple_of_eigenvalue_mem T) (S.exists_multiple_of_eigenvalue_mem T') :=
  le_of_scaled_limits (tendsto_normalized_coefficient_sum hu hg T T') (limit_comparison_of_tendsto hu g T T')
    (.of_forall fun i => divisible_coordinate_bound (mul_lambda_nonneg hg i))

theorem coefficient_bound_triangle (hu : (PadicComplexValuation.fin u).AffineRelationSystem R) (hg : 0 ≤ g) (T T' T'' : S.IteratedIdealBounds) :
    S.sum_nat_abs_coeff_le u g T T'' ≤ S.sum_nat_abs_coeff_le u g T T' + S.sum_nat_abs_coeff_le u g T' T'' :=
  le_of_scaled_limits (tendsto_normalized_coefficient_sum hu hg T T'') (by
    simpa only [add_div] using (tendsto_normalized_coefficient_sum hu hg T T').add (tendsto_normalized_coefficient_sum hu hg T' T''))
    (.of_forall fun i => subobject_comparison_triangle (mul_lambda_nonneg hg i))

theorem coeff_bound_independent_of_basis (hu : (PadicComplexValuation.fin u).AffineRelationSystem R) (hg : 0 ≤ g) {V V' : S.IteratedIdealBounds} (e : S.exists_multiple_of_eigenvalue_mem T = S.exists_multiple_of_eigenvalue_mem V)
    (e' : S.exists_multiple_of_eigenvalue_mem T' = S.exists_multiple_of_eigenvalue_mem V') : S.sum_nat_abs_coeff_le u g T T' = S.sum_nat_abs_coeff_le u g V V' := by
  have zero : ∀ {W W'}, S.exists_multiple_of_eigenvalue_mem W = S.exists_multiple_of_eigenvalue_mem W' → S.sum_nat_abs_coeff_le u g W W' = 0 := fun e =>
    le_antisymm ((exponential_scale_bound hu hg _ _).trans_eq (by simp [e, rel])) <| ge_of_tendsto
      (tendsto_normalized_coefficient_sum hu hg _ _) ((weight_pos_and_ratio_ge (S := S)).mono fun _ hi => div_nonneg subobject_comparison_nonneg hi.le)
  have := coefficient_bound_triangle hu hg T V T'; have := coefficient_bound_triangle hu hg V V' T'
  have := coefficient_bound_triangle hu hg V T V'; have := coefficient_bound_triangle hu hg T T' V'
  linarith [zero e, zero e', zero e.symm, zero e'.symm]

theorem IsTerm.coefficient_bound_sup_left (h : S.IsTerm T) (h' : S.IsTerm T') (hu : (PadicComplexValuation.fin u).AffineRelationSystem R) (hg : 0 ≤ g) (V : S.IteratedIdealBounds) :
    S.sum_nat_abs_coeff_le u g (T ⊔ T') V ≤ S.sum_nat_abs_coeff_le u g T V + S.sum_nat_abs_coeff_le u g T' V + S.exists_padic_embedding T T' :=
  le_of_scaled_limits (tendsto_normalized_coefficient_sum hu hg (T ⊔ T') V) (by simpa only [add_div] using
    ((tendsto_normalized_coefficient_sum hu hg T V).add (tendsto_normalized_coefficient_sum hu hg T' V)).add (h.tendsto_prime_pair_sum h'))
    (.of_forall fun i => (subobject_comparison_sup_le (mul_lambda_nonneg hg i) (h.word i) (h'.word i)).trans
      (add_le_add le_rfl (prime_discrepancy_le_tsum (h.word i) (h'.word i) _)))

theorem IsTerm.coefficient_bound_sup_right (h : S.IsTerm T) (h' : S.IsTerm T') (hu : (PadicComplexValuation.fin u).AffineRelationSystem R) (hg : 0 ≤ g) (V : S.IteratedIdealBounds) :
    S.sum_nat_abs_coeff_le u g V (T ⊓ T') ≤ S.sum_nat_abs_coeff_le u g V T + S.sum_nat_abs_coeff_le u g V T' + S.exists_padic_embedding T T' :=
  le_of_scaled_limits (tendsto_normalized_coefficient_sum hu hg V (T ⊓ T')) (by simpa only [add_div] using
    ((tendsto_normalized_coefficient_sum hu hg V T).add (tendsto_normalized_coefficient_sum hu hg V T')).add (h.tendsto_prime_pair_sum h'))
    (.of_forall fun i => (subobject_comparison_inf_le (mul_lambda_nonneg hg i) (h.word i) (h'.word i)).trans
      (add_le_add le_rfl (prime_discrepancy_le_tsum (h.word i) (h'.word i) _)))

theorem IsTerm.coprime_places_sum_bound (h : S.IsTerm T) (h' : S.IsTerm T') {ι : Type} [Fintype ι] {u : ι → ℕ → ℕ}
    {g : ι → ℝ} (hu : ∀ f, (PadicComplexValuation.fin (u f)).AffineRelationSystem R ∧ 0 ≤ g f)
    (hd : Pairwise fun f f' => (PadicComplexValuation.fin (u f)).places_coprime R (.fin (u f'))) :
    ∑ f, ((PadicComplexValuation.fin (u f)).depth R * g f * rel (S.exists_multiple_of_eigenvalue_mem T) (S.exists_multiple_of_eigenvalue_mem T') - S.sum_nat_abs_coeff_le (u f) (g f) T T') ≤
      S.exists_padic_embedding T T' := by
  have eventually_distance_bound_of_rationality : ∀ᶠ i in (R.U : Filter ℕ), ∀ f f', f ≠ f' → Nat.Coprime (u f i) (u f' i) :=
    eventually_all.2 fun f => eventually_all.2 fun f' => by
      by_cases e : f = f'
      · exact .of_forall fun _ ne => absurd e ne
      · exact (hd e : ∀ᶠ i in (R.U : Filter ℕ), _).mono fun _ hi _ => hi
  exact le_of_scaled_limits (S := S) (by
      simpa only [Finset.sum_div, sub_div] using tendsto_finsetSum _ fun f _ =>
        (limit_comparison_of_tendsto (hu f).1 (g f) T T').sub (tendsto_normalized_coefficient_sum (hu f).1 (hu f).2 T T'))
    (h.tendsto_prime_pair_sum h') (eventually_distance_bound_of_rationality.mono fun i hi => sum_log_rel_sub_comparison_bound (h.word i) (h'.word i)
      (fun f => mul_lambda_nonneg (hu f).2 i) fun _ _ ne => hi _ _ ne)

end ResidueDerivationData
end Ari_102.number_field_zeta_condition
