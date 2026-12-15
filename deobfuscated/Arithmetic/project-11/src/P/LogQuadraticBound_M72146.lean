import P.StepValuationDifferenceBound_M88351
import P.UltrascaleBounds_M74046
import P.FilteredGeneratorVanishing_M46515
import P.LargeParameterBoundAdd_M40161
import P.IntegralFactorOfCommutingTransform_M78307

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds_1.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)
open Ari_102.Pri_101 (BoundedLatticePairs)
open Ari_102.Pri_101.prime_power_bound_condition (matrix_list_prod_bound)

private theorem controlled_product_bound {L : Type*} [Lattice L] [Con_101 L] (a a' b b' : L) :
    Con_101.is_term_conditional_prod (a ⊔ a') (b ⊔ b') ≤ Con_101.is_term_conditional_prod a b + Con_101.is_term_conditional_prod a' b' := by
  have right := Con_101.join_contraction a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [Con_101.symm_rel_triangle (a ⊔ a') (b ⊔ a') (b ⊔ b'), Con_101.join_contraction a b a']

private theorem lattice_inf_bound {L : Type*} [Lattice L] [Con_101 L] (a a' b b' : L) :
    Con_101.is_term_conditional_prod (a ⊓ a') (b ⊓ b') ≤ Con_101.is_term_conditional_prod a b + Con_101.is_term_conditional_prod a' b' := by
  have right := Con_101.controlled_product_inf_le_1 a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [Con_101.symm_rel_triangle (a ⊓ a') (b ⊓ a') (b ⊓ b'), Con_101.controlled_product_inf_le_1 a b a']

private theorem scaled_error_le_mu {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {K : LevelParameters d n}
    (h : K.LargeParameterBounds) {c c' : ℕ} (hc : c + c' ≤ K.Q ^ 9) :
    2 * (((c : ℝ) + c') * K.D₀) / (1 / (K.Q : ℝ) ^ 60) ≤ K.μ := by
  have hc' : (c : ℝ) + c' ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hc
  have h_loc_3928 := h.hundred_mul_pow_le_pow (i := 9) (j := 20) (by norm_num)
  have hQ := h.q_pow_pos 60
  have hη : K.level.η * K.μ ≤ K.μ / (K.Q : ℝ) ^ 60 := by
    rw [div_eq_mul_one_div, mul_comm K.μ]
    exact mul_le_mul_of_nonneg_right h.trace.2 h.first_scale_nonneg
  have hμ : (K.Q : ℝ) ^ 20 * K.D₀ * (K.Q : ℝ) ^ 60 ≤ K.μ :=
    (le_div_iff₀ hQ).1 (h.prime_density_constant.2.2.trans hη)
  have h2 : 2 * (((c : ℝ) + c') * K.D₀) ≤ (K.Q : ℝ) ^ 20 * K.D₀ := by
    nlinarith [h.base_constant_pos, h.q_pow_pos 9]
  rw [div_div_eq_mul_div, div_one]
  exact (mul_le_mul_of_nonneg_right h2 hQ.le).trans hμ

namespace PrimeTestData
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelParameters d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : PrimeTestData K dep τ}

theorem period_derivation_condition.mono (h : K.LargeParameterBounds) (hs : BoundedGeneratorDepths K dep τ) {T : A.M.Sub Unit}
    {U : place_family A n (NormalizedWeightCoordinates dep)} {ϱ h_loc_11591 : ℝ} {c c' : ℕ} (hT : a.period_derivation_condition T U ϱ c)
    (h_loc_1054 : ϱ ≤ h_loc_11591) (hc : c ≤ c') : a.period_derivation_condition T U h_loc_11591 c' := by
  obtain ⟨-, -, -, -, -, -, -, hmono, -⟩ := residue_bound_1
  obtain ⟨h_loc_22979, polynomial_bound_transform, affine_combination_mem_target⟩ := hT
  have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
  exact ⟨h_loc_22979, polynomial_bound_transform.trans (mul_le_mul_of_nonneg_right hc' h.base_constant_pos.le),
    hmono K.level _ _ _ _ affine_combination_mem_target (mul_le_mul_of_nonneg_right hc' h.first_scale_nonneg)
      fun P _ hP => ⟨hP.1, fun E hE => (hP.2 E hE).trans h_loc_1054⟩⟩

private theorem period_derivation_condition.period_derivation_sup (h : K.LargeParameterBounds) {T T' : A.M.Sub Unit}
    {U U' : place_family A n (NormalizedWeightCoordinates dep)} {ϱ h_loc_11591 : ℝ} {c c' : ℕ} (hT : a.period_derivation_condition T U ϱ c)
    (hT' : a.period_derivation_condition T' U' h_loc_11591 c') (hc : c + c' ≤ K.Q ^ 9) :
    a.period_derivation_condition (T ⊔ T') (fun P E => U P E ⊔ U' P E) (ϱ + h_loc_11591 + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1) ∧
      a.period_derivation_condition (T ⊓ T') (fun P E => U P E ⊓ U' P E) (ϱ + h_loc_11591 + 1 / (K.Q : ℝ) ^ 60)
        (c + c' + 1) := by
  obtain ⟨-, -, -, -, -, -, -, hmono, hand, -, -, -, hsum, -⟩ := residue_bound_1
  obtain ⟨-, -, hI, -, -, -, -, hR, -⟩ := PrimeIndexedFamilies.prime_finset_principle
  obtain ⟨h_loc_22979, polynomial_bound_transform, affine_combination_mem_target⟩ := hT
  obtain ⟨h_arg_5538, h_arg_12564, h_arg_1416⟩ := hT'
  obtain ⟨-, hi, h_arg_1548, h_loc_7302⟩ := hI A d T T' h_loc_22979 h_arg_5538
  have hD := h.base_constant_pos
  have h_loc_20176 : ∀ s : Finset Nat.Primes,
      ∑ P ∈ s, A.prime_local_discrepancy P T T' * Real.log (P : ℕ) ≤ ((c : ℝ) + c') * K.D₀ := by
    intro s
    have le : ∑ P ∈ s, Real.log (P : ℕ) * A.prime_local_discrepancy P T T' ≤
        ∑' P : Nat.Primes, Real.log (P : ℕ) * A.prime_local_discrepancy P T T' :=
      (Ari_102.FinitePrimeBounds_1.summable_log_prime_discrepancy d h_loc_22979 h_arg_5538).sum_le_tsum s
        fun P _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    unfold PrimeIndexedFamilies.rational_place_distance at hi
    simp only [mul_comm (A.prime_local_discrepancy _ T T')]
    linarith
  have power_series_ideal_1 := hsum K.level (fun P => A.prime_local_discrepancy P T T') _ (1 / (K.Q : ℝ) ^ 60)
    (fun _ => ENNReal.toReal_nonneg) (by have := h.q_pow_pos 60; positivity) h_loc_20176
  have h_loc_43 := hand K.level _ _ _ _ (hand K.level _ _ _ _ affine_combination_mem_target h_arg_1416) power_series_ideal_1
  have h_loc_18314 : (c : ℝ) * K.μ + c' * K.μ + 2 * (((c : ℝ) + c') * K.D₀) / (1 / (K.Q : ℝ) ^ 60) ≤
      ((c + c' + 1 : ℕ) : ℝ) * K.μ := by
    push_cast; linarith [scaled_error_le_mu h hc]
  refine ⟨⟨DenseRationalPlaceSystem.generated_sublattice_sup h_loc_22979 h_arg_5538, ?_, hmono K.level _ _ _ _ h_loc_43 h_loc_18314
      fun P _ hP => ⟨hP.1.1.1, fun E hE => ?_⟩⟩,
    ⟨DenseRationalPlaceSystem.generated_sublattice_inf h_loc_22979 h_arg_5538, ?_, hmono K.level _ _ _ _ h_loc_43 h_loc_18314
      fun P _ hP => ⟨hP.1.1.1, fun E hE => ?_⟩⟩⟩
  · push_cast; linarith
  · linarith [(hR A d P T T' h_loc_22979 h_arg_5538).1, controlled_product_bound (A.red P T) (A.red P T') (U P E) (U' P E),
      Con_101.symm_rel_triangle (A.red P (T ⊔ T')) (A.red P T ⊔ A.red P T') (U P E ⊔ U' P E),
      hP.1.1.2 E hE, hP.1.2.2 E hE, hP.2]
  · push_cast; linarith
  · linarith [(hR A d P T T' h_loc_22979 h_arg_5538).2, lattice_inf_bound (A.red P T) (A.red P T') (U P E) (U' P E),
      Con_101.symm_rel_triangle (A.red P (T ⊓ T')) (A.red P T ⊓ A.red P T') (U P E ⊓ U' P E),
      hP.1.1.2 E hE, hP.1.2.2 E hE, hP.2]

theorem period_derivation_condition.ana_100 (h : K.LargeParameterBounds) (hs : BoundedGeneratorDepths K dep τ) {T T' : A.M.Sub Unit}
    {U U' : place_family A n (NormalizedWeightCoordinates dep)} {ϱ h_loc_11591 : ℝ} {c c' : ℕ} (hT : a.period_derivation_condition T U ϱ c)
    (hT' : a.period_derivation_condition T' U' h_loc_11591 c') (hc : c + c' ≤ K.Q ^ 9) :
    a.period_derivation_condition (T ⊔ T') (fun P E => U P E ⊔ U' P E) (ϱ + h_loc_11591 + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1) :=
  (hT.period_derivation_sup h hT' hc).1

theorem period_derivation_condition.log_quadratic_bound (h : K.LargeParameterBounds) (hs : BoundedGeneratorDepths K dep τ) {T T' : A.M.Sub Unit}
    {U U' : place_family A n (NormalizedWeightCoordinates dep)} {ϱ h_loc_11591 : ℝ} {c c' : ℕ} (hT : a.period_derivation_condition T U ϱ c)
    (hT' : a.period_derivation_condition T' U' h_loc_11591 c') (hc : c + c' ≤ K.Q ^ 9) :
    a.period_derivation_condition (T ⊓ T') (fun P E => U P E ⊓ U' P E) (ϱ + h_loc_11591 + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1) :=
  (hT.period_derivation_sup h hT' hc).2

private theorem period_derivation_condition.product_derivation_condition (h : K.LargeParameterBounds) (hs : BoundedGeneratorDepths K dep τ) {α : Type}
    (f : α → A.M.Sub Unit) (U : α → place_family A n (NormalizedWeightCoordinates dep)) (ϱ : ℝ) (c : ℕ) (x : BoundedLatticePairs α)
    (hx : x.box_parametrization_principle fun i => a.period_derivation_condition (f i) (U i) ϱ c) (hw : matrix_list_prod_bound x * (c + 1) ≤ K.Q ^ 9) :
    a.period_derivation_condition (x.eval f) (fun P E => x.eval fun i => U i P E)
      (matrix_list_prod_bound x * ϱ + ((matrix_list_prod_bound x : ℝ) - 1) * (1 / (K.Q : ℝ) ^ 60)) (matrix_list_prod_bound x * (c + 1) - 1) := by
  induction x with
  | atom i => exact period_derivation_condition.mono h hs hx (by simp [matrix_list_prod_bound]) (by simp [matrix_list_prod_bound])
  | sup x y ihx ihy | inf x y ihx ihy =>
    have hwx := Nat.mul_le_mul_right (c + 1) (Pri_101.prime_power_bound_condition.one_le_list_prod_bound x)
    have hwy := Nat.mul_le_mul_right (c + 1) (Pri_101.prime_power_bound_condition.one_le_list_prod_bound y)
    change (matrix_list_prod_bound x + matrix_list_prod_bound y) * (c + 1) ≤ _ at hw
    rw [add_mul] at hw
    have hXY := (ihx hx.1 (by omega)).period_derivation_sup h (ihy hx.2 (by omega)) (by omega)
    first
    | refine hXY.1.mono h hs (le_of_eq ?_) (le_of_eq ?_)
    | refine hXY.2.mono h hs (le_of_eq ?_) (le_of_eq ?_)
    · simp only [matrix_list_prod_bound]; push_cast; ring
    · simp only [matrix_list_prod_bound]; rw [add_mul]; omega

theorem period_derivation_condition.eval (h : K.LargeParameterBounds) (hs : BoundedGeneratorDepths K dep τ) {α : Type}
    (f : α → A.M.Sub Unit) (U : α → place_family A n (NormalizedWeightCoordinates dep)) (ϱ : ℝ) (c : ℕ) (x : BoundedLatticePairs α)
    (hx : x.box_parametrization_principle fun i => a.period_derivation_condition (f i) (U i) ϱ c) (hw : matrix_list_prod_bound x * (c + 1) ≤ K.Q ^ 9) :
    a.period_derivation_condition (x.eval f) (fun P E => x.eval fun i => U i P E)
      (matrix_list_prod_bound x * (ϱ + 1 / (K.Q : ℝ) ^ 60)) (matrix_list_prod_bound x * (c + 1)) := by
  refine (period_derivation_condition.product_derivation_condition h hs f U ϱ c x hx hw).mono h hs ?_ (Nat.sub_le _ _)
  have : (1 : ℝ) ≤ matrix_list_prod_bound x := by exact_mod_cast Pri_101.prime_power_bound_condition.one_le_list_prod_bound x
  have : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 60 := by positivity
  nlinarith

theorem period_derivation_condition.controlled_product_of_add_le (h : K.LargeParameterBounds) (hs : BoundedGeneratorDepths K dep τ)
    {T T' : A.M.Sub Unit} {U : place_family A n (NormalizedWeightCoordinates dep)} {ϱ h_loc_11591 : ℝ} {c c' : ℕ}
    (hT : a.period_derivation_condition T U ϱ c) (hT' : a.period_derivation_condition T' U h_loc_11591 c') (hc : c + c' ≤ K.Q ^ 9) :
    Con_101.is_term_conditional_prod T T' ≤ 2 * (ϱ + h_loc_11591 + 1 / (K.Q : ℝ) ^ 60) := by
  obtain ⟨⟨-, -, B₁, hB₁, h₁⟩, ⟨-, -, B₂, hB₂, h₂⟩⟩ := hT.period_derivation_sup h hT' hc
  obtain ⟨B₃, h_loc_708, h₃⟩ := (LevelParameters.smooth_homogeneous_pair (Z' := a.frame) h 1 a.finite_index_condition_3 (fun α => (a.size α).2)
    (coordinate_card_bounds h hs).2.2).2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hmono, -⟩ :=
    auxiliary_arithmetic_condition_holds
  have h2 : ((c + c' + 1 : ℕ) : ℝ) * 2 ≤ (K.Q : ℝ) ^ 60 := by
    have := h.hundred_mul_pow_le_pow_1 (i := 9) (j := 60) (by norm_num)
    have := h.one_le_scale_pow 9
    exact_mod_cast (by omega : (c + c' + 1) * 2 ≤ K.Q ^ 60)
  obtain ⟨P, h_loc_19122, h_loc_24806⟩ : ∃ P ∈ K.level.finite_place_sum_bound, P ∉ B₁ ∪ B₂ ∪ B₃ := by
    by_contra! eva_108
    have hcard : (K.level.finite_place_sum_bound.card : ℝ) ≤ B₁.card + B₂.card + B₃.card := by
      have := (Finset.card_le_card fun P hP => eva_108 P hP).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      exact_mod_cast this
    linarith [h.log_terms_le_fractional_powers, mul_le_mul_of_nonneg_right h2 h.first_scale_nonneg]
  obtain ⟨E, hE⟩ := h₃ P h_loc_19122 fun hB => h_loc_24806 (by simp [hB])
  have hle_121 := hmono ((P : ℕ) ^ n) a.frame E (10 * K.π) (90 * K.π) hE (by linarith [h.analytic_component_size.1])
  have hd₁ := (h₁ P h_loc_19122 fun hB => h_loc_24806 (by simp [hB])).2 E hle_121
  have hd₂ := (h₂ P h_loc_19122 fun hB => h_loc_24806 (by simp [hB])).2 E hle_121
  simp only [sup_idem, inf_idem] at hd₁ hd₂
  have v₁ := Con_101.abs_val_sub_le_controlled_product (A.red P (T ⊔ T')) (U P E)
  have v₂ := Con_101.abs_val_sub_le_controlled_product (A.red P (T ⊓ T')) (U P E)
  rw [show Con_101.val (A.red P (T ⊔ T')) = Con_101.val (T ⊔ T') from A.eventually_exists_bounded_ratio_multiplier_1 P _, abs_le] at v₁
  rw [show Con_101.val (A.red P (T ⊓ T')) = Con_101.val (T ⊓ T') from A.eventually_exists_bounded_ratio_multiplier_1 P _, abs_le] at v₂
  change Con_101.val (T ⊔ T') - Con_101.val (T ⊓ T') ≤ _
  linarith [v₁.1, v₁.2, v₂.1, v₂.2]

private theorem WeightedLevelRepresentation.weighted_residue_condition_smul (h : K.LargeParameterBounds) (V : a.WeightedLevelRepresentation) {g : configuration_permutation_subgroup} {z : ι → ℤ}
    {s t : FilteredNilpotentGenerators dep → ℝ≥0} (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1)
    (hoff : residue_family_comparison_1 (permute_configuration_1 g a.frame) (G.exists_fraction_of_adjoin_eq dep z a.frame) K.π) :
    K.weighted_residue_condition_1 (G.exists_fraction_of_adjoin_eq dep z a.frame) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.rep s t)
      ((1 : ℕ) * K.number_field_rank_parameter 52) 90 1 := by
  have := (((V.rep_spec s t hst).2.1.smul h g a.finite_index_condition_3.1).residue_condition_of_succ (i := 99) h hoff).mono h
    (h.log_scale_antitone (by norm_num : 52 ≤ 60)) (by norm_num : 90 ≤ 99) le_rfl
  simpa using this

private theorem WeightedLevelRepresentation.weighted_residue_condition_of_bounded_depth (h : K.LargeParameterBounds) (hs : BoundedGeneratorDepths K dep τ)
    (V : a.WeightedLevelRepresentation) {g : configuration_permutation_subgroup} {z : ι → ℤ} {s t : FilteredNilpotentGenerators dep → ℝ≥0} (l : ℤ) (hw : filtration_weight_comparison s t)
    (hy : K.weighted_residue_condition_1 (G.exists_fraction_of_adjoin_eq dep z a.frame) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.rep s t)
      ((1 : ℕ) * K.number_field_rank_parameter 52) 90 1) :
    a.period_derivation_condition (PrimeCounting_1.permute_subspace A g ((V.rep s t).step l)) (a.normalized_weight_vector z s t l) (1 / (K.Q : ℝ)
        ^ 32) 3 :=
  (a.weighted_residue_of_bounded_depth h hs 1 1 z s t (g • V.rep s t) l l 0 one_pos hw hy (by simp)).mono h hs
    (by simp) le_rfl

theorem WeightedLevelRepresentation.period_derivation_of_frame (h : K.LargeParameterBounds) (hs : BoundedGeneratorDepths K dep τ) (V : a.WeightedLevelRepresentation)
    (g : configuration_permutation_subgroup) (z : ι → ℤ) (s t : FilteredNilpotentGenerators dep → ℝ≥0) (l : ℤ) (hw : filtration_weight_comparison s t)
    (hoff : residue_family_comparison_1 (permute_configuration_1 g a.frame) (G.exists_fraction_of_adjoin_eq dep z a.frame) K.π) :
    a.period_derivation_condition (PrimeCounting_1.permute_subspace A g ((V.rep s t).step l)) (a.normalized_weight_vector z s t l) (1 / (K.Q : ℝ)
        ^ 32) 3 ∧
      (s ≤ t → a.period_derivation_condition (PrimeCounting_1.permute_subspace A g ((V.rep s t).step l)) (a.normalized_weight_vector 0 s t l)
        (1 / (K.Q : ℝ) ^ 32) 3) := by
  have hy := V.weighted_residue_condition_smul h hw.1 hoff
  refine ⟨V.weighted_residue_condition_of_bounded_depth h hs l hw hy, fun hle => V.weighted_residue_condition_of_bounded_depth h hs l hw ?_⟩
  exact (LevelParameters.filtered_generator_vanishing _ 0 s t _ _ _ _ _ fun β => Or.inr rfl).2
    ((LevelParameters.filtered_generator_vanishing _ z s t _ _ _ _ _ fun β => Or.inl (hle β)).1 hy)

theorem WeightedLevelRepresentation.period_derivation_of_large_parameters (h : K.LargeParameterBounds) (hs : BoundedGeneratorDepths K dep τ) (V : a.WeightedLevelRepresentation)
    (x : G.WeightedResidueData dep (ι → ℤ)) (hx : a.weighted_residue_condition x) :
    a.period_derivation_condition (V.weighted_residue_subobject x) (V.normalized_residue_coordinates x) (1 / (K.Q : ℝ) ^ 32) 3 ∧
      a.period_derivation_condition (V.weighted_residue_subobject x) (a.normalized_weight_vector x.y x.s x.t (x.β * K.prime_sum_constant_2)) (5 / (K.Q : ℝ) ^ 4)
        3 := by
  have hoff := a.unimodular_lift_house_bound x.y hx.1
  refine ⟨(V.period_derivation_of_frame h hs _ x.y x.s x.t _ hx.2 hoff).1, ?_⟩
  have h_mem_156 := V.level_bounds x.s x.t x.β
  have hl : |((V.level x.s x.t x.β : ℤ) : ℝ) / ((1 : ℕ) : ℝ) - x.β * K.prime_sum_constant_2| ≤
      2 * K.number_field_rank_parameter 4 := by
    rw [Nat.cast_one, div_one, abs_le]
    constructor <;> linarith [h_mem_156.1, h_mem_156.2]
  have hT := a.weighted_residue_of_bounded_depth h hs 1 1 x.y x.s x.t _ _ _ _ one_pos hx.2
    (V.weighted_residue_condition_smul h hx.2.1 hoff) hl
  refine hT.mono h hs ?_ le_rfl
  have e : 2 * (2 * K.number_field_rank_parameter 4) / K.prime_sum_constant = 4 / (K.Q : ℝ) ^ 4 := by
    rw [LevelParameters.log_bound_eq_prime_sum_div_pow]
    field_simp [h.prime_constant_pos.ne', (h.q_pow_pos 4).ne']
    ring
  have h32 : 1 / (K.Q : ℝ) ^ 32 ≤ 1 / (K.Q : ℝ) ^ 4 :=
    one_div_le_one_div_of_le (h.q_pow_pos 4) (h.scale_pow_mono (by norm_num))
  rw [e]
  linarith [show 1 / (K.Q : ℝ) ^ 4 + 4 / (K.Q : ℝ) ^ 4 = 5 / (K.Q : ℝ) ^ 4 by ring]

end PrimeTestData

end ExplicitBounds_1.RationalUltrascale
