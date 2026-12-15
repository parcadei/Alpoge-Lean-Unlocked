import P.ExistsBranchedFibersAndPullback_M09762
import P.BaseChangeOfCompatibleMaps_M87489
import P.ExistsAevalCompatibleSpecialization_M23457
import P.ExistsPrimeLeOfDerivativeDetNotMem_M31542
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace AlgebraicCoordinates_1.admissible_local_sections.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open E291425 (base_field GeneratedDegreeBound CommonFormallyEtaleHypersurfaceChart)
open AlgebraicCoordinates_1.MarkedFrame (GeneratedFunctionAlgebra filtered_span_condition TorusCoordinateRealization)
open scoped Classical
variable {δ : ℕ} (S : UltrafilterSpecialization δ) {f : E291425.DifferentialLieComparison S.extended_coordinate_values 2}
def zpow_mul_mem_padic_int_iff (n : ℕ) (j : ℤ) : ℕ := (S.d n).C.e (S.norm_kronecker_eq_mul n j)
def relation_witness_row (n : ℕ) (j : ℤ) : AlgebraicCoordinates_1.DifferentialLieComparison base_field 1 (zpow_mul_mem_padic_int_iff S n j) := ((S.d n).C.φ (S.norm_kronecker_eq_mul n j)).map (S.d n).σ
theorem con_101 (hf : S.differential_comparison_condition f) (j : ℤ) : ∀ᶠ n in root_coroot_span, 0 < zpow_mul_mem_padic_int_iff S n j ∧ zpow_mul_mem_padic_int_iff S n j ≤ δ ^ 2 ∧ zpow_mul_mem_padic_int_iff S n j * S.m n (j + 1) = δ * S.m n j ∧
    ∃ c : base_field, c ≠ 0 ∧ ∀ i, bind₁ (relation_witness_row S n j).F (S.ι n (j + 1) i) = C c * bind₁ (S.ι n j) (S.smooth_mollifier_commutator_deriv_bound n (f.F i)) := by
  filter_upwards [S.index_add_and_le_double j 1, hf.2] with n ⟨_, l1, exists_square_decomposition_of_quartic⟩ b
  rw [Nat.cast_one] at l1
  obtain ⟨s1, s2, -, c, mul_vec_eq_zero_of_det_ne_zero⟩ := (S.d n).C.step (S.norm_kronecker_eq_mul n j) (by omega)
  rw [← l1] at s1 mul_vec_eq_zero_of_det_ne_zero
  have e0 : 0 < zpow_mul_mem_padic_int_iff S n j := Nat.pos_of_ne_zero fun z => (Nat.mul_pos (two_pos.trans_le S.two) (S.thi_100 n j).localized_indicator_weight_sub_eq).ne'
    (s1.symm.trans (mul_eq_zero_of_left z _))
  have k : ∀ i, bind₁ (relation_witness_row S n j).F (S.ι n (j + 1) i) = C ((S.d n).σ c) * bind₁ (S.ι n j) (S.smooth_mollifier_commutator_deriv_bound n (f.F i)) := fun i => by
    have := congrArg (map (S.d n).σ) (mul_vec_eq_zero_of_det_ne_zero i)
    rw [map_mul, map_bind₁, map_bind₁, map_C, ← b] at this
    exact this
  refine ⟨e0, s2, s1, _, fun z => one_ne_zero ((S.thi_100 n (j + 1)).nz 1 fun i => ?_), k⟩
  rw [not_not.1 (mt ((relation_witness_row S n j).bind_ne_zero_of_ne_zero e0) (not_not.2 ((k i).trans (by rw [z, map_zero, zero_mul])))), map_zero]
theorem bind_commutes_with_extension (hf : S.differential_comparison_condition f) (j : ℤ) {A : GeneratedDegreeBound S.extended_coordinate_values 2} {d : ℕ} (h : A.IsHomogeneous d) : ∀ᶠ n in root_coroot_span, ∃ c : base_field, c ≠ 0 ∧
    bind₁ (relation_witness_row S n j).F (bind₁ (S.ι n (j + 1)) (S.smooth_mollifier_commutator_deriv_bound n A)) = C c * bind₁ (S.ι n j) (S.smooth_mollifier_commutator_deriv_bound n (f.pull A)) := by
  filter_upwards [con_101 S hf j, S.specialization_commutes_with_substitution f.F A] with n ⟨_, _, _, c, c0, e⟩ b
  refine ⟨c ^ d, pow_ne_zero _ c0, ?_⟩
  rw [show S.smooth_mollifier_commutator_deriv_bound n (f.pull A) = _ from b, bind₁_bind₁, bind₁_bind₁, funext e, map_pow]
  exact E291425.aeval_smul_of_homogeneous_3 (S.homogeneous_of_iterated_operator h n) (C c) _
theorem exi_138 (hf : S.differential_comparison_condition f) (u : S.field_extension_condition_6) (j : ℤ) : ∀ K, ∀ᶠ n in root_coroot_span, K ≤ S.m n j := by
  have := S.two
  induction j using Int.induction_on with
  | zero => exact u.eventually_ge_atTop
  | succ i ih => exact fun K => ((ih (δ * K)).and (con_101 S hf i)).mono fun n ⟨a, _, b, c, _⟩ =>
      Nat.le_of_mul_le_mul_left (c := δ ^ 2) (by nlinarith [Nat.mul_le_mul_right (S.m n (i + 1)) b]) (by positivity)
  | pred i ih =>
    intro K
    filter_upwards [ih (δ * K), con_101 S hf (-i - 1)] with n a ⟨b, _, c, _⟩
    rw [sub_add_cancel] at c
    exact Nat.le_of_mul_le_mul_left (c := δ) (a.trans ((Nat.le_mul_of_pos_left _ b).trans_eq c)) (by omega)
theorem valuation_aeval_le_height_pow (j : ℤ) (a : PadicComplexValuation) : ∀ᶠ n in root_coroot_span, exi_110 n (S.p j a) = field_range_le_of_ratios_generate (S.ι n j) (a.at n).rep :=
  (eventually_all.2 fun i => germ_representative_eventually_eq fun n => field_range_le_of_ratios_generate (S.ι n j) (a.at n).rep i).mono fun _ => funext
theorem dependent_pair_germ_bound {j : ℤ} {a : PadicComplexValuation} {A : GeneratedDegreeBound S.extended_coordinate_values 2} :
    aeval (S.p j a) A = 0 ↔ ∀ᶠ n in root_coroot_span, eval (a.at n).rep (bind₁ (S.ι n j) (S.smooth_mollifier_commutator_deriv_bound n A)) = 0 :=
  S.polynomial_window_estimate.trans (eventually_congr ((valuation_aeval_le_height_pow S j a).mono fun n h => by rw [h, eval_bind_2]; rfl))
theorem map_component_eq_row_map (j : ℤ) (a : PadicComplexValuation) : ∀ᶠ n in root_coroot_span, (S.φ j a).at n = exists_map_of_cone_preserving (relation_witness_row S n j) (a.at n) := germ_representative_eventually_eq _
theorem residue_field_map_factorization_1 {j : ℤ} {a b : PadicComplexValuation} : S.φ j a = b ↔ ∀ᶠ n in root_coroot_span, exists_map_of_cone_preserving (relation_witness_row S n j) (a.at n) = b.at n :=
  finite_level_representatives_congr.trans (eventually_congr ((map_component_eq_row_map S j a).mono fun _ h => Eq.congr_left h))
theorem eventually_specialize_jacobian_det (f : E291425.DifferentialLieComparison S.extended_coordinate_values 2) : ∀ᶠ n in root_coroot_span, S.smooth_mollifier_commutator_deriv_bound n f.exists_section_derivative_matrix = (of fun i j => pderiv j (S.smooth_mollifier_commutator_deriv_bound n (f.F i))).det := by
  choose P hP using fun i => exists_polynomial_lift_of_germs (map (algebraMap S.extended_coordinate_values Q) (f.F i))
  filter_upwards [coordinate_evaluation_equals_coefficient_map (of fun i j => pderiv j (P i)).det, eventually_all.2 fun i => coordinate_evaluation_equals_coefficient_map (P i)] with n a b
  rw [derivations_compatible_under_map, derivations_compatible_under_map] at a
  simp only [hP] at a b
  simp only [← b] at a
  exact (congrArg (power_series_map_of_derivations n) (derivations_compatible_under_map _ f.F)).trans a
theorem generated_algebra_map_closure (f : E291425.DifferentialLieComparison S.extended_coordinate_values 2) (A B : GeneratedDegreeBound S.extended_coordinate_values 2) : ∃ s : Finset Q, ∀ u,
    GeneratedFunctionAlgebra (Subfield.closure s) (map (algebraMap S.extended_coordinate_values Q) (f.pull^[u] A)) ∧
      GeneratedFunctionAlgebra (Subfield.closure s) (map (algebraMap S.extended_coordinate_values Q) (f.pull^[u] B)) := by
  have e : ∀ (s : Finset Q) (P : GeneratedDegreeBound Q 2), P.coeffs ⊆ s → GeneratedFunctionAlgebra (Subfield.closure s) P := fun s P h α => by
    by_cases z : P.coeff α = 0
    exacts [z ▸ zero_mem _, Subfield.subset_closure (h (coeff_mem_coeffs α z))]
  refine ⟨(Finset.univ.biUnion fun i => (map (algebraMap S.extended_coordinate_values Q) (f.F i)).coeffs) ∪
    ((map (algebraMap S.extended_coordinate_values Q) A).coeffs ∪ (map (algebraMap S.extended_coordinate_values Q) B).coeffs), fun u => ?_⟩
  induction u with
  | zero => exact ⟨e _ _ (Finset.subset_union_left.trans Finset.subset_union_right),
      e _ _ (Finset.subset_union_right.trans Finset.subset_union_right)⟩
  | succ u ih =>
    simp only [Function.iterate_succ_apply', show ∀ P, f.pull P = bind₁ f.F P from fun _ => rfl, map_bind₁]
    refine ih.imp (generated_algebra_bind fun i => ?_) (generated_algebra_bind fun i => ?_) <;> exact e _ _ ((Finset.subset_biUnion_of_mem
      (fun i => (map (algebraMap S.extended_coordinate_values Q) (f.F i)).coeffs) (Finset.mem_univ i)).trans Finset.subset_union_left)
theorem eventual_branched_fiber_bound (hf : S.differential_comparison_condition f) (u : S.field_extension_condition_6) {ValuationPullbackBounds : ℤ → ℕ → Finset scaled_corrections_mem_valuation_subring} {ControlledFiberMap : ℤ → ℕ → scaled_corrections_mem_valuation_subring → Finset scaled_corrections_mem_valuation_subring}
    (ln : ∀ j, ∀ᶠ n in root_coroot_span, BranchedFiberData (exists_map_of_cone_preserving (relation_witness_row S n j)) (zpow_mul_mem_padic_int_iff S n j) (ValuationPullbackBounds j n) (ControlledFiberMap j n))
    (P : ℕ → ℤ → ℕ → scaled_corrections_mem_valuation_subring → Prop) (c₀ : ℕ)
    (h0 : ∀ v j, ∀ᶠ n in root_coroot_span, ∃ T : Finset scaled_corrections_mem_valuation_subring, T.card ≤ c₀ * S.m n j ∧ ∀ a, P v j n a → a ∈ T)
    (h1 : ∀ v j, ∀ᶠ n in root_coroot_span, ∀ a, P v (j + 1) n (exists_map_of_cone_preserving (relation_witness_row S n j) a) → P (v + 1) j n a) (j : ℤ) :
    S.N j {a | ∀ᶠ n in root_coroot_span, P 0 j n (a.at n)} := by
  have key : ∀ w v j, ∃ K, ∀ᶠ n in root_coroot_span, ∃ T : Finset scaled_corrections_mem_valuation_subring, T.card * δ ^ w ≤ c₀ * S.m n j + K ∧ ∀ a, P v j n a → a ∈ T := by
    intro w
    induction w with
    | zero => exact fun v j => ⟨0, by simpa using h0 v j⟩
    | succ w ih =>
      intro v j
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by ring⟩
      obtain ⟨K, h⟩ := ih (v + 1) i
      refine ⟨K * δ + 2 * δ ^ 2 * δ ^ (w + 1), ?_⟩
      filter_upwards [h, ln i, h1 v i, con_101 S hf i] with n ⟨T, t1, t2⟩ l p ⟨e0, e1, e2, _⟩
      obtain ⟨T', s1, s2⟩ := l.eventual_branched_fiber_bound T
      refine ⟨T', Nat.le_of_mul_le_mul_left ?_ e0, fun b x => s2 b fun a y => t2 a (p a (y ▸ x))⟩
      generalize zpow_mul_mem_padic_int_iff S n i = e at e0 e1 e2 s1
      calc _ = e * T'.card * δ ^ (w + 1) := by ring
        _ ≤ (T.card + e * (2 * δ ^ 2)) * δ ^ (w + 1) := by gcongr; exact s1.trans (by gcongr)
        _ = T.card * δ ^ w * δ + e * (2 * δ ^ 2 * δ ^ (w + 1)) := by ring
        _ ≤ (c₀ * S.m n i + e * K) * δ + e * (2 * δ ^ 2 * δ ^ (w + 1)) := by
          gcongr; exact t1.trans (by gcongr; exact Nat.le_mul_of_pos_left _ e0)
        _ = c₀ * (δ * S.m n i) + e * (K * δ + 2 * δ ^ 2 * δ ^ (w + 1)) := by ring
        _ = _ := by rw [← e2]; ring
  intro c
  obtain ⟨K, h⟩ := key (c * (c₀ + 1)) 0 j
  obtain ⟨T, h⟩ := h.choice
  refine ⟨T, (h.and (exi_138 S hf u j K)).mono fun n ⟨a, b⟩ => Nat.le_of_mul_le_mul_left (c := c₀ + 1) ?_ c₀.succ_pos,
    fun a x => (h.and x).mono fun n y => y.1.2 _ y.2⟩
  nlinarith [a.1, Nat.mul_le_mul_left (T n).card (Nat.lt_pow_self (n := c * (c₀ + 1)) S.two).le]

end AlgebraicCoordinates_1.admissible_local_sections.U
