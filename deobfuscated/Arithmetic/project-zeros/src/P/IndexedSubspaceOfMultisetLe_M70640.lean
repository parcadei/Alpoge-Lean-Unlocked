module
public import P.CompactChartDensityGluing_M69642
public import P.ExistsFiniteFiberOffExceptionalSet_M49581
public import P.ExistsFiniteFiberOffExceptionalSet_M96835
public import P.ExistsNonnegativeRankDecomposition_M39231
import P.MeasureCoordinateEstimate_M88110
import P.RankGluedEqMul_M16932
import P.OnePointFactorNeZero_M86677
import P.EvalMemComplexityFiltration_M64247
import P.MemBotOfEmptyVariables_M47759
import P.PolynomialExpressionBoundMapOfMonomial_M22454

@[expose] public section

open Polynomial Filter Topology
open scoped BigOperators
noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions.CoprimeLifting

open Ari_102 Ari_102.weighted_atlas_transform Ari_102.weighted_atlas_transform.PolynomialMatrixAction

section projective_valuation_matrix_condition

variable {K : Type} [Field K] {M : Fin_101.{0} K} {k : ℕ}

def restrict_to_coordinate (D : weighted_atlas_transform.Data_1 M k) (v : Fin k) : weighted_atlas_transform.Data_1 M 1 where
  g := fun _ => D.g v
  det := fun _ => D.det v
  exists_uniform_weight_relation := fun a b hab => absurd (Subsingleton.elim a b) hab
  z := fun _ => D.z v
  R := fun _ => D.R v
  int := fun _ => D.int v

theorem weighted_polynomial_matrix_image_bound (D : weighted_atlas_transform.Data_1 M k) (v : Fin k) (N : ℕ) :
    (restrict_to_coordinate D v).map_111 N = (exists_common_integral_basis (D.z v) (D.R v)).exi_108 (induced_rectangular_matrix (D.g v) (2 * D.R v) N) := by
  rw [Data_1.rectangular_matrix_image_bound]
  show (⨅ _ : Fin 1, (exists_common_integral_basis (D.z v) (D.R v)).exi_108 (induced_rectangular_matrix (D.g v) (2 * D.R v) N)) = _
  exact iInf_const

theorem degree_filtration_mono (D : weighted_atlas_transform.Data_1 M k) (v : Fin k) (N : ℕ) : D.map_111 N ≤ (restrict_to_coordinate D v).map_111 N :=
  le_iInf fun _ => iInf_le _ v

theorem polynomial_criterion_of_ne (D : weighted_atlas_transform.Data_1 M k) {v w : Fin k} (h : w ≠ v) :
    (restrict_to_coordinate D v).uniform_polynomial_criterion (D.g w 0 1, -D.g w 0 0) := by
  have eva_108 : D.g v 0 0 * D.g w 0 1 + D.g v 0 1 * -D.g w 0 0 ≠ 0 := by
    intro h0
    exact D.exists_uniform_weight_relation (Ne.symm h) (by linear_combination h0)
  refine ⟨fun h0 => eva_108 ?_, fun _ => eva_108⟩
  have h1 := congrArg Prod.fst h0
  have h2 := congrArg Prod.snd h0
  simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2
  rw [h1, h2]
  ring

theorem multiset_polynomial_weight (D : weighted_atlas_transform.Data_1 M k) (v : Fin k) (r : Multiset (Fin k)) (hr : ∀ w ∈ r, w ≠ v)
    (n : ℕ) :
    ((restrict_to_coordinate D v).map_111 (n + Multiset.card r)).exi_108 (rectangular_polynomial_matrix (com_125.multiset_polynomial D r) n (n + Multiset.card r)) =
      (restrict_to_coordinate D v).map_111 n := by
  induction r using Multiset.induction_on generalizing n with
  | empty =>
    simp only [com_125.multiset_polynomial, Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, Nat.add_zero, coefficient_matrix_one_diag]
    exact int_102.Sub.comap_valuation_eq_one_iff_3 _
  | cons w r ih =>
    have hw : w ≠ v := hr w (Multiset.mem_cons_self w r)
    have ih' := ih (fun u hu => hr u (Multiset.mem_cons_of_mem hu)) n
    have exists_mvpolynomial_of_bivariate : com_125.multiset_polynomial D (w ::ₘ r) = matrix_row_polynomial (D.g w) 0 * com_125.multiset_polynomial D r := by
      simp only [com_125.multiset_polynomial, Multiset.map_cons, Multiset.prod_cons]
    have hmul : rectangular_polynomial_matrix (com_125.multiset_polynomial D (w ::ₘ r)) n (n + Multiset.card r + 1) =
        linear_form_mul_matrix (D.g w 0 0) (D.g w 0 1) (n + Multiset.card r) *
          rectangular_polynomial_matrix (com_125.multiset_polynomial D r) n (n + Multiset.card r) := by
      rw [affine_matrix_eq_coeff_matrix, polynomial_coefficient_matrix_mul _ (by have := com_125.nat_degree_multiset_polynomial_le_card D r; omega), exists_mvpolynomial_of_bivariate]
      rfl
    rw [Multiset.card_cons, ← add_assoc, hmul, ← int_102.Sub.matrix_pullback_comp,
      (restrict_to_coordinate D v).pullback_degree_filtration_eq (polynomial_criterion_of_ne D hw), ih']

theorem multiset_subspace_le_add (D : weighted_atlas_transform.Data_1 M k) {e N : ℕ} {m : Multiset (Fin k)} (he : e ≤ N + Multiset.card m)
    (r : Multiset (Fin k)) : com_125.multiset_indexed_subspace D e m N ≤ com_125.multiset_indexed_subspace D e (m + r) N := by
  induction r using Multiset.induction_on with
  | empty => simp
  | cons w r ih =>
    rw [Multiset.add_cons]
    exact ih.trans (com_125.multiset_indexed_subspace_le_cons D (by rw [Multiset.card_add]; omega) w)

theorem multiset_polynomial_matrix_bound (D : weighted_atlas_transform.Data_1 M k) (e : ℕ) (a b : Multiset (Fin k)) (n : ℕ) :
    com_125.multiset_indexed_subspace D e (a + b) n =
      (com_125.multiset_indexed_subspace D e a (n + Multiset.card b)).exi_108 (rectangular_polynomial_matrix (com_125.multiset_polynomial D b) n (n + Multiset.card b)) := by
  have hP : com_125.multiset_polynomial D (a + b) = com_125.multiset_polynomial D a * com_125.multiset_polynomial D b := by
    simp only [com_125.multiset_polynomial, Multiset.map_add, Multiset.prod_add]
  rw [com_125.multiset_indexed_subspace, com_125.multiset_indexed_subspace, int_102.Sub.matrix_pullback_comp,
    polynomial_coefficient_matrix_mul _ (by have := com_125.nat_degree_multiset_polynomial_le_card D b; omega), ← hP,
    show n + Multiset.card b + Multiset.card a = n + Multiset.card (a + b) by rw [Multiset.card_add]; ring]

theorem index_multiset_degree (D : weighted_atlas_transform.Data_1 M k) {e : ℕ} (he : e ≤ 2 * D.arithmetic_compatibility_of_three_comparisons + 1) (N : ℕ) :
    com_125.multiset_indexed_subspace D e (com_125.index_multiset D) N = D.map_product_le_add_degree_1 e N := by
  have hcard : Multiset.card (com_125.index_multiset D) = 2 * D.arithmetic_compatibility_of_three_comparisons := by
    rw [com_125.index_multiset, Multiset.card_bind, weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, Finset.mul_sum]
    show (Finset.univ.val.map fun v => Multiset.card (Multiset.replicate (2 * D.R v) v)).sum = ∑ v, 2 * D.R v
    simp only [Multiset.card_replicate]
    rfl
  have height_bound_prod : com_125.multiset_polynomial D (com_125.index_multiset D) = D.composite_factor_eq_mul := by
    simp [com_125.multiset_polynomial, com_125.index_multiset, Multiset.map_bind, Multiset.prod_bind, weighted_atlas_transform.Data_1.composite_factor_eq_mul,
      Finset.prod_eq_multiset_prod]
  simp only [com_125.multiset_indexed_subspace, height_bound_prod, weighted_atlas_transform.Data_1.map_product_le_add_degree_1, min_eq_left he]
  rw [hcard]

theorem multiset_polynomial_ne_zero (D : weighted_atlas_transform.Data_1 M k) (r : Multiset (Fin k)) : com_125.multiset_polynomial D r ≠ 0 := by
  refine Multiset.prod_ne_zero fun h0 => ?_
  obtain ⟨w, -, hw⟩ := Multiset.mem_map.1 h0
  apply PolynomialIntegrals.measure_coordinate_estimate D w
  have h1 := congrArg (fun f => f.coeff 1) hw
  have h2 := congrArg (fun f => f.coeff 0) hw
  simp [matrix_row_polynomial] at h1 h2
  simp [h1, h2]

theorem multiset_polynomial_subspace_bound (D : weighted_atlas_transform.Data_1 M k) (r : Multiset (Fin k)) {n : ℕ} (A : M.Sub (Fin n)) :
    Fin_101.eta_100 (A.map (rectangular_polynomial_matrix (com_125.multiset_polynomial D r) n (n + Multiset.card r))) = Fin_101.eta_100 A := by
  rw [Fin_101.weight_eq_map_add_inf_ker (rectangular_polynomial_matrix (com_125.multiset_polynomial D r) n (n + Multiset.card r)) A,
    polynomial_matrix_map_bound (multiset_polynomial_ne_zero D r) n _ (com_125.nat_degree_multiset_polynomial_le_card D r), inf_bot_eq, Fin_101.bottom_weight_eq_zero,
    add_zero]

variable [Infinite K]

theorem indexed_subspace_of_multiset_le (D : weighted_atlas_transform.Data_1 M k) {e : ℕ} (he : e ≤ 2 * D.arithmetic_compatibility_of_three_comparisons) {m : Multiset (Fin k)}
    (hm : m ≤ com_125.index_multiset D) {p : K × K} (hp : D.uniform_polynomial_criterion p) {N : ℕ} (hN : e ≤ N) :
    (com_125.multiset_indexed_subspace D e m N).map (binary_monomial_row p N) = (D.map_111 e).map (binary_monomial_row p e) := by
  refine le_antisymm ?_ ?_
  · have h1 : com_125.multiset_indexed_subspace D e m N ≤ D.map_product_le_add_degree_1 e N := by
      have := multiset_subspace_le_add D (e := e) (N := N) (m := m) (by omega) (com_125.index_multiset D - m)
      rwa [add_tsub_cancel_of_le hm, index_multiset_degree D (by omega)] at this
    refine (int_102.Sub.map_monomial_1 _ h1).trans ?_
    rw [← D.fiber_eq_map_binary_monomial e hp]
    exact le_iSup (fun e' => ((D.model_at_level e).b e').map (binary_monomial_row p e')) N
  · obtain ⟨α, β, hαβ⟩ : ∃ α β : K, α * p.1 + β * p.2 ≠ 0 := by
      by_cases h1 : p.1 = 0
      · refine ⟨0, 1, ?_⟩
        have h2 : p.2 ≠ 0 := fun h2 => hp.1 (Prod.ext h1 h2)
        simpa using h2
      · exact ⟨1, 0, by simpa using h1⟩
    induction N, hN using Nat.le_induction with
    | base =>
      have h0 := multiset_subspace_le_add D (e := e) (N := e) (m := 0) (by simp) m
      rw [zero_add, com_125.multiset_indexed_subspace_zero] at h0
      exact int_102.Sub.map_monomial_1 _ h0
    | succ j hj ih =>
      refine ih.trans ?_
      rw [← int_102.Sub.map_unit_smul (isUnit_iff_ne_zero.2 hαβ), ← MatrixPolynomials.binary_monomial_row_mul_linear_form, ← int_102.Sub.ring_map_comp_compatible]
      exact int_102.Sub.map_monomial_1 _ (com_125.map_linear_form_le_succ D (by omega) α β)

theorem multiset_subspace_rank_bound (D : weighted_atlas_transform.Data_1 M k) {e : ℕ} (he : e ≤ 2 * D.arithmetic_compatibility_of_three_comparisons) {m : Multiset (Fin k)}
    (hm : m ≤ com_125.index_multiset D) {N : ℕ} (hN : e ≤ N) :
    Fin_101.eta_100 (com_125.multiset_indexed_subspace D e m (N + 1)) = Fin_101.eta_100 (com_125.multiset_indexed_subspace D e m N) + D.lie_representation_of_adjoint_generation e := by
  obtain ⟨p, hp⟩ := PolynomialIntegrals.exists_between_not_mem D
  have hq : D.uniform_polynomial_criterion (-p.1, -p.2) := by
    refine ⟨fun h => hp.1 ?_, fun w h => hp.2 w ?_⟩
    · have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h1 h2
      exact Prod.ext h1 h2
    · simp only [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials] at h ⊢
      linear_combination -h
  have hC : (com_125.multiset_indexed_subspace D e m (N + 1)).exi_108 (linear_form_mul_matrix p.2 (-p.1) N) = com_125.multiset_indexed_subspace D e m N :=
    com_125.linear_form_map_eq_subspace D (α := p.2) (β := -p.1) hq (by omega)
  have eva_108 : (p.2, -p.1) ≠ (0 : K × K) := by
    intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h1 h2
    exact hp.1 (Prod.ext h2 h1)
  have exists_det_difference_representation : com_125.multiset_indexed_subspace D e m (N + 1) ⊓ int_102.Sub.exi_108 (binary_monomial_row p (N + 1)) ⊥ =
      (com_125.multiset_indexed_subspace D e m N).map (linear_form_mul_matrix p.2 (-p.1) N) := by
    rw [binary_monomial_bound_of_ne_zero hp.1 N, inf_comm, ← int_102.Sub.map_inf_preimage_eq, hC]
  have hinj : Fin_101.eta_100 ((com_125.multiset_indexed_subspace D e m N).map (linear_form_mul_matrix p.2 (-p.1) N)) = Fin_101.eta_100 (com_125.multiset_indexed_subspace D e m N) := by
    rw [Fin_101.weight_eq_map_add_inf_ker (linear_form_mul_matrix p.2 (-p.1) N) (com_125.multiset_indexed_subspace D e m N), MatrixPolynomials.linear_form_preimage_bot eva_108 N,
      inf_bot_eq, Fin_101.bottom_weight_eq_zero, add_zero]
  rw [Fin_101.weight_eq_map_add_inf_ker (binary_monomial_row p (N + 1)) (com_125.multiset_indexed_subspace D e m (N + 1)), exists_det_difference_representation, hinj,
    indexed_subspace_of_multiset_le D he hm hp (by omega), D.rank_map_eval_eq hp e]
  ring

theorem indexed_subspace_ratio_bound (D : weighted_atlas_transform.Data_1 M k) {e : ℕ} (he : e ≤ 2 * D.arithmetic_compatibility_of_three_comparisons) {m : Multiset (Fin k)}
    (hm : m ≤ com_125.index_multiset D) {N : ℕ} (hN : e ≤ N) :
    Fin_101.eta_100 (com_125.multiset_indexed_subspace D e m N) = Fin_101.eta_100 (com_125.multiset_indexed_subspace D e m e) + (N - e : ℕ) * D.lie_representation_of_adjoint_generation e := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    rw [multiset_subspace_rank_bound D he hm hj, ih, show j + 1 - e = (j - e) + 1 by omega]
    push_cast
    ring

end projective_valuation_matrix_condition

open Ari_102.DenseRationalPlaceSystem

theorem index_multiset_weight_bound {A : DenseRationalPlaceSystem} {k : ℕ} (E : IntegralUnimodularTuple A k) {e : ℕ} (he₁ : 1 ≤ e) (he : e ≤ 2 * E.arithmetic_compatibility_of_three_comparisons) (v : Fin k)
    (m : Multiset (Fin k)) (hm : m + Multiset.replicate (2 * E.R v) v ≤ com_125.index_multiset E.toData_1) :
    (E.R v : ℝ) * (E.model_at_level e).exi_111 - (E.model_at_level e).matrix_action_weight (E.g v) (E.z v) (E.R v) ≤
      Fin_101.eta_100 (com_125.multiset_indexed_subspace E.toData_1 e (m + Multiset.replicate (2 * E.R v) v) e) -
        Fin_101.eta_100 (com_125.multiset_indexed_subspace E.toData_1 e m e) := by
  classical
  set m' := m + Multiset.replicate (2 * E.R v) v with hm'
  set com_108 := com_125.index_multiset E.toData_1 - m' with h_mem_588
  have hsum : m' + com_108 = com_125.index_multiset E.toData_1 := add_tsub_cancel_of_le hm
  have hmn : m ≤ com_125.index_multiset E.toData_1 := le_trans (Multiset.le_add_right m _) hm
  have h_loc_20465 : Multiset.count v (com_125.index_multiset E.toData_1) = 2 * E.R v := by
    rw [com_125.index_multiset, Multiset.count_bind]
    show ∑ w, Multiset.count v (Multiset.replicate (2 * E.R w) w) = _
    simp [Multiset.count_replicate]
  have h_loc_22289 : Multiset.count v m' = Multiset.count v m + 2 * E.R v := by
    rw [hm', Multiset.count_add, Multiset.count_replicate_self]
  have hcle := Multiset.count_le_of_le v hm
  have hvm : ∀ w ∈ m, w ≠ v := by
    rintro w hw rfl
    have := Multiset.count_pos.2 hw
    omega
  have h_loc_306 : ∀ w ∈ com_108, w ≠ v := by
    rintro w hw rfl
    have h1 := Multiset.count_pos.2 hw
    rw [h_mem_588, Multiset.count_sub] at h1
    omega
  have hconst : ∀ N, e ≤ N → Fin_101.eta_100 (com_125.multiset_indexed_subspace E.toData_1 e m' N) - Fin_101.eta_100 (com_125.multiset_indexed_subspace E.toData_1 e m N) =
      Fin_101.eta_100 (com_125.multiset_indexed_subspace E.toData_1 e m' e) - Fin_101.eta_100 (com_125.multiset_indexed_subspace E.toData_1 e m e) := by
    intro N hN
    rw [indexed_subspace_ratio_bound E.toData_1 he hm hN, indexed_subspace_ratio_bound E.toData_1 he hmn hN]
    ring
  have hB : ∀ n, e ≤ n + Multiset.card com_108 →
      Fin_101.eta_100 ((E.model_at_level e).b n) - Fin_101.eta_100 ((E.model_at_level e).b n ⊓
          (exists_common_integral_basis (E.z v) (E.R v)).exi_108 (induced_rectangular_matrix (E.g v) (2 * E.R v) n)) ≤
        Fin_101.eta_100 (com_125.multiset_indexed_subspace E.toData_1 e m' e) - Fin_101.eta_100 (com_125.multiset_indexed_subspace E.toData_1 e m e) := by
    intro n hn
    change Fin_101.eta_100 (E.map_product_le_add_degree_1 e n) - Fin_101.eta_100 (E.map_product_le_add_degree_1 e n ⊓
      (exists_common_integral_basis (E.z v) (E.R v)).exi_108 (induced_rectangular_matrix (E.g v) (2 * E.R v) n)) ≤ _
    have hF : com_125.multiset_indexed_subspace E.toData_1 e m (n + Multiset.card com_108) ≤
        (exists_common_integral_basis (E.z v) (E.R v)).exi_108 (induced_rectangular_matrix (E.g v) (2 * E.R v) (n + Multiset.card com_108)) := by
      calc com_125.multiset_indexed_subspace E.toData_1 e m (n + Multiset.card com_108)
          ≤ ((restrict_to_coordinate E.toData_1 v).map_111 (n + Multiset.card com_108 + Multiset.card m)).exi_108
              (rectangular_polynomial_matrix (com_125.multiset_polynomial E.toData_1 m) (n + Multiset.card com_108)
                (n + Multiset.card com_108 + Multiset.card m)) :=
            int_102.Sub.monotone_setoid_comap _ ((E.product_degree_le_filtration (by omega)).trans (degree_filtration_mono E.toData_1 v _))
        _ = _ := by rw [multiset_polynomial_weight E.toData_1 v m hvm, weighted_polynomial_matrix_image_bound]
    have h_mem_1663 : com_125.multiset_indexed_subspace E.toData_1 e m (n + Multiset.card com_108) ≤
        com_125.multiset_indexed_subspace E.toData_1 e m' (n + Multiset.card com_108) := multiset_subspace_le_add E.toData_1 (by omega) _
    have hH : E.map_product_le_add_degree_1 e n = (com_125.multiset_indexed_subspace E.toData_1 e m' (n + Multiset.card com_108)).exi_108
        (rectangular_polynomial_matrix (com_125.multiset_polynomial E.toData_1 com_108) n (n + Multiset.card com_108)) := by
      rw [← index_multiset_degree E.toData_1 (by omega) n, ← hsum, multiset_polynomial_matrix_bound]
    have hY : (E.map_product_le_add_degree_1 e n).map (rectangular_polynomial_matrix (com_125.multiset_polynomial E.toData_1 com_108) n (n + Multiset.card com_108)) ≤
        com_125.multiset_indexed_subspace E.toData_1 e m' (n + Multiset.card com_108) := by
      rw [hH]
      exact int_102.Sub.map_comap_le_1 _ _
    have h_le_2627 : (E.map_product_le_add_degree_1 e n).map (rectangular_polynomial_matrix (com_125.multiset_polynomial E.toData_1 com_108) n (n + Multiset.card com_108)) ⊓
          (exists_common_integral_basis (E.z v) (E.R v)).exi_108 (induced_rectangular_matrix (E.g v) (2 * E.R v) (n + Multiset.card com_108)) =
        (E.map_product_le_add_degree_1 e n ⊓ (exists_common_integral_basis (E.z v) (E.R v)).exi_108 (induced_rectangular_matrix (E.g v) (2 * E.R v) n)).map
          (rectangular_polynomial_matrix (com_125.multiset_polynomial E.toData_1 com_108) n (n + Multiset.card com_108)) := by
      rw [← int_102.Sub.map_inf_comap, ← weighted_polynomial_matrix_image_bound, ← weighted_polynomial_matrix_image_bound, multiset_polynomial_weight E.toData_1 v com_108 h_loc_306 n]
    have h_loc_697 := Fin_101.weight_sup_add_weight_inf (com_125.multiset_indexed_subspace E.toData_1 e m' (n + Multiset.card com_108))
      ((exists_common_integral_basis (E.z v) (E.R v)).exi_108 (induced_rectangular_matrix (E.g v) (2 * E.R v) (n + Multiset.card com_108)))
    have h_loc_24327 := Fin_101.weight_sup_add_weight_inf
      ((E.map_product_le_add_degree_1 e n).map (rectangular_polynomial_matrix (com_125.multiset_polynomial E.toData_1 com_108) n (n + Multiset.card com_108)))
      ((exists_common_integral_basis (E.z v) (E.R v)).exi_108 (induced_rectangular_matrix (E.g v) (2 * E.R v) (n + Multiset.card com_108)))
    have hsup := Fin_101.subspace_measure_strict_mono.monotone (sup_le_sup_right hY
      ((exists_common_integral_basis (E.z v) (E.R v)).exi_108 (induced_rectangular_matrix (E.g v) (2 * E.R v) (n + Multiset.card com_108))))
    have hinf := Fin_101.subspace_measure_strict_mono.monotone (le_inf h_mem_1663 hF)
    rw [h_le_2627, multiset_polynomial_subspace_bound, multiset_polynomial_subspace_bound] at h_loc_24327
    have hc := hconst (n + Multiset.card com_108) (by omega)
    linarith
  have hg : (E.g v).det ≠ 0 := E.det v
  have hap : Pairwise fun a b : Fin 1 => E.g v 0 0 * E.g v 0 1 ≠ E.g v 0 1 * E.g v 0 0 :=
    fun a b hab => absurd (Subsingleton.elim a b) hab
  have T1 := (E.model_at_level e).tendsto_finite_rank_measure_1 (fun _ : Fin 1 => E.g v) (fun _ => hg) hap (fun _ => 2 * E.R v)
    (fun _ => exists_common_integral_basis (E.z v) (E.R v))
  have adjoint_translation_formula := (E.model_at_level e).tendsto_finite_rank_measure_1 (fun _ : Fin 1 => E.g v) (fun _ => hg) hap (fun _ => 2 * E.R v)
    (fun _ => (⊤ : A.M.Sub (Fin (2 * E.R v))))
  rw [Fin.sum_univ_one] at T1 adjoint_translation_formula
  simp only [Fin.sum_univ_one, iInf_const, int_102.Sub.matrix_comap_top, inf_top_eq] at T1 adjoint_translation_formula
  have hlim := le_of_tendsto (adjoint_translation_formula.sub T1) (eventually_atTop.2 ⟨e, fun n hn => by
    have := hB (n + 2 * E.R v) (by omega)
    show Fin_101.eta_100 ((E.model_at_level e).b (n + 2 * E.R v)) - Fin_101.eta_100 ((E.model_at_level e).b n) -
      (Fin_101.eta_100 ((E.model_at_level e).b (n + 2 * E.R v) ⊓
        (exists_common_integral_basis (E.z v) (E.R v)).exi_108 (induced_rectangular_matrix (E.g v) (2 * E.R v) (n + 2 * E.R v))) -
          Fin_101.eta_100 ((E.model_at_level e).b n)) ≤
        Fin_101.eta_100 (com_125.multiset_indexed_subspace E.toData_1 e m' e) - Fin_101.eta_100 (com_125.multiset_indexed_subspace E.toData_1 e m e)
    linarith⟩)
  have blo_104 := (E.model_at_level e).rank_glued_eq_mul hg (2 * E.R v)
  unfold SaturatedSiegelFamilyData.matrix_action_weight
  push_cast at blo_104
  linarith

end ExtendedRiemannHypothesis_1.AdicLiftingConditions.CoprimeLifting

