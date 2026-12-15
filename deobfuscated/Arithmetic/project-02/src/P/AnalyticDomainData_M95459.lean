import P.LieRepresentationOfAdjointGeneration_M55809
import P.EtaleSolutionCombinedBound_M98778

noncomputable section
namespace w_arith.D
open NumberField Polynomial Ari_102 Ari_102.Pri_101.PolynomialElimination_2
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

theorem five_le_polynomial_size_bound (a N : ℕ) : 5 ≤ polynomial_degree_bound_1 a N := Nat.le_add_left 5 _

theorem bidegree_succ_le_size_bound (a N : ℕ) : degree_sum_le_cubic_bound a N + 1 ≤ polynomial_degree_bound_1 a N := by
  unfold polynomial_degree_bound_1
  generalize 100 * a ^ 2 * N ^ 4 = X
  omega

theorem polynomial_size_bound_le (a N d : ℕ) : polynomial_degree_bound_1 a N ≤ self_pairing_eq_one_of_not_isomorphic a N d := by
  unfold self_pairing_eq_one_of_not_isomorphic
  nlinarith [Nat.zero_le (polynomial_degree_bound_1 a N)]

theorem scaled_polynomial_bound_le (a N d : ℕ) : 2 * d * polynomial_degree_bound_1 a N ≤ self_pairing_eq_one_of_not_isomorphic a N d := by
  unfold self_pairing_eq_one_of_not_isomorphic
  nlinarith [Nat.zero_le (polynomial_degree_bound_1 a N)]

theorem five_mul_degree_le_size_bound (a N d : ℕ) : 5 * d ≤ self_pairing_eq_one_of_not_isomorphic a N d := by
  have := five_le_polynomial_size_bound a N
  unfold self_pairing_eq_one_of_not_isomorphic
  nlinarith

theorem five_le_polynomial_size_bound_1 (a N d : ℕ) : 5 ≤ self_pairing_eq_one_of_not_isomorphic a N d := le_trans (five_le_polynomial_size_bound a N) (polynomial_size_bound_le a N d)

theorem curve_parameter_bound_transfer {continuous_dbar_norm_sq_sum : ℕ → ℕ → ℕ → ℕ} (hF : uniform_triple_bound_condition continuous_dbar_norm_sq_sum) (hA : witt_polynomial_nonvanishing_condition) (hP : analytic_domain_condition_1) {a N d J₀ Q : ℕ}
    (hO : uniform_parameter_bounds d (Fin 5) (Fin 2) 2 1 (self_pairing_eq_one_of_not_isomorphic a N d) J₀ Q) :
    sharp_mordell_bound_1 a N d ((continuous_dbar_norm_sq_sum a N d * (J₀ + Q + 1) : ℕ) : ℝ) := by
  intro F _ _ hd G α β lam hD s t hst
  by_contra hlt
  have hlt' := lt_of_not_ge hlt
  obtain ⟨J, rational_matrix_algebra_extension_condition, m0, z, h_loc_20110, M, h_loc_16021, h_loc_10616, h_le_4907, hz, hρ, hnx, hγ, first_period_eq, hMk, hp⟩ :=
    hF a N d J₀ Q F hd G α β lam hD s t hst hlt'
  obtain ⟨p, hpp, σ, h_loc_18412, hkp, -, wed_100⟩ := hO F hd J z (lie_representation_of_adjoint_generation rational_matrix_algebra_extension_condition m0) (fun _ => 0) (fun _ => degree_sum_le_cubic_bound a N + 1)
    (fun l => h_loc_20110 * wt a l) (fun _ => d * degree_sum_le_cubic_bound a N * h_loc_20110) M h_loc_16021 h_loc_10616 hz hρ
    (fun j _ => ⟨le_trans (bidegree_succ_le_size_bound a N) (polynomial_size_bound_le a N d), hnx, by positivity, hγ⟩)
    first_period_eq hMk
  have hk : polynomial_degree_bound_1 a N < p := lt_of_le_of_lt (polynomial_size_bound_le a N d) hkp
  obtain ⟨PairedRepresentationBounds, h_loc_19712, eva_108⟩ := hP a N d (self_pairing_eq_one_of_not_isomorphic a N d) p σ rational_matrix_algebra_extension_condition m0 z h_loc_20110 h_le_4907 (scaled_polynomial_bound_le a N d) fun i => by
    obtain ⟨α', β', h_loc_24045, hne_107, h_loc_18421, hei_103, hxz, hx, hm, exi_115⟩ := hp p (σ i) h_loc_18412 hkp
    exact hA a N p hk (rational_matrix_algebra_extension_condition.map (MvPolynomial.map (σ i))) (σ i m0) (fun l => σ i (z l)) α' β' h_loc_24045 hne_107 h_loc_18421 hei_103 hxz hx hm exi_115
  exact eva_108 (wed_100 PairedRepresentationBounds h_loc_19712)

theorem exists_bounded_admissible_list {constantSizeC_1 blockSize_1 : ℕ → ℕ} (hC : constant_size_condition constantSizeC_1) (hO : block_size_condition blockSize_1) (d k : ℕ) (hk : 5 * d ≤ k) (valuation_condition_of_analytic_hypotheses : 5 ≤ k) :
    ∃ 𝒯 : List FiniteVariableData, (∀ T ∈ 𝒯, T.AdmissibleHeightParameters ∧ T.k ≤ constantSizeC_1 (blockSize_1 k)) ∧ ∀ J₀ Q : ℕ, (∀ T ∈ 𝒯, T.PolynomialTraceRealization J₀ Q) →
      uniform_parameter_bounds d (Fin 5) (Fin 2) 2 1 k ((J₀ + Q + 1) * constantSizeC_1 (blockSize_1 k)) (((Q + 1) * constantSizeC_1 (blockSize_1 k) + 1) * blockSize_1 k) := by
  have hs := hO.1 k
  have h_le_515 : k ≤ blockSize_1 k := le_trans (by nlinarith) hs
  obtain ⟨𝒯, hT, h⟩ := hC (Fin 5 × Fin d) (Fin 2 × Fin d) Unit 2 1 (blockSize_1 k)
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
    (by rw [Fintype.card_unit]; omega) (by norm_num) (by omega) (by omega)
  refine ⟨𝒯, hT, fun J₀ Q hH => ?_⟩
  exact hO.2 d (Fin 5) (Fin 2) 2 1 k _ _ (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
    (by omega) (by norm_num) (by omega) (by omega) (h J₀ Q hH)

theorem number_field_polynomial_of_polynomial_bounds {constantSizeC_1 blockSize_1 : ℕ → ℕ} {continuous_dbar_norm_sq_sum : ℕ → ℕ → ℕ → ℕ} (hM : exists_polynomial_trace_realization_2) (hC : constant_size_condition constantSizeC_1) (hO : block_size_condition blockSize_1)
    (hF : uniform_triple_bound_condition continuous_dbar_norm_sq_sum) (hA : witt_polynomial_nonvanishing_condition) (hP : analytic_domain_condition_1) : exists_uniform_sharp_mordell_bound := by
  intro a N d
  obtain ⟨𝒯, hT, h⟩ := exists_bounded_admissible_list hC hO d (self_pairing_eq_one_of_not_isomorphic a N d) (five_mul_degree_le_size_bound a N d) (five_le_polynomial_size_bound_1 a N d)
  obtain ⟨J₀, Q, hH⟩ := exists_uniform_polynomial_trace_realization hM 𝒯 fun T hT' => (hT T hT').1
  exact ⟨_, curve_parameter_bound_transfer hF hA hP (h J₀ Q hH)⟩

end w_arith.D

namespace w_arith.D

def AnalyticDomainData (B blockSize_1 : ℕ → ℕ) (continuous_dbar_norm_sq_sum : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  continuous_dbar_norm_sq_sum a N d * (B (blockSize_1 (self_pairing_eq_one_of_not_isomorphic a N d)) + (B (blockSize_1 (self_pairing_eq_one_of_not_isomorphic a N d)) + 1) * blockSize_1 (self_pairing_eq_one_of_not_isomorphic a N d) + 1)

theorem independent_sum_pair_of_curve_bounds {B blockSize_1 : ℕ → ℕ} {continuous_dbar_norm_sq_sum : ℕ → ℕ → ℕ → ℕ} (hB : polynomial_bound_condition B) (hO : block_size_condition blockSize_1)
    (hF : uniform_triple_bound_condition continuous_dbar_norm_sq_sum) (hA : witt_polynomial_nonvanishing_condition) (hP : analytic_domain_condition_1) : independent_sum_pair_condition (AnalyticDomainData B blockSize_1 continuous_dbar_norm_sq_sum) := by
  intro a N d
  have h5 := five_le_polynomial_size_bound_1 a N d
  have h_loc_9639 := five_mul_degree_le_size_bound a N d
  generalize hk : self_pairing_eq_one_of_not_isomorphic a N d = k at h5 h_loc_9639
  have hs := hO.1 k
  have h_le_515 : k ≤ blockSize_1 k := le_trans (by nlinarith) hs
  have hc : uniform_parameter_bounds d (Fin 5) (Fin 2) 2 1 k (B (blockSize_1 k)) ((B (blockSize_1 k) + 1) * blockSize_1 k) :=
    hO.2 d (Fin 5) (Fin 2) 2 1 k _ _ (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
      (by omega) (by norm_num) (by omega) (by omega)
      (hB _ _ _ _ _ _ (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
        (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
        (by rw [Fintype.card_unit]; omega) (by norm_num) (by omega) (by omega))
  subst hk
  exact curve_parameter_bound_transfer hF hA hP hc

end w_arith.D
