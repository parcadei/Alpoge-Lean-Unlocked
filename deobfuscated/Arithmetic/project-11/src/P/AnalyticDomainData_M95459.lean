import P.EtaleSolutionCombinedBound_M98778
import P.WeightedHomogeneousMonic_M58935

noncomputable section
namespace w_arith.D
open NumberField Polynomial Ari_102 Ari_102.Pri_101.PolynomialElimination_2
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

theorem five_le_polynomial_size_bound (a N : ℕ) : 5 ≤ ExplicitBounds_1.Curves_1.augmented_bidegree_bound a N := Nat.le_add_left 5 _

theorem bidegree_succ_le_size_bound (a N : ℕ) : ExplicitBounds_1.Curves_1.bidegree_bound a N + 1 ≤ ExplicitBounds_1.Curves_1.augmented_bidegree_bound a N := by
  unfold ExplicitBounds_1.Curves_1.augmented_bidegree_bound
  generalize 100 * a ^ 2 * N ^ 4 = X
  omega

theorem polynomial_size_bound_le (a N d : ℕ) : ExplicitBounds_1.Curves_1.augmented_bidegree_bound a N ≤ ExplicitBounds_1.Curves_1.polynomial_size_bound_by_degree a N d := by
  unfold ExplicitBounds_1.Curves_1.polynomial_size_bound_by_degree
  nlinarith [Nat.zero_le (ExplicitBounds_1.Curves_1.augmented_bidegree_bound a N)]

theorem scaled_polynomial_bound_le (a N d : ℕ) : 2 * d * ExplicitBounds_1.Curves_1.augmented_bidegree_bound a N ≤ ExplicitBounds_1.Curves_1.polynomial_size_bound_by_degree a N d := by
  unfold ExplicitBounds_1.Curves_1.polynomial_size_bound_by_degree
  nlinarith [Nat.zero_le (ExplicitBounds_1.Curves_1.augmented_bidegree_bound a N)]

theorem five_mul_degree_le_size_bound (a N d : ℕ) : 5 * d ≤ ExplicitBounds_1.Curves_1.polynomial_size_bound_by_degree a N d := by
  have := five_le_polynomial_size_bound a N
  unfold ExplicitBounds_1.Curves_1.polynomial_size_bound_by_degree
  nlinarith

theorem five_le_polynomial_size_bound_1 (a N d : ℕ) : 5 ≤ ExplicitBounds_1.Curves_1.polynomial_size_bound_by_degree a N d := le_trans (five_le_polynomial_size_bound a N) (polynomial_size_bound_le a N d)

theorem curve_parameter_bound_transfer {continuous_dbar_norm_sq_sum : ℕ → ℕ → ℕ → ℕ} (hF : ExplicitBounds_1.Curves_1.number_field_bound_spec continuous_dbar_norm_sq_sum) (hA : ExplicitBounds_1.Curves_1.number_field_uniformity) (hP : ExplicitBounds_1.Curves_1.exists_nonvanishing_witt_evaluation) {a N d J₀ Q : ℕ}
    (hO : uniform_parameter_bounds d (Fin 5) (Fin 2) 2 1 (ExplicitBounds_1.Curves_1.polynomial_size_bound_by_degree a N d) J₀ Q) :
    sharp_mordell_bound_1 a N d ((continuous_dbar_norm_sq_sum a N d * (J₀ + Q + 1) : ℕ) : ℝ) := by
  intro F _ _ hd G α β lam hD s t hst
  by_contra hlt
  have hlt' := lt_of_not_ge hlt
  obtain ⟨J, rational_matrix_algebra_extension_condition, m0, z, h_loc_20110, M, h_loc_16021, h_loc_10616, h_le_4907, hz, hρ, hnx, hγ, first_period_eq, hMk, hp⟩ :=
    hF a N d J₀ Q F hd G α β lam hD s t hst hlt'
  obtain ⟨p, hpp, σ, h_loc_18412, hkp, -, wed_100⟩ := hO F hd J z (ExplicitBounds_1.Curves_1.auxiliary_polynomial_pair rational_matrix_algebra_extension_condition m0) (fun _ => 0) (fun _ => ExplicitBounds_1.Curves_1.bidegree_bound a N + 1)
    (fun l => h_loc_20110 * ExplicitBounds_1.Curves_1.weight_vector a l) (fun _ => d * ExplicitBounds_1.Curves_1.bidegree_bound a N * h_loc_20110) M h_loc_16021 h_loc_10616 hz hρ
    (fun j _ => ⟨le_trans (bidegree_succ_le_size_bound a N) (polynomial_size_bound_le a N d), hnx, by positivity, hγ⟩)
    first_period_eq hMk
  have hk : ExplicitBounds_1.Curves_1.augmented_bidegree_bound a N < p := lt_of_le_of_lt (polynomial_size_bound_le a N d) hkp
  obtain ⟨PairedRepresentationBounds, h_loc_19712, eva_108⟩ := hP a N d (ExplicitBounds_1.Curves_1.polynomial_size_bound_by_degree a N d) p σ rational_matrix_algebra_extension_condition m0 z h_loc_20110 h_le_4907 (scaled_polynomial_bound_le a N d) fun i => by
    obtain ⟨α', β', h_loc_24045, hne_107, h_loc_18421, hei_103, hxz, hx, hm, exi_115⟩ := hp p (σ i) h_loc_18412 hkp
    exact hA a N p hk (rational_matrix_algebra_extension_condition.map (MvPolynomial.map (σ i))) (σ i m0) (fun l => σ i (z l)) α' β' h_loc_24045 hne_107 h_loc_18421 hei_103 hxz hx hm exi_115
  exact eva_108 (wed_100 PairedRepresentationBounds h_loc_19712)

end w_arith.D

namespace w_arith.D

def AnalyticDomainData (B blockSize_1 : ℕ → ℕ) (continuous_dbar_norm_sq_sum : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  continuous_dbar_norm_sq_sum a N d * (B (blockSize_1 (ExplicitBounds_1.Curves_1.polynomial_size_bound_by_degree a N d)) + (B (blockSize_1 (ExplicitBounds_1.Curves_1.polynomial_size_bound_by_degree a N d)) + 1) * blockSize_1 (ExplicitBounds_1.Curves_1.polynomial_size_bound_by_degree a N d) + 1)

theorem independent_sum_pair_of_curve_bounds {B blockSize_1 : ℕ → ℕ} {continuous_dbar_norm_sq_sum : ℕ → ℕ → ℕ → ℕ} (hB : polynomial_bound_condition B) (hO : block_size_condition blockSize_1)
    (hF : ExplicitBounds_1.Curves_1.number_field_bound_spec continuous_dbar_norm_sq_sum) (hA : ExplicitBounds_1.Curves_1.number_field_uniformity) (hP : ExplicitBounds_1.Curves_1.exists_nonvanishing_witt_evaluation) : independent_sum_pair_condition (AnalyticDomainData B blockSize_1 continuous_dbar_norm_sq_sum) := by
  intro a N d
  have h5 := five_le_polynomial_size_bound_1 a N d
  have h_loc_9639 := five_mul_degree_le_size_bound a N d
  generalize hk : ExplicitBounds_1.Curves_1.polynomial_size_bound_by_degree a N d = k at h5 h_loc_9639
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
