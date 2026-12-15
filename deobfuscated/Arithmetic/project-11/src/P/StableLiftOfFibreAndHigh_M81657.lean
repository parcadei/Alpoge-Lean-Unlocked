import P.CombinedPolynomialBoundDominates_M21353
import P.DegreeProductIdentity_M26163
import P.MemWeightFiltrationMono_M65318
import P.MemWeightFiltrationMono_M88021
import P.PrimitiveRecursiveBoundSpec_M68965
import P.PairingDegreeBlockSize_M78569
import P.EtaleSolutionCombinedBound_M98778
import P.ExistsMonicDivisionDegreeBound_M40876
import P.AnalyticDomainData_M95459

noncomputable section

namespace ExplicitBounds_1.Curves_1

open w_arith w_arith.D

theorem curve_parameter_bound_transfer {continuous_dbar_norm_sq_sum : ℕ → ℕ → ℕ → ℕ} (hF : number_field_bound_spec continuous_dbar_norm_sq_sum) (hA : number_field_uniformity)
    (hP : exists_nonvanishing_witt_evaluation) {a N d J₀ Q : ℕ}
    (hO : uniform_parameter_bounds d (Fin 5) (Fin 2) 2 1 (polynomial_size_bound_by_degree a N d) J₀ Q) :
    sharp_mordell_bound_1 a N d ((continuous_dbar_norm_sq_sum a N d * (J₀ + Q + 1) : ℕ) : ℝ) := by
  intro F _ _ hd G α β lam hD s t hst
  by_contra hlt
  obtain ⟨J, rational_matrix_algebra_extension_condition, m0, z, h_loc_20110, M, h_loc_16021, h_loc_10616, h_le_4907, hz, hρ, hnx, hγ, first_period_eq, hMk, hp⟩ :=
    hF a N d J₀ Q F hd G α β lam hD s t hst (lt_of_not_ge hlt)
  obtain ⟨p, _, σ, h_loc_18412, hkp, -, wed_100⟩ := hO F hd J z (auxiliary_polynomial_pair rational_matrix_algebra_extension_condition m0) (fun _ => 0)
    (fun _ => bidegree_bound a N + 1) (fun l => h_loc_20110 * weight_vector a l)
    (fun _ => d * bidegree_bound a N * h_loc_20110) M h_loc_16021 h_loc_10616 hz hρ
    (fun _ _ => ⟨(D.bidegree_succ_le_size_bound a N).trans
      (D.polynomial_size_bound_le a N d), hnx, by positivity, hγ⟩) first_period_eq hMk
  have hk : augmented_bidegree_bound a N < p :=
    (D.polynomial_size_bound_le a N d).trans_lt hkp
  obtain ⟨PairedRepresentationBounds, h_loc_19712, eva_108⟩ := hP a N d (polynomial_size_bound_by_degree a N d) p σ rational_matrix_algebra_extension_condition m0 z h_loc_20110 h_le_4907
    (D.scaled_polynomial_bound_le a N d) fun i => by
      obtain ⟨α', β', h_loc_24045, hne_107, h_loc_18421, hei_103, hxz, hx, hm, exi_115⟩ := hp p (σ i) h_loc_18412 hkp
      exact hA a N p hk (rational_matrix_algebra_extension_condition.map (MvPolynomial.map (σ i))) (σ i m0) (fun l => σ i (z l)) α' β'
        h_loc_24045 hne_107 h_loc_18421 hei_103 hxz hx hm exi_115
  exact eva_108 (wed_100 PairedRepresentationBounds h_loc_19712)

def chart_degree_bound (B blockSize_1 : ℕ → ℕ) (continuous_dbar_norm_sq_sum : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  continuous_dbar_norm_sq_sum a N d * (B (blockSize_1 (polynomial_size_bound_by_degree a N d)) +
    (B (blockSize_1 (polynomial_size_bound_by_degree a N d)) + 1) * blockSize_1 (polynomial_size_bound_by_degree a N d) + 1)

theorem independent_sum_pair_of_curve_bounds {B blockSize_1 : ℕ → ℕ} {continuous_dbar_norm_sq_sum : ℕ → ℕ → ℕ → ℕ} (hB : polynomial_bound_condition B)
    (hO : block_size_condition blockSize_1)
    (hF : number_field_bound_spec continuous_dbar_norm_sq_sum) (hA : number_field_uniformity) (hP : exists_nonvanishing_witt_evaluation) :
    independent_sum_pair_condition (chart_degree_bound B blockSize_1 continuous_dbar_norm_sq_sum) := by
  intro a N d
  have h5 := D.five_le_polynomial_size_bound_1 a N d
  have h_loc_9639 := D.five_mul_degree_le_size_bound a N d
  generalize hk : polynomial_size_bound_by_degree a N d = k at h5 h_loc_9639
  have h_le_515 : k ≤ blockSize_1 k := le_trans (by nlinarith) (hO.1 k)
  have hc : uniform_parameter_bounds d (Fin 5) (Fin 2) 2 1 k (B (blockSize_1 k)) ((B (blockSize_1 k) + 1) * blockSize_1 k) :=
    hO.2 d (Fin 5) (Fin 2) 2 1 k _ _ (by simp; omega) (by simp; omega) (by omega) (by norm_num)
      (by omega) (by omega)
      (hB _ _ _ _ _ _ (by simp; omega) (by simp; omega) (by simp; omega) (by norm_num) (by omega)
        (by omega))
  subst hk
  exact curve_parameter_bound_transfer hF hA hP hc

theorem polynomial_computability : number_field_uniformity :=
  polynomial_condition_of_strong_condition curve_polynomial_estimate

def perfect_field_prime_bound (cartier_operator_of_perfect_field : ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  chart_degree_bound natural_parameter_bound_1 ArithmeticCoefficients.scaled_sum_of_pairing_degree_bounds (perfect_field_bound_transform cartier_operator_of_perfect_field)

def polynomial_degree_bound_11 : ℕ → ℕ → ℕ → ℕ := perfect_field_prime_bound arithmetic_degree_bound

theorem independent_sum_growth : independent_sum_pair_condition polynomial_degree_bound_11 :=
  independent_sum_pair_of_curve_bounds primitive_recursive_bound_spec ArithmeticCoefficients.pairing_degree_block_size arithmetic_degree_estimate_2
    polynomial_computability multivariate_polynomial_criterion_44

theorem stable_lift_of_fibre_and_high : exists_uniform_sharp_mordell_bound :=
  fun a N d => ⟨_, independent_sum_growth a N d⟩

end ExplicitBounds_1.Curves_1
