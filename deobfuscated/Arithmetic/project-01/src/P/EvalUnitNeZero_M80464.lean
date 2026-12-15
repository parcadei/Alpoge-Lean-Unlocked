import Mathlib
import P.PolynomialAtlasHypotheses_M98368
import P.ExistsSIntegerToValuationSubring_M56658
import P.ScaledCorrectionsMemValuationSubringHo_M58626

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.P
namespace MonicProducts

open Polynomial Filter Topology

noncomputable section

theorem eval_unit_ne_zero {u : Pol_101} (hu : IsUnit u) : ev u ≠ 0 := (hu.map ev).ne_zero

theorem nat_cast_ne_zero (n : ℕ) (hn : n ≠ 0) : (n : Pol_101) ≠ 0 := by
  intro h
  have h2 := congrArg ev h
  rw [map_natCast, map_zero] at h2
  exact hn (by exact_mod_cast h2)

theorem substitution_one (f : Pol_101) : exists_integral_tuple_nonvanishing 1 f = f := by
  obtain ⟨_, g, hg, rfl⟩ := f
  apply Subtype.ext
  show (((g ∘ fun t : ℂ => t ^ ((1 : ℕ+) : ℕ)) : ℂ → ℂ) : period_function_space) = ((g : ℂ → ℂ) : period_function_space)
  congr 1
  funext t
  simp

theorem polynomial_embedding_comp (h0 : local_matrix_subgroup) (e e' : ℕ+) : (exists_integral_tuple_nonvanishing e').comp (exists_integral_tuple_nonvanishing e) = exists_integral_tuple_nonvanishing (e' * e) :=
  RingHom.ext fun f => h0.1 e' e f

theorem root_multiplicity_iterate_derivative (p : ℂ[X]) (t : ℂ) :
    ∀ k, k ≤ p.rootMultiplicity t →
      (derivative^[k] p).rootMultiplicity t = p.rootMultiplicity t - k := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have scaled_root_bound : (derivative^[k] p).IsRoot t :=
      (rootMultiplicity_pos'.mp (by omega)).2
    rw [Function.iterate_succ_apply', derivative_rootMultiplicity_of_root scaled_root_bound, h1]
    omega

theorem exists_root_lift_of_specialization (h0 : local_matrix_subgroup) (h1 : scaled_corrections_mem_valuation_subring) (ν : ℕ) :
    ∀ (F : Pol_101[X]) (frame_residual : ℂ), F.map ev ≠ 0 → (F.map ev).rootMultiplicity frame_residual = ν → 0 < ν →
      ∃ (e : ℕ+) (y : Pol_101), ev y = frame_residual ∧ (F.map (exists_integral_tuple_nonvanishing e)).IsRoot y := by
  classical
  have : IsDomain Pol_101 := h0.2.2.2
  refine Nat.strong_induction_on ν ?_
  intro ν ih F frame_residual hF hν hpos
  have hd : ((derivative^[ν-1] F).map ev).rootMultiplicity frame_residual = 1 := by
    rw [← iterate_derivative_map, root_multiplicity_iterate_derivative _ _ _ (by omega), hν]
    omega
  obtain ⟨mixed_anticommutator_eq_scaled_delta, hy1, hr1⟩ := h1 _ frame_residual hd
  obtain ⟨G, hG⟩ : ∃ G : Pol_101[X], G = taylor mixed_anticommutator_eq_scaled_delta F := ⟨_, rfl⟩
  have h_loc_20355 : G.map ev = taylor frame_residual (F.map ev) := by
    rw [hG, map_taylor, hy1]
  have hne_106 : taylor frame_residual (F.map ev) ≠ 0 := by rwa [Ne, taylor_eq_zero]
  have trace_bound_of_entry_bounds : (taylor frame_residual (F.map ev)).natTrailingDegree = ν := by
    rw [← hν, rootMultiplicity_eq_natTrailingDegree, taylor_apply]
  have h_lt_914 : ∀ l, l < ν → ev (G.coeff l) = 0 := by
    intro l hl
    have h2 : (G.map ev).coeff l = 0 := by
      rw [h_loc_20355]; exact coeff_eq_zero_of_lt_natTrailingDegree (by omega)
    rwa [coeff_map] at h2
  have h_ne_zero_1131 : ev (G.coeff ν) ≠ 0 := by
    have h2 : (G.map ev).coeff ν ≠ 0 := by
      rw [h_loc_20355, ← trace_bound_of_entry_bounds]; exact trailingCoeff_nonzero_iff_nonzero.mpr hne_106
    rwa [coeff_map] at h2
  have harnack_imaginary_part : G.coeff (ν - 1) = 0 := by
    have h2 : (derivative^[ν-1] F).eval mixed_anticommutator_eq_scaled_delta = 0 := hr1
    rw [← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul, nsmul_eq_mul,
      ← taylor_coeff, ← hG] at h2
    exact (mul_eq_zero.mp h2).resolve_left (nat_cast_ne_zero _ (Nat.factorial_ne_zero _))
  by_cases h_loc_19828 : G.coeff 0 = 0
  · refine ⟨1, mixed_anticommutator_eq_scaled_delta, hy1, ?_⟩
    have hm : F.map (exists_integral_tuple_nonvanishing 1) = F := by
      conv_rhs => rw [← Polynomial.map_id (p := F)]
      congr 1
      exact RingHom.ext substitution_one
    rw [hm, IsRoot.def, ← taylor_coeff_zero, ← hG]
    exact h_loc_19828
  choose! k u hu hku using h0.2.1
  have h_loc_19071 : 0 ∈ (Finset.range ν).filter (fun l => G.coeff l ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpos, h_loc_19828⟩
  obtain ⟨analytic_at_of_local_condition, h_arg_6358, stable_subspace_of_commuting_span⟩ := ((Finset.range ν).filter (fun l => G.coeff l ≠ 0)).exists_min_image
    (fun l => (k (G.coeff l) : ℚ) / ((ν - l : ℕ) : ℚ)) ⟨0, h_loc_19071⟩
  have hlo_200 : analytic_at_of_local_condition < ν := Finset.mem_range.mp (Finset.mem_filter.mp h_arg_6358).1
  have h_ne_zero_218 : G.coeff analytic_at_of_local_condition ≠ 0 := (Finset.mem_filter.mp h_arg_6358).2
  obtain ⟨p, u0, hu0, h_arg_11625, h_le_2342⟩ : ∃ (p : ℕ) (u0 : Pol_101), IsUnit u0 ∧ G.coeff analytic_at_of_local_condition = polynomial_atlas_data ^ p * u0 ∧
      ∀ l, l < ν → G.coeff l ≠ 0 → p * (ν - l) ≤ k (G.coeff l) * (ν - analytic_at_of_local_condition) := by
    refine ⟨k (G.coeff analytic_at_of_local_condition), u (G.coeff analytic_at_of_local_condition), hu _ h_ne_zero_218, hku _ h_ne_zero_218, ?_⟩
    intro l hl dependent_of_height_axioms
    have h := stable_subspace_of_commuting_span l (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl, dependent_of_height_axioms⟩)
    rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < ν - analytic_at_of_local_condition))
      (by exact_mod_cast (by omega : 0 < ν - l))] at h
    exact_mod_cast h
  have hp : 0 < p := by
    rcases Nat.eq_zero_or_pos p with h | h
    · exfalso
      have h3 := h_lt_914 analytic_at_of_local_condition hlo_200
      rw [h_arg_11625, h, pow_zero, one_mul] at h3
      exact eval_unit_ne_zero hu0 h3
    · exact h
  obtain ⟨e, he⟩ : ∃ e : ℕ+, (e : ℕ) = ν - analytic_at_of_local_condition := ⟨⟨ν - analytic_at_of_local_condition, by omega⟩, rfl⟩
  have h_exists_56 : ∀ l, ∃ c : Pol_101, polynomial_atlas_data ^ (p * ν) * c = exists_integral_tuple_nonvanishing e (G.coeff l) * polynomial_atlas_data ^ (p * l) := by
    intro l
    by_cases dependent_of_height_axioms : G.coeff l = 0
    · exact ⟨0, by rw [dependent_of_height_axioms, map_zero, mul_zero, zero_mul]⟩
    by_cases h_arg_10533 : ν ≤ l
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h_arg_10533
      exact ⟨exists_integral_tuple_nonvanishing e (G.coeff (ν + d)) * polynomial_atlas_data ^ (p * d), by rw [mul_add, pow_add]; ring⟩
    · have hl : l < ν := by omega
      have hm := h_le_2342 l hl dependent_of_height_axioms
      have hle : p * ν ≤ (e : ℕ) * k (G.coeff l) + p * l := by
        have h5 : p * (ν - l) + p * l = p * ν := by rw [← mul_add, Nat.sub_add_cancel hl.le]
        rw [he]
        calc p * ν = p * (ν - l) + p * l := h5.symm
          _ ≤ k (G.coeff l) * (ν - analytic_at_of_local_condition) + p * l := Nat.add_le_add_right hm _
          _ = (ν - analytic_at_of_local_condition) * k (G.coeff l) + p * l := by rw [mul_comm]
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      refine ⟨polynomial_atlas_data ^ d * exists_integral_tuple_nonvanishing e (u (G.coeff l)), ?_⟩
      have hgl := hku _ dependent_of_height_axioms
      conv_rhs => rw [hgl]
      rw [map_mul, map_pow, atlas_transform_eq_pow, ← pow_mul]
      calc polynomial_atlas_data ^ (p * ν) * (polynomial_atlas_data ^ d * exists_integral_tuple_nonvanishing e (u (G.coeff l)))
          = polynomial_atlas_data ^ (p * ν + d) * exists_integral_tuple_nonvanishing e (u (G.coeff l)) := by ring
        _ = polynomial_atlas_data ^ ((e : ℕ) * k (G.coeff l) + p * l) * exists_integral_tuple_nonvanishing e (u (G.coeff l)) := by rw [← hd]
        _ = polynomial_atlas_data ^ ((e : ℕ) * k (G.coeff l)) * exists_integral_tuple_nonvanishing e (u (G.coeff l)) * polynomial_atlas_data ^ (p * l) := by ring
  choose c hc using h_exists_56
  have htne : ∀ n : ℕ, polynomial_atlas_data ^ n ≠ 0 := fun n => pow_ne_zero n polynomial_atlas_data_ne_zero
  have h_loc_13031 : c ν = exists_integral_tuple_nonvanishing e (G.coeff ν) := by
    have h2 := hc ν
    rw [mul_comm (exists_integral_tuple_nonvanishing e _)] at h2
    exact mul_left_cancel₀ (htne _) h2
  have h_loc_517 : c (ν - 1) = 0 := by
    have h2 := hc (ν - 1)
    rw [harnack_imaginary_part, map_zero, zero_mul] at h2
    exact (mul_eq_zero.mp h2).resolve_left (htne _)
  have h_loc_18872 : c analytic_at_of_local_condition = exists_integral_tuple_nonvanishing e u0 := by
    have h2 := hc analytic_at_of_local_condition
    rw [h_arg_11625, map_mul, map_pow, atlas_transform_eq_pow, ← pow_mul] at h2
    have h3 : (e : ℕ) * p + p * analytic_at_of_local_condition = p * ν := by
      rw [he, mul_comm, ← mul_add, Nat.sub_add_cancel hlo_200.le]
    have h4 : polynomial_atlas_data ^ (p * ν) * c analytic_at_of_local_condition = polynomial_atlas_data ^ (p * ν) * exists_integral_tuple_nonvanishing e u0 := by
      rw [h2, ← h3]; ring
    exact mul_left_cancel₀ (htne _) h4
  have hc_gt : ∀ l, ν < l → ev (c l) = 0 := by
    intro l hl
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hl
    have h2 := hc (ν + d + 1)
    have h4 : polynomial_atlas_data ^ (p * ν) * c (ν + d + 1) =
        polynomial_atlas_data ^ (p * ν) * (exists_integral_tuple_nonvanishing e (G.coeff (ν + d + 1)) * polynomial_atlas_data ^ (p * (d + 1))) := by
      rw [h2, show p * (ν + d + 1) = p * ν + p * (d + 1) by ring, pow_add]; ring
    rw [mul_left_cancel₀ (htne _) h4, map_mul, map_pow, eval_polynomial_atlas_eq_zero,
      zero_pow (Nat.mul_pos hp (Nat.succ_pos d)).ne', mul_zero]
  have h_lt_252 : ∀ l, G.natDegree < l → c l = 0 := by
    intro l hl
    have h2 := hc l
    rw [coeff_eq_zero_of_natDegree_lt hl, map_zero, zero_mul] at h2
    exact (mul_eq_zero.mp h2).resolve_left (htne _)
  obtain ⟨N, hN⟩ : ∃ N, N = G.natDegree + 1 := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : Pol_101[X], H = ∑ l ∈ Finset.range N, C (c l) * X ^ l := ⟨_, rfl⟩
  have h_loc_1738 : ∀ l, H.coeff l = c l := by
    intro l
    rw [hH, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with h
    · rfl
    · exact (h_lt_252 l (by omega)).symm
  have h_loc_10250 : ∀ l, (H.map ev).coeff l = ev (c l) := fun l => by rw [coeff_map, h_loc_1738]
  have h_ne_zero_206 : (H.map ev).coeff ν ≠ 0 := by rw [h_loc_10250, h_loc_13031, evaluation_preserved_by_nonvanishing_lift]; exact h_ne_zero_1131
  have h_ne_zero_110 : H.map ev ≠ 0 := fun h => h_ne_zero_206 (by rw [h, coeff_zero])
  have exists_weighted_homogeneous_monic_relation : (H.map ev).natDegree = ν := by
    apply le_antisymm
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro l hl
      rw [h_loc_10250]
      exact hc_gt l hl
    · exact le_natDegree_of_ne_zero h_ne_zero_206
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (H.map ev) (by
    rw [degree_eq_natDegree h_ne_zero_110, exists_weighted_homogeneous_monic_relation]; exact_mod_cast hpos.ne')
  have h_lt_203 : 0 < (H.map ev).rootMultiplicity z := (rootMultiplicity_pos h_ne_zero_110).mpr hz
  have h_lt_1267 : (H.map ev).rootMultiplicity z < ν := by
    by_contra hcon
    rw [not_lt] at hcon
    obtain ⟨q, hq⟩ := (le_rootMultiplicity_iff h_ne_zero_110).mp hcon
    have tan_101 : q ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hq
      exact h_ne_zero_110 hq
    have h_loc_3709 : q.natDegree = 0 := by
      have h2 := congrArg natDegree hq
      rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero z)) tan_101, natDegree_pow,
        natDegree_X_sub_C, exists_weighted_homogeneous_monic_relation] at h2
      omega
    have h_ne_zero_1133 : q.coeff 0 ≠ 0 := fun h => tan_101 (by rw [eq_C_of_natDegree_eq_zero h_loc_3709, h, C_0])
    rw [eq_C_of_natDegree_eq_zero h_loc_3709, sub_eq_add_neg, ← C_neg] at hq
    have hc1 := congrArg (fun P => P.coeff (ν - 1)) hq
    have nor_101 := congrArg (fun P => P.coeff analytic_at_of_local_condition) hq
    simp only [coeff_mul_C, coeff_X_add_C_pow] at hc1 nor_101
    rw [h_loc_10250, h_loc_517, map_zero, show ν - (ν - 1) = 1 by omega, pow_one,
      Nat.choose_symm (by omega : 1 ≤ ν), Nat.choose_one_right] at hc1
    have h_loc_8439 : z = 0 := by
      rcases mul_eq_zero.mp hc1.symm with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact neg_eq_zero.mp h
        · exact absurd (by exact_mod_cast h) hpos.ne'
      · exact absurd h h_ne_zero_1133
    rw [h_loc_10250, h_loc_18872, evaluation_preserved_by_nonvanishing_lift, h_loc_8439, neg_zero, zero_pow (by omega : ν - analytic_at_of_local_condition ≠ 0), zero_mul,
      zero_mul] at nor_101
    exact eval_unit_ne_zero hu0 nor_101
  obtain ⟨e', y2, hy2, rea_104⟩ := ih _ h_lt_1267 H z h_ne_zero_110 rfl h_lt_203
  refine ⟨e' * e, exists_integral_tuple_nonvanishing e' (exists_integral_tuple_nonvanishing e mixed_anticommutator_eq_scaled_delta) + polynomial_atlas_data ^ (p * e') * y2, ?_, ?_⟩
  · rw [map_add, map_mul, map_pow, eval_polynomial_atlas_eq_zero, zero_pow (Nat.mul_pos hp e'.pos).ne', zero_mul,
      add_zero, evaluation_preserved_by_nonvanishing_lift, evaluation_preserved_by_nonvanishing_lift, hy1]
  have h_loc_18399 : (G.map ((exists_integral_tuple_nonvanishing e').comp (exists_integral_tuple_nonvanishing e))).natDegree < N := by
    have h2 := natDegree_map_le (f := (exists_integral_tuple_nonvanishing e').comp (exists_integral_tuple_nonvanishing e)) (p := G)
    omega
  have h_loc_1383 : (H.map (exists_integral_tuple_nonvanishing e')).natDegree < N := by
    have h2 := natDegree_map_le (f := exists_integral_tuple_nonvanishing e') (p := H)
    have h3 : H.natDegree ≤ G.natDegree := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro l hl
      rw [h_loc_1738]
      exact h_lt_252 l hl
    omega
  have key : (G.map ((exists_integral_tuple_nonvanishing e').comp (exists_integral_tuple_nonvanishing e))).eval (polynomial_atlas_data ^ (p * e') * y2) = 0 := by
    have h_loc_5090 := rea_104
    rw [IsRoot.def, eval_eq_sum_range' h_loc_1383] at h_loc_5090
    rw [eval_eq_sum_range' h_loc_18399]
    calc ∑ i ∈ Finset.range N, (G.map ((exists_integral_tuple_nonvanishing e').comp (exists_integral_tuple_nonvanishing e))).coeff i * (polynomial_atlas_data ^ (p * e') * y2) ^ i
        = ∑ i ∈ Finset.range N, exists_integral_tuple_nonvanishing e' (polynomial_atlas_data ^ (p * ν)) * ((H.map (exists_integral_tuple_nonvanishing e')).coeff i * y2 ^ i) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [coeff_map, coeff_map, h_loc_1738, RingHom.comp_apply]
          have hci := congrArg (exists_integral_tuple_nonvanishing e') (hc i)
          simp only [map_mul, map_pow] at hci ⊢
          rw [atlas_transform_eq_pow] at hci ⊢
          linear_combination (-(y2 ^ i)) * hci
      _ = exists_integral_tuple_nonvanishing e' (polynomial_atlas_data ^ (p * ν)) * ∑ i ∈ Finset.range N, (H.map (exists_integral_tuple_nonvanishing e')).coeff i * y2 ^ i := by
          rw [Finset.mul_sum]
      _ = 0 := by rw [h_loc_5090, mul_zero]
  rw [← polynomial_embedding_comp h0, IsRoot.def, add_comm]
  rw [hG, map_taylor, taylor_eval, RingHom.comp_apply] at key
  exact key

theorem polynomial_bound_of_integral_corrections (h0 : local_matrix_subgroup) (h1 : scaled_corrections_mem_valuation_subring) : root_lift_after_polynomial_map := by
  intro F frame_residual hF hr
  exact exists_root_lift_of_specialization h0 h1 _ F frame_residual hF rfl ((Polynomial.rootMultiplicity_pos hF).mpr hr)

end

end MonicProducts

theorem polynomial_factorization_property : root_lift_after_polynomial_map := MonicProducts.polynomial_bound_of_integral_corrections local_matrix_subgroup_property scaled_corrections_mem_valuation_subring_holds

end EllipticFunctionArithmetic.P
