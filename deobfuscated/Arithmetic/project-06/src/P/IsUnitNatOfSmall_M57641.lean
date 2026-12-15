import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766
import P.LogarithmicBoundData_M65696

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)
open Ari_102.Pri_101 (BoundedLatticePairs)
open Ari_102.Pri_101.prime_power_bound_condition (matrix_list_prod_bound list_prod_bound_map)

namespace matrix_scale_transfer

theorem eval_congr_on_support {α L : Type} [Lattice L] {f f' : α → L} {q : α → Prop} {x : BoundedLatticePairs α} (hx : x.box_parametrization_principle q)
    (h : ∀ i, q i → f i = f' i) : x.eval f = x.eval f' := by
  induction x with
  | atom i => exact h i hx
  | sup x y ih ih' => exact congrArg₂ (· ⊔ ·) (ih hx.1) (ih' hx.2)
  | inf x y ih ih' => exact congrArg₂ (· ⊓ ·) (ih hx.1) (ih' hx.2)

theorem is_unit_nat_of_small {p q : ℕ} [Fact p.Prime] (hq : q.Prime) (eva_108 : q ≠ p) :
    IsUnit ((q : ℕ) : witt_vector_ring p) := by
  refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
  rw [← WittVector.constantCoeff_apply, map_natCast]
  intro h
  have h' := (CharP.cast_eq_zero_iff (PrimeLocalAnalysis.padic_matrix_set_transform p) p q).1 h
  exact eva_108 ((Nat.prime_dvd_prime_iff_eq Fact.out hq).1 h').symm

end matrix_scale_transfer

open matrix_scale_transfer in
theorem core_height_condition_holds : core_height_condition := by
  intro natural_number_estimate_2 polynomial_parts residue_identity_1 h_loc_15081 finite_nnreal_bound finite_nnreal_condition prime_fintype_spec congruence
    liouville reduction number_field_finset_spec A T K s m Q' hK hT h_ne_79 hQ hQ' M hM mul_map_div_of_fixed
  have hN : K.ScaleSeparationBounds_1 := hK.num
  obtain ⟨h_loc_20222, hlen, hcard, -, select_player_value, hlo_127, h_arg_4603, h_arg_4015⟩ := natural_number_estimate_2 T K s m hT hQ
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · have h := hT.index_mem
      rw [h0] at h
      norm_num at h
    · exact h0
  have h_loc_17958 : m ≤ K.Q := by
    rw [hQ]
    calc m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
      _ ≤ 100 * m ^ 3 := Nat.le_mul_of_pos_left _ (by norm_num)
  have h_loc_2104 : log_residue_norm M ≤ K.Q * K.J :=
    mul_map_div_of_fixed.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h_loc_17958) hN.scale_j_pos.le)
  obtain ⟨a, haM, h_lt_44⟩ := h_loc_15081 K T.dep T.τ hK h_loc_20222 (T.rules.map (·.ω)) M
    (by rw [List.length_map]; exact hlen) hM h_loc_2104
  refine ⟨a.q, a.q.2, a.le, ?_⟩
  intro y e hy
  obtain ⟨m₀, c, hc⟩ := polynomial_parts T a Q' M select_player_value y e hK hQ' hlo_127 hcard hy
  obtain ⟨V⟩ := finite_nnreal_bound a hK h_loc_20222
  have exists_bounded_automorphy_factor_1 : ∀ r ∈ T.rules, r.z ∈ select_player_value ∧ a.admissible_prime_weights r.ω := fun r hr =>
    ⟨h_arg_4603 r hr, h_lt_44 r.ω (List.mem_map.2 ⟨r, hr, rfl⟩) fun l => (hy.wt r hr l).imp_right And.left⟩
  obtain ⟨L, hL⟩ := number_field_finset_spec T a V s m Q' M m₀ select_player_value y e c hN hT h_ne_79 hQ hM haM hy exists_bounded_automorphy_factor_1 hc
    (finite_nnreal_condition a hN h_loc_20222 V) (prime_fintype_spec a hN h_loc_20222 V) (congruence a hN h_loc_20222 V) (liouville a hN h_loc_20222 V)
  refine ⟨L, ?_⟩
  obtain ⟨hw, hsum, -⟩ := w_arith.E.RationalUltrascale.logarithmic_bound_data.differential_membership_iff T s m hT
  let g : E.PrimeListAlgorithms.EtaleSolution T → G.WeightedResidueData T.dep (T.ι → K.C → ℤ) :=
    G.WeightedResidueData.map fun v : E.PrimeListAlgorithms.WittCoordinateLift T => c v.1
  have h_loc_2816 : ∀ x ∈ (E.PrimeListAlgorithms.differential_membership_iff T s).map (fun x => x.map g), x.box_parametrization_principle a.AffineRelationSystem := by
    intro x hx
    obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.1 hx
    exact BoundedLatticePairs.box_parametrization_principle.is_homogeneous_bind_bihomogeneous (q := fun i => a.AffineRelationSystem (g i)) (fun i hi => (BoundedLatticePairs.atom_satisfies_iff _ _).2 hi)
      ((hw x₀ hx₀).1.mono fun i hi => ⟨hc.adm i.y.1, ⟨hi.1, hi.2.1⟩⟩)
  have log_height_le_of_size_bound : (((E.PrimeListAlgorithms.differential_membership_iff T s).map fun x => x.map g).map matrix_list_prod_bound).sum ≤ K.Q := by
    rw [List.map_map]
    have hf : (matrix_list_prod_bound ∘ fun x : BoundedLatticePairs (E.PrimeListAlgorithms.EtaleSolution T) => x.map g) = matrix_list_prod_bound :=
      funext fun x => list_prod_bound_map g x
    rw [hf, hQ]
    exact hsum.trans (Nat.mul_le_mul_right _ (by norm_num))
  obtain ⟨P, h_loc_19122, h_loc_3991, h_loc_14038, h_loc_542, E', hle_121, h_loc_10644⟩ :=
    reduction a hN h_loc_20222 V ((E.PrimeListAlgorithms.differential_membership_iff T s).map fun x => x.map g) M h_loc_2816 log_height_le_of_size_bound hM h_loc_2104 m₀ hc.ne.1
      hc.ne.2
  have h_loc_10071 : IsUnit (((a.q : ℕ) : ℕ) : witt_vector_ring P.1) :=
    is_unit_nat_of_small a.q.2 fun h => h_loc_3991 (Subtype.ext h.symm)
  obtain ⟨w, h_loc_15996, com_102⟩ :=
    residue_identity_1 K T.dep P E' (fun l => P.2 m₀ * ((a.q : ℕ) : witt_vector_ring P.1) ^ a.InvolutionPreservingRepresentation l) h_loc_19122 hle_121 fun l =>
      h_loc_542.mul (h_loc_10071.pow _)
  have hσ := hN.sigma_bounds_in_terms_of_lambda
  refine ⟨(P.1 : ℕ), inferInstance, ⟨P.1.2.ne_zero⟩, A.exists_residue_specialization P, K.S.ζ P.1, K.S.ξ P.1, K.sig, K.S.lam,
    P.2, NormalizedWeightCoordinates T.dep × K.C, inferInstance, inferInstance, E', w, fun h => h_loc_3991 (Subtype.ext h), h_loc_14038,
    ?_, hle_121, h_loc_15996, ?_, ?_, ?_⟩
  · rw [BlockMatrixModel.ScaleSeparationBounds_1.sigma_sq_eq_kappa]
    exact K.S.cont P h_loc_19122
  · have h1 : (m : ℝ) ≤ K.Q := by exact_mod_cast h_loc_17958
    have h2 : 100 * (K.Q : ℝ) ≤ K.lam := by
      have h := hN.mul_pow_le_of_mul_le (i :=   1) (j := 60) (by norm_num)
      rw [pow_one] at h
      exact h.trans hN.scale_product_le_lambda
    linarith [hσ.1, hN.re_quadratic_form_pos]
  · calc K.sig ^ 3 ≤ K.lam ^ 3 :=
          pow_le_pow_left₀ hN.one_le_signature.le (by linarith [hσ.2, hN.eventually_lambda_pos]) 3
      _ ≤ _ := (hN.exists_group_factorization P h_loc_19122).1
  · intro y' hy' x hx
    have hyz : ∀ v ∈ select_player_value, ∀ l, P.2 m₀ * ((a.q : ℕ) : witt_vector_ring P.1) ^ a.InvolutionPreservingRepresentation l * y' v l =
        P.2 (K.val (c v l)) := by
      intro v wed_100 l
      rw [hc.val v wed_100 l, map_mul, map_mul, map_pow, map_natCast, ← hy' v l,
        ← pow_sub_mul_pow _ (hc.le v l)]
      ring
    have h3 : (6 : ℝ) / (K.Q : ℝ) ^ 4 ≤ 1 / (1200 * (m : ℝ) ^ 6) := by
      have h_loc_16921 : (K.Q : ℝ) = 100 * (m : ℝ) ^ 3 := by exact_mod_cast hQ
      have h_loc_20933 : (1 : ℝ) ≤ (m : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hm1)
      rw [div_le_div_iff₀ (hN.prime_pow_pos 4) (by positivity), h_loc_16921]
      have finite_prime_condition_of_max_valuation_diff : (100 * (m : ℝ) ^ 3) ^ 4 = 10 ^ 8 * ((m : ℝ) ^ 6 * (m : ℝ) ^ 6) := by ring
      rw [finite_prime_condition_of_max_valuation_diff]
      nlinarith [mul_le_mul_of_nonneg_left h_loc_20933 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 6)]
    have h1 := h_loc_10644 _ (List.mem_map.2 ⟨x, hx, rfl⟩)
    rw [list_prod_bound_map] at h1
    have h2 : (x.map g).eval (fun i => specializes_of_normalized_monomials K i.y i.s i.t (i.β * K.sig) P E') =
        (x.map (G.WeightedResidueData.map fun v : E.PrimeListAlgorithms.WittCoordinateLift T => y' v.1)).eval
          (weighted_residue_subobject (K.S.ξ P.1) E' w K.sig) := by
      rw [BoundedLatticePairs.ring_expr_eval_map, BoundedLatticePairs.ring_expr_eval_map]
      exact eval_congr_on_support (h_arg_4015 x hx) fun i hi => (com_102 (c i.y.1) (y' i.y.1) i.s i.t i.β
        (hyz i.y.1 hi)).symm
    have hb := h1.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
    rw [h2] at hb
    rw [hL x]
    exact hb

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
