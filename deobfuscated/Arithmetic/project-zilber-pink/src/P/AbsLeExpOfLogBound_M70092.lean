import P.ModelLiftingPrinciples_M74246
import P.PrimePowPos_M66878

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E.SubmoduleLimitModel w_arith.E.BlockNormalForm
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)
open Ari_102.Pri_101 (BoundedLatticePairs)
open Ari_102.Pri_101.prime_power_bound_condition (matrix_list_prod_bound list_prod_bound_map)

theorem abs_le_exp_of_log_bound {M : ℤ} {c : ℝ} (h : w_arith.derivation_finset_prod M ≤ c) : |(M : ℝ)| ≤ Real.exp c := by
  have hpos : (0 : ℝ) < max 1 |(M : ℝ)| := lt_of_lt_of_le one_pos (le_max_left _ _)
  calc |(M : ℝ)| ≤ max 1 |(M : ℝ)| := le_max_right _ _
    _ = Real.exp (w_arith.derivation_finset_prod M) := (Real.exp_log hpos).symm
    _ ≤ Real.exp c := Real.exp_le_exp.2 h

theorem zmod_pow_mul_cancel {N q k e : ℕ} {y y' : ℤ} (he : e ≤ k)
    (h : (q : ℤ) ^ e * y' ≡ y [ZMOD (N : ℤ)]) :
    (q : ZMod N) ^ k * ((y' : ℤ) : ZMod N) = ((y * (q : ℤ) ^ (k - e) : ℤ) : ZMod N) := by
  have h₂ : (((q : ℤ) ^ e * y' : ℤ) : ZMod N) = ((y : ℤ) : ZMod N) :=
    (ZMod.intCast_eq_intCast_iff _ _ N).2 h
  have hk : (q : ZMod N) ^ k = (q : ZMod N) ^ (k - e) * (q : ZMod N) ^ e := by
    rw [← pow_add, Nat.sub_add_cancel he]
  push_cast at h₂ ⊢
  rw [hk, mul_assoc, h₂, mul_comm]

theorem core_height_condition_holds : core_height_condition := by
  intro logarithmic_bound_data natural_number_estimate_2 polynomial_parts residue_identity_1 h_loc_15081 finite_nnreal_bound finite_nnreal_condition prime_fintype_spec congruence
    liouville reduction number_field_finset_spec
  intro A d T K s m Q' hK hT hQ hQ'
  have hN : K.ScaleSeparationBounds_1 := hK.num
  obtain ⟨h_loc_20222, hlen, -⟩ := natural_number_estimate_2 T K s m hT hQ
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
  intro M hM mul_map_div_of_fixed
  have h_le_2281 : |(M : ℝ)| ≤ Real.exp (K.Q * K.J) :=
    (abs_le_exp_of_log_bound mul_map_div_of_fixed).trans
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast h_loc_17958) hN.scale_j_pos.le))
  obtain ⟨a, haM, h_lt_44⟩ := h_loc_15081 K T.dep T.τ hK h_loc_20222 (T.rules.map (·.ω)) M
    (by rw [List.length_map]; exact hlen) hM h_le_2281
  refine ⟨a.q, a.q.2, haM, (hN.exists_group_factorization a.q a.mem).2, ?_⟩
  intro y e hy
  obtain ⟨hle, hadm, -, -⟩ := polynomial_parts T a Q' y e hN hQ' hy
  obtain ⟨V⟩ := finite_nnreal_bound a hK h_loc_20222
  have exists_bounded_automorphy_factor_1 : ∀ r ∈ T.rules, a.admissible_prime_weights r.ω := fun r hr =>
    h_lt_44 r.ω (List.mem_map.2 ⟨r, hr, rfl⟩) fun l => (hy.wt r hr l).imp_right And.left
  obtain ⟨L, hL⟩ := number_field_finset_spec T a V s m Q' y e hN hT hQ hQ' hy exists_bounded_automorphy_factor_1 (finite_nnreal_condition a hN h_loc_20222 V)
    (prime_fintype_spec a hN h_loc_20222 V) (congruence a hK h_loc_20222 V) (liouville a hN h_loc_20222 V)
  refine ⟨L, ?_⟩
  obtain ⟨hw, hsum, -⟩ := logarithmic_bound_data.differential_membership_iff T s m hT
  let g : PrimeListAlgorithms.EtaleSolution T → G.WeightedResidueData T.dep (T.ι → ℤ) :=
    G.WeightedResidueData.map fun v : PrimeListAlgorithms.WittCoordinateLift T => auxiliary_variable_polynomial_transform a.q a.InvolutionPreservingRepresentation y e v.1
  have h_loc_2816 : ∀ x ∈ (PrimeListAlgorithms.differential_membership_iff T s).map (fun x => x.map g), x.box_parametrization_principle a.AffineRelationSystem := by
    intro x hx
    obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.1 hx
    exact BoundedLatticePairs.box_parametrization_principle.is_homogeneous_bind_bihomogeneous (q := fun i => a.AffineRelationSystem (g i)) (fun i hi => (BoundedLatticePairs.atom_satisfies_iff _ _).2 hi)
      ((hw x₀ hx₀).1.mono fun i hi => ⟨hadm i.y.1, ⟨hi.1, hi.2.1⟩⟩)
  have log_height_le_of_size_bound : (((PrimeListAlgorithms.differential_membership_iff T s).map fun x => x.map g).map matrix_list_prod_bound).sum ≤ K.Q := by
    rw [List.map_map]
    have hf : (matrix_list_prod_bound ∘ fun x : BoundedLatticePairs (PrimeListAlgorithms.EtaleSolution T) => x.map g) = matrix_list_prod_bound := funext fun x => list_prod_bound_map g x
    rw [hf, hQ]
    exact hsum.trans (Nat.mul_le_mul_right _ (by norm_num))
  obtain ⟨P, h_loc_19122, h_loc_3991, h_loc_14038, E', hle_121, h_loc_10644⟩ :=
    reduction a hN h_loc_20222 V ((PrimeListAlgorithms.differential_membership_iff T s).map fun x => x.map g) M h_loc_2816 log_height_le_of_size_bound hM h_le_2281
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  haveI : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  haveI : NeZero ((P : ℕ) ^ T.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hunit : IsUnit ((a.q : ℕ) : ZMod ((P : ℕ) ^ T.n)) := by
    have hcop : Nat.Coprime (a.q : ℕ) ((P : ℕ) ^ T.n) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_primes a.q.2 P.2).2 fun h => h_loc_3991 (Subtype.ext h.symm))
    exact (ZMod.isUnit_iff_coprime _ _).2 hcop
  have hσ := hN.sigma_bounds_in_terms_of_lambda
  refine ⟨(P : ℕ), inferInstance, inferInstance, A.res P, K.S.ζ' P, K.sig, shear_residue_pair a.q a.InvolutionPreservingRepresentation 0 E',
    ?_, ?_, (residue_identity_1 ((P : ℕ) ^ T.n) a.q a.InvolutionPreservingRepresentation 0 E' hunit).1 hle_121, ?_, ?_, ?_⟩
  · intro hdvd
    have hPp : Prime ((P : ℕ) : ℤ) := Nat.prime_iff_prime_int.1 P.2
    rcases hPp.dvd_or_dvd hdvd with h | h
    · exact h_loc_3991 (Subtype.ext ((Nat.prime_dvd_prime_iff_eq P.2 a.q.2).1 (Int.natCast_dvd_natCast.1 h)))
    · exact h_loc_14038 h
  · rw [hN.sigma_sq_eq_kappa]
    exact K.S.exact P h_loc_19122
  · have h1 : (m : ℝ) ≤ K.Q := by exact_mod_cast h_loc_17958
    have h2 : 100 * (K.Q : ℝ) ≤ K.lam := by
      have h := hN.mul_pow_le_of_mul_le (i :=   1) (j := 60) (by norm_num)
      rw [pow_one] at h
      exact h.trans hN.scale_product_le_lambda
    linarith [hσ.1, hN.re_quadratic_form_pos]
  · calc K.sig ^ 3 ≤ K.lam ^ 3 :=
          pow_le_pow_left₀ hN.one_le_signature.le (by linarith [hσ.2, hN.eventually_lambda_pos]) 3
      _ ≤ _ := (hN.exists_group_factorization P h_loc_19122).1
  · intro y' hy'
    have hfr : ∀ v, G.exists_fraction_of_adjoin_eq T.dep (fun l => ((y' v l : ℤ) : ZMod ((P : ℕ) ^ T.n))) (shear_residue_pair a.q a.InvolutionPreservingRepresentation 0 E') =
        shear_residue_pair a.q a.InvolutionPreservingRepresentation (auxiliary_variable_polynomial_transform a.q a.InvolutionPreservingRepresentation y e v) E' := fun v =>
      (residue_identity_1 ((P : ℕ) ^ T.n) a.q a.InvolutionPreservingRepresentation (auxiliary_variable_polynomial_transform a.q a.InvolutionPreservingRepresentation y e v) E' hunit).2 _ fun l =>
        zmod_pow_mul_cancel (hle v l) (by rw [Nat.cast_pow]; exact hy' v l)
    have h3 : (6 : ℝ) / (K.Q : ℝ) ^ 4 ≤ 1 / (1200 * (m : ℝ) ^ 6) := by
      have h_loc_16921 : (K.Q : ℝ) = 100 * (m : ℝ) ^ 3 := by exact_mod_cast hQ
      have h_loc_20933 : (1 : ℝ) ≤ (m : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hm1)
      rw [div_le_div_iff₀ (hN.prime_pow_pos 4) (by positivity), h_loc_16921]
      have finite_prime_condition_of_max_valuation_diff : (100 * (m : ℝ) ^ 3) ^ 4 = 10 ^ 8 * ((m : ℝ) ^ 6 * (m : ℝ) ^ 6) := by ring
      rw [finite_prime_condition_of_max_valuation_diff]
      nlinarith [mul_le_mul_of_nonneg_left h_loc_20933 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 6)]
    intro x hx
    have h1 := h_loc_10644 _ (List.mem_map.2 ⟨x, hx, rfl⟩)
    rw [list_prod_bound_map] at h1
    have h2 : (x.map g).eval (fun i => a.specializes_of_normalized_monomials i.y i.s i.t (i.β * K.sig) P E') =
        (x.map (G.WeightedResidueData.map fun v : PrimeListAlgorithms.WittCoordinateLift T => fun l => ((y' v.1 l : ℤ) : ZMod ((P : ℕ) ^ T.n)))).eval
          (G.independent_residue_weight (K.S.ζ' P) (shear_residue_pair a.q a.InvolutionPreservingRepresentation 0 E') K.sig) := by
      rw [BoundedLatticePairs.ring_expr_eval_map, BoundedLatticePairs.ring_expr_eval_map]
      congr 1
      funext i
      show (K.S.ζ' P (shear_residue_pair a.q a.InvolutionPreservingRepresentation (auxiliary_variable_polynomial_transform a.q a.InvolutionPreservingRepresentation y e i.y.1) E') (G.wt T.dep i.s i.t)).step (i.β * K.sig) =
        (K.S.ζ' P (G.exists_fraction_of_adjoin_eq T.dep (fun l => ((y' i.y.1 l : ℤ) : ZMod ((P : ℕ) ^ T.n))) (shear_residue_pair a.q a.InvolutionPreservingRepresentation 0 E'))
          (G.wt T.dep i.s i.t)).step (i.β * K.sig)
      rw [hfr]
    have hb := h1.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
    rw [h2] at hb
    rw [hL x]
    exact hb

end w_arith.E.RationalUltrascale
