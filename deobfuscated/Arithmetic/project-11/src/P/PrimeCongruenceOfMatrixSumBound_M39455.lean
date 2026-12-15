import P.SupportCardLeOfTotalDegree_M09776
import P.PrimeFactorSumEqLogNatAbs_M98938
import P.AdaptedCoefficientsReindex_M61457
import P.ResidualIdealBoundLeOne_M99090
import P.DifferentialCoverTransform_M70656
import P.SiegelUniformizationOfFamily_M15248
import P.ExistsClearedNumerator_M92248
import P.AbsoluteValueExtensionEstimate_M20073
import P.PairedIntegralsNonneg_M29632
import P.SqrtRadiusLe_M44105
import P.ExponentialDecayLeInvSqrt_M04019
import P.AffineRelationSystem_M56484
import P.WittCoordinateLift_M64596
import P.ScaleParametersAdmissible_M59619
import P.ExistsBoundedIntEvalNeZero_M71008
import P.MatrixListProdBound_M52671
import P.DisjointAverageNormDistBounds_M58801

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.PrimeSumEstimates
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)
open Ari_102.Pri_101 (BoundedLatticePairs)
open Ari_102.Pri_101.prime_power_bound_condition (matrix_list_prod_bound list_prod_bound_map)

def lattice_pair_list_condition (T : FiniteVariableData) (s : Pri_101.RationalUltrascale) (m Q : ℕ) (J : ℝ) (𝒲 : List (BoundedLatticePairs (PrimeListAlgorithms.EtaleSolution T))) : Prop :=
  ∀ M : ℤ, M ≠ 0 → w_arith.derivation_finset_prod M ≤ m * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, w_arith.E.AdmissibleExponentData T Q J q y e →
    ∃ L : PrimeListAlgorithms.ValuedLatticeRealization T s m (fun v l => w_arith.derivation_finset_prod (y v l) / J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
        ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : PrimeLocalAnalysis.prime_measure_space_2 p) (ζ : number_field_zeta_condition.IndependentSum W T.n) (σ : ℝ)
          (E : G.NormalizedWeightCoordinates T.dep → PrimeLocalAnalysis.characteristic_locus → ZMod (p ^ T.n)), ¬ (p : ℤ) ∣ q * M ∧ Pri_101.BlockNormalForm ζ (σ ^ 2) ∧
          PrimeLocalAnalysis.siegel_uniformization_1 (fun ω α => E α ω) ∧ (m : ℝ) ≤ σ ∧ σ ^ 3 ≤ p ∧
          ∀ y' : T.V → T.ι → ℤ, (∀ v, w_arith.E.weighted_congruence_relation q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) →
            L.local_prime_weight_3 T 𝒲 ζ σ E fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {T : FiniteVariableData} {s : Pri_101.RationalUltrascale} {m Q' : ℕ} {𝒲 : List (BoundedLatticePairs (PrimeListAlgorithms.EtaleSolution T))}

theorem prime_congruence_of_matrix_sum_bound (K : ExplicitBounds_1.RationalUltrascale.LevelParameters d T.n) (hK : K.LargeParameterHypotheses) (hT : PrimeListAlgorithms.CubicSplittingHeightData T s m) (hQ : K.Q = 100 * m ^ 3)
    (hQ' : K.Q ^ 12 ≤ Q') (hw : ∀ x ∈ 𝒲, x.box_parametrization_principle (PrimeListAlgorithms.EtaleSolution.AffineRelationSystem T m)) (hsum : (𝒲.map matrix_list_prod_bound).sum ≤ 35 * m ^ 3) :
    lattice_pair_list_condition T s m Q' K.J 𝒲 := by
  have hN : K.LargeParameterBounds := hK.large_parameter_bounds
  obtain ⟨h_loc_20222, hlen, -⟩ := ExplicitBounds_1.RationalUltrascale.generator_depth_and_rule_bounds (K := K) (scale_parameters_admissible hT) hQ
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 fun h0 => by
    have := hT.index_mem
    norm_num [h0] at this
  have h_loc_17958 : m ≤ K.Q :=
    hQ ▸ (Nat.le_self_pow three_ne_zero m).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  intro M hM mul_map_div_of_fixed
  have h_le_2281 : |(M : ℝ)| ≤ Real.exp (K.Q * K.J) := (ExplicitBounds_1.abs_le_exp_of_log_bound mul_map_div_of_fixed).trans
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast h_loc_17958) hN.scale_j_pos.le))
  obtain ⟨a, haM, h_lt_44⟩ := hK.exists_prime_test_not_dvd h_loc_20222 (T.rules.map (·.ω)) M
    (by rwa [List.length_map]) hM h_le_2281
  refine ⟨a.q, a.q.2, haM, (hN.weight_sequence_bounds a.q a.mem).2, fun y e hy => ?_⟩
  obtain ⟨hle, hadm, -, -⟩ := ExplicitBounds_1.RationalUltrascale.admissible_exponent_estimate T a Q' y e hN hQ' hy
  obtain ⟨V⟩ := a.nonempty_weighted_level_representation hK h_loc_20222
  obtain ⟨L, hL⟩ := V.determinant_system_estimate T s m Q' y e hK (scale_parameters_admissible hT) hQ hQ' hy fun r hr =>
    h_lt_44 r.ω (List.mem_map.2 ⟨r, hr, rfl⟩) fun l => (hy.wt r hr l).imp_right And.left
  refine ⟨valued_lattice_realization L, ?_⟩
  let g : PrimeListAlgorithms.EtaleSolution T → G.WeightedResidueData T.dep (T.ι → ℤ) :=
    G.WeightedResidueData.map fun v : PrimeListAlgorithms.WittCoordinateLift T => ExplicitBounds_1.RationalUltrascale.exists_cleared_numerator a.q a.exponents_1 y e v.1
  have h_loc_2816 : ∀ x ∈ 𝒲.map (·.map g), x.box_parametrization_principle a.weighted_residue_condition := by
    intro x hx
    obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.1 hx
    exact BoundedLatticePairs.box_parametrization_principle.is_homogeneous_bind_bihomogeneous (q := fun i => a.weighted_residue_condition (g i)) (fun i hi => (BoundedLatticePairs.atom_satisfies_iff _ _).2 hi)
      ((hw x₀ hx₀).mono fun i hi => ⟨hadm i.y.1, hi.1, hi.2.1⟩)
  have log_height_le_of_size_bound : ((𝒲.map (·.map g)).map matrix_list_prod_bound).sum ≤ K.Q := by
    simp only [List.map_map, Function.comp_def, list_prod_bound_map, hQ]
    exact hsum.trans (Nat.mul_le_mul_right _ (by norm_num))
  obtain ⟨P, h_loc_19122, h_loc_3991, h_loc_14038, E, hE, h_loc_10644⟩ :=
    V.prime_test_of_size_bound hN h_loc_20222 (𝒲.map (·.map g)) M h_loc_2816 log_height_le_of_size_bound hM h_le_2281
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  have : NeZero ((P : ℕ) ^ T.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hunit : IsUnit ((a.q : ℕ) : ZMod ((P : ℕ) ^ T.n)) :=
    (ZMod.isUnit_iff_coprime _ _).2 <| Nat.Coprime.pow_right _ <|
      (Nat.coprime_primes a.q.2 P.2).2 fun hq => h_loc_3991 (Subtype.ext hq.symm)
  have hσ := hN.prime_sum_constant_bounds
  refine ⟨P, inferInstance, inferInstance, A.res P, K.level.weight_eq P, K.prime_sum_constant_2,
    ExplicitBounds_1.RationalUltrascale.residue_linear_combination_2 a.q a.exponents_1 0 E, ?_, ?_,
    ExplicitBounds_1.RationalUltrascale.siegel_uniformization_of_family a.exponents_1 0 E hunit hE, ?_, ?_, ?_⟩
  · intro hdvd
    rcases (Nat.prime_iff_prime_int.1 P.2).dvd_or_dvd hdvd with hd | hd
    · exact h_loc_3991 <| Subtype.ext <|
        (Nat.prime_dvd_prime_iff_eq P.2 a.q.2).1 (Int.natCast_dvd_natCast.1 hd)
    · exact h_loc_14038 hd
  · rw [hN.prime_sum_constant_sq]
    exact K.level.isExact P h_loc_19122
  · have h2 : 100 * (K.Q : ℝ) ≤ K.prime_sum_constant := by
      simpa using (hN.hundred_mul_pow_le_pow (i := 1) (j := 60) (by norm_num)).trans hN.q_pow_le
    have h1 : (m : ℝ) ≤ K.Q := by exact_mod_cast h_loc_17958
    linarith [hσ.1, hN.re_quadratic_form_pos]
  · calc K.prime_sum_constant_2 ^ 3 ≤ K.prime_sum_constant ^ 3 :=
          pow_le_pow_left₀ hN.prime_sum_constant_pos_1.le (by linarith [hσ.2, hN.prime_constant_pos]) 3
      _ ≤ _ := (hN.weight_sequence_bounds P h_loc_19122).1
  · intro y' hy' x hx
    have ten_101 : ∀ {N k e : ℕ} {z z' : ℤ}, e ≤ k → (a.q : ℤ) ^ e * z' ≡ z [ZMOD (N : ℤ)] →
        ((a.q : ℕ) : ZMod N) ^ k * ((z' : ℤ) : ZMod N) =
          ((z * ((a.q : ℕ) : ℤ) ^ (k - e) : ℤ) : ZMod N) := by
      intro N k e z z' he h
      have h₂ := (ZMod.intCast_eq_intCast_iff _ _ N).2 h
      push_cast at h₂ ⊢
      rw [← Nat.sub_add_cancel he, pow_add, mul_assoc, h₂, Nat.add_sub_cancel, mul_comm]
    have hfr : ∀ v, G.exists_fraction_of_adjoin_eq T.dep (fun l => ((y' v l : ℤ) : ZMod ((P : ℕ) ^ T.n)))
        (ExplicitBounds_1.RationalUltrascale.residue_linear_combination_2 a.q a.exponents_1 0 E) =
          ExplicitBounds_1.RationalUltrascale.residue_linear_combination_2 a.q a.exponents_1 (ExplicitBounds_1.RationalUltrascale.exists_cleared_numerator a.q a.exponents_1 y e v) E :=
      fun v => ExplicitBounds_1.RationalUltrascale.fraction_of_residue_adjoin a.exponents_1 _ E hunit _ fun l =>
        ten_101 (hle v l) (by rw [Nat.cast_pow]; exact hy' v l)
    have h3 : (6 : ℝ) / (K.Q : ℝ) ^ 4 ≤ 1 / (1200 * (m : ℝ) ^ 6) := by
      have h_loc_16921 : (K.Q : ℝ) = 100 * (m : ℝ) ^ 3 := by exact_mod_cast hQ
      have h_loc_20933 : (1 : ℝ) ≤ (m : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hm1)
      rw [div_le_div_iff₀ (hN.q_pow_pos 4) (by positivity), h_loc_16921]
      nlinarith [mul_le_mul_of_nonneg_left h_loc_20933 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 6)]
    have hb := (h_loc_10644 _ (List.mem_map.2 ⟨x, hx, rfl⟩)).trans
      (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
    have h2 : (x.map g).eval (fun i => a.normalized_weight_vector i.y i.s i.t (i.β * K.prime_sum_constant_2) P E) =
        (x.map (G.WeightedResidueData.map fun v : PrimeListAlgorithms.WittCoordinateLift T =>
            fun l => ((y' v.1 l : ℤ) : ZMod ((P : ℕ) ^ T.n)))).eval
          (G.independent_residue_weight (K.level.weight_eq P) (ExplicitBounds_1.RationalUltrascale.residue_linear_combination_2 a.q a.exponents_1 0 E) K.prime_sum_constant_2) := by
      rw [BoundedLatticePairs.ring_expr_eval_map, BoundedLatticePairs.ring_expr_eval_map]
      congr 1
      funext i
      exact congrArg
          (fun F => (K.level.weight_eq P F (G.wt T.dep i.s i.t)).step (i.β * K.prime_sum_constant_2))
        (hfr i.y.1).symm
    rw [list_prod_bound_map] at hb
    have hL' : Con_101.val (x.eval (valued_lattice_realization L).val) =
        Con_101.val ((x.map g).eval V.weighted_residue_subobject) := hL x
    rwa [hL', ← h2]

theorem backward_orbit_bound_of_splitting {S : ExplicitBounds_1.PrimeCutoffData d T.n} {b C : ℕ} {J t : ℝ} (pre : ExplicitBounds_1.RationalUltrascale.PrimeCutoffBounds_1 S b C J t (100 * m ^ 3))
    (hT : PrimeListAlgorithms.CubicSplittingHeightData T s m) (tol : (100 * m ^ 3) ^ 12 ≤ Q') (hw : ∀ x ∈ 𝒲, x.box_parametrization_principle (PrimeListAlgorithms.EtaleSolution.AffineRelationSystem T m))
    (hsum : (𝒲.map matrix_list_prod_bound).sum ≤ 35 * m ^ 3) : lattice_pair_list_condition T s m Q' J 𝒲 :=
  prime_congruence_of_matrix_sum_bound (ExplicitBounds_1.RationalUltrascale.level_parameters_of_cutoff S b J t (100 * m ^ 3))
    ⟨pre.large_parameter_bounds, pre.finite_prime_family_spec, pre.prime_set_exp_bound, pre.prime_family_exp_condition⟩
    hT rfl tol hw hsum

end w_arith.PrimeSumEstimates
