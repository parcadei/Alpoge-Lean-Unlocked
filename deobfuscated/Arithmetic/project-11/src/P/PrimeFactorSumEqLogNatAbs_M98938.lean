import P.ExistsClearedNumerator_M92248
import P.PrimeLogProductBound_M11911
import P.GeneratorLabelUnique_M40186
import P.ResidualIdealBoundLeOne_M99090

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds_1.RationalUltrascale
open Ari_102 w_arith w_arith.E
open Ari_102.Pri_101 (BoundedLatticePairs)
open Ari_102.Pri_101.prime_power_bound_condition (matrix_list_prod_bound)

private theorem prime_factor_sum_eq_log_nat_abs (x : ℤ) : w_arith.derivation_finset_prod x = Real.log (x.natAbs : ℝ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [w_arith.derivation_finset_prod]
  · have h1 : (1 : ℝ) ≤ |(x : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hx
    rw [w_arith.derivation_finset_prod, max_eq_right h1, Nat.cast_natAbs, Int.cast_abs]

private theorem sum_fin_eq_list_map_sum {α : Type} (F : α → ℝ) :
    ∀ l : List α, ∑ i : Fin l.length, F l[i] = (l.map F).sum
  | [] => by simp
  | a :: l => by
    change ∑ i : Fin (l.length + 1), F (a :: l)[(i : ℕ)] = _
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, ← sum_fin_eq_list_map_sum F l]
    simp

private theorem large_prime_sum_lower_bounds {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {K : LevelParameters d n} {m : ℕ}
    (h : K.LargeParameterBounds) (hQ : K.Q = 100 * m ^ 3) :
    3 * (K.number_field_rank_parameter 2 * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.prime_sum_constant_2 * K.J) ∧
      4 ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.prime_sum_constant_2 * K.J) := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · have := h.hundred_le_Q
      simp [hQ, h0] at this
    · exact h0
  have hσ := h.prime_sum_constant_bounds.1
  have homogeneous_pred := h.one_le_prime_sum_constant
  have blo_104 : 100 * (K.Q : ℝ) ^ 2 ≤ K.J :=
    (h.hundred_mul_pow_le_pow (by norm_num : 2 < 60)).trans h.scale_power_mul_succ_le
  have h_loc_16921 : (K.Q : ℝ) ^ 2 = 10000 * (m : ℝ) ^ 6 := by
    rw [show (K.Q : ℝ) = 100 * (m : ℝ) ^ 3 by exact_mod_cast hQ]
    ring
  have h_loc_16021 := h.scale_j_pos
  have h_le_3401 : 57 / 100 * (K.prime_sum_constant * K.J) ≤ K.prime_sum_constant_2 * K.J := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hσ h_loc_16021.le
  rw [h_loc_16921] at blo_104
  rw [LevelParameters.log_bound_eq_prime_sum_div_pow, h_loc_16921, one_div_mul_eq_div, le_div_iff₀ (by positivity),
    le_div_iff₀ (by positivity)]
  refine ⟨?_, by nlinarith⟩
  calc 3 * (K.prime_sum_constant / (10000 * (m : ℝ) ^ 6) * K.J) * (1200 * (m : ℝ) ^ 6)
      = 9 / 25 * (K.prime_sum_constant * K.J) := by field_simp; ring
    _ ≤ _ := by nlinarith

private theorem weighted_log_error_estimate {κ : Type} [Fintype κ] (lm ln g : κ → ℝ) {σ J γ R I Ψ₁ h_loc_7115 E ε : ℝ}
    (hσ : 0 < σ) (blo_104 : 0 < J) (abv_100 : ∑ i, (lm i * (g i * σ) * R - ln i) ≤ I)
    (hL : I ≤ γ * σ * J * R - Ψ₁ - h_loc_7115 + E) (hE : E ≤ ε * (σ * J)) :
    ((∑ i, lm i / J * g i) - γ) * R ≤
      ∑ i, ln i / (σ * J) - Ψ₁ / (σ * J) - h_loc_7115 / (σ * J) + ε := by
  have hc : 0 < σ * J := mul_pos hσ blo_104
  have eA : ∑ i, lm i * (g i * σ) * R = σ * J * ((∑ i, lm i / J * g i) * R) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  rw [Finset.sum_sub_distrib, eA] at abv_100
  rw [← Finset.sum_div, ← sub_div, ← sub_div, ← sub_le_iff_le_add, le_div_iff₀ hc]
  linarith

theorem PrimeTestData.WeightedLevelRepresentation.determinant_system_estimate {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} (T : w_arith.FiniteVariableData)
    {K : LevelParameters d T.n} {a : PrimeTestData K T.dep T.τ} (V : a.WeightedLevelRepresentation) (s :
        Pri_101.RationalUltrascale)
    (m Q' : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ) (h : K.LargeParameterHypotheses)
    (hyp : determinant_system_condition.AdmissibleScaleParameters T s m) (hQ : K.Q = 100 * m ^ 3) (hQ' : K.Q ^ 12 ≤ Q')
    (wed_100 : AdmissibleExponentData T Q' K.J a.q y e) (h_lt_44 : ∀ r ∈ T.rules, a.admissible_residue_weights r.ω) :
    ∃ L : determinant_system_condition.AlmostSuperadditiveObservable T s m (fun v l => w_arith.derivation_finset_prod (y v l) / K.J) (35 * m ^ 3)
        (1 / (1200 * (m : ℝ) ^ 6)),
      ∀ x : BoundedLatticePairs (determinant_system_condition.residue_space T), Con_101.val (x.eval L.value) =
        Con_101.val ((x.map (G.WeightedResidueData.map fun v : determinant_system_condition.residue_index_type T =>
          exists_cleared_numerator a.q a.exponents_1 y e v.1)).eval V.weighted_residue_subobject) := by
  have hU := h.large_parameter_bounds
  obtain ⟨hs, -, h_le_3337⟩ := generator_depth_and_rule_bounds (K := K) hyp hQ
  obtain ⟨-, hadm, hz, h_loc_18716⟩ := admissible_exponent_estimate T a Q' y e hU hQ' wed_100
  obtain ⟨hlo_101, h_le_1883⟩ := large_prime_sum_lower_bounds hU hQ
  have hc : 0 < K.prime_sum_constant_2 * K.J := mul_pos hU.prime_sum_constant_pos_1 hU.scale_j_pos
  have hε : 0 ≤ K.number_field_rank_parameter 2 * K.J := mul_nonneg (hU.log_scale_pos 2).le hU.scale_j_pos.le
  set is_term_eval_section : determinant_system_condition.residue_space T → G.WeightedResidueData T.dep (T.ι → ℤ) :=
    G.WeightedResidueData.map fun v : determinant_system_condition.residue_index_type T => exists_cleared_numerator a.q a.exponents_1 y e v.1 with hat
  let pt : Option T.V → T.ι → ℤ := fun o => o.elim 0 (exists_cleared_numerator a.q a.exponents_1 y e)
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ o, a.BoundedAdjointLattice (pt o)
    | none => fun l => by
      simp only [pt, Option.elim, Pi.zero_apply, Int.cast_zero, abs_zero]
      positivity
    | some v => hadm v
  have h_loc_15247 : ∀ x : BoundedLatticePairs (determinant_system_condition.residue_space T), A.GeneratedSublattice (x.eval
      fun b => V.weighted_residue_subobject (is_term_eval_section b)) := by
    intro x
    induction x with
    | atom b => exact DenseRationalPlaceSystem.generated_sublattice_act _ ((V.rep_weight_parity _ _).2 _)
    | sup x x' ih ih' => exact DenseRationalPlaceSystem.generated_sublattice_sup ih ih'
    | inf x x' ih ih' => exact DenseRationalPlaceSystem.generated_sublattice_inf ih ih'
  have h_loc_2816 : ∀ {b}, determinant_system_condition.residue_space.BoundedAdjointLattice T m b → a.weighted_residue_condition (is_term_eval_section b) :=
      fun hb => ⟨hadm _, hb.1, hb.2.1⟩
  have h_loc_2289 : ∀ {x : BoundedLatticePairs (determinant_system_condition.residue_space T)}, x.box_parametrization_principle (determinant_system_condition.residue_space.BoundedAdjointLattice T m)
      → (x.map is_term_eval_section).box_parametrization_principle a.weighted_residue_condition :=
    fun hx => BoundedLatticePairs.box_parametrization_principle.is_homogeneous_bind_bihomogeneous (q' := a.weighted_residue_condition) (g := fun b => BoundedLatticePairs.atom (is_term_eval_section b)) (fun _ hb => h_loc_2816 hb) hx
  have house_zero_2 : ∀ s t β, is_term_eval_section ⟨0, s, t, β⟩ = ⟨0, s, t, β⟩ := fun s t β => by
    simp only [hat, G.WeightedResidueData.map]
    exact congrArg (fun z => (⟨z, s, t, β⟩ : G.WeightedResidueData T.dep (T.ι → ℤ))) hz
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ r ∈ T.rules, ∀ f ∈ r.pl, 0 ≤ f.g * s.N * K.prime_sum_constant_2 := fun r hr f hf =>
    mul_nonneg ((h_le_3337 r hr).2 f hf).2.1 hU.prime_sum_constant_pos_1.le
  have h_loc_9963 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ¬ (a.q : ℕ) ∣ (y r.z f.ϖ).natAbs :=
      fun r hr f hf hd =>
    ((wed_100.height_data_reindex r hr).1 f hf).2.1 (Int.natCast_dvd.2 hd)
  refine ⟨{
    carrier := A.M.Sub Unit
    value := fun b => V.weighted_residue_subobject (is_term_eval_section b)
    slope := fun o S => a.masked_submodule_weight (pt o) S / (K.prime_sum_constant_2 * K.J)
    input_output_data := fun S S' => PrimeCounting_1.local_subspace_distance_1 A a.q S S' / (K.prime_sum_constant_2 * K.J)
    reindex_sigma := fun r f S S' =>
      PrimeIndexedFamilies.local_pair_weight_1 A (y r.z f.ϖ).natAbs (f.g * s.N * K.prime_sum_constant_2) S S' /
          (K.prime_sum_constant_2 * K.J)
    lower_bound_eq :=
        fun x x' => div_nonneg (PrimeCounting_1.prime_lipschitz_criteria.prime_index_condition_5 A d a.q a.Λ _ _ (h_loc_15247 x)
          (h_loc_15247 x')).1 hc.le
    measure_bound_2 := fun r hr f hf S S' => by
      have h1 := (PrimeIndexedFamilies.prime_finset_principle.1 A (y r.z f.ϖ).natAbs _ S S' (parabolic_lie_automorphism_exp_of_nilpotent_ad r hr f hf)).2
      rw [div_le_iff₀ hc, prime_factor_sum_eq_log_nat_abs]
      calc _ ≤ _ := h1
        _ = _ := by field_simp [hU.scale_j_pos.ne']
    auxiliary_measure_bound := fun r hr f hf S S' S'' => by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (PrimeIndexedFamilies.prime_finset_principle.2.1 A _ _ S S' S'' (parabolic_lie_automorphism_exp_of_nilpotent_ad r hr f hf))
          hc.le
    measure_le := fun r hr f hf x x' S => by
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right ((PrimeCounting_1.prime_lipschitz_criteria.local_pair_weight_1 A d a.q _ _ (h_loc_15247 x)
          (h_loc_15247 x')).2.1 _ _ S
        (parabolic_lie_automorphism_exp_of_nilpotent_ad r hr f hf) (h_loc_9963 r hr f hf)).1 hc.le
    measure_bound_eq := fun r hr f hf x x' S => by
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right ((PrimeCounting_1.prime_lipschitz_criteria.local_pair_weight_1 A d a.q _ _ (h_loc_15247 x)
          (h_loc_15247 x')).2.1 _ _ S
        (parabolic_lie_automorphism_exp_of_nilpotent_ad r hr f hf) (h_loc_9963 r hr f hf)).2 hc.le
    height_bound_of_mul_le := fun o x hx hw => by
      have h1 := V.masked_weight_eval_le hU hs (pt o) (x.map is_term_eval_section) (exists_ad_nilpotent_eigenvector_of_row_pairings o) (h_loc_2289 hx)
        (by rw [Pri_101.prime_power_bound_condition.list_prod_bound_map, hQ]; omega)
      rw [BoundedLatticePairs.ring_expr_eval_map] at h1
      exact (div_le_iff₀ hc).2 (h1.trans (by linarith))
    matrix_bound_eq := fun o x x' => by
      have h1 := div_le_div_of_nonneg_right
        (PrimeCounting_1.prime_lipschitz_criteria.prime_index_condition_5 A d a.q (a.move (pt o) • a.Λ) _ _ (h_loc_15247 x) (h_loc_15247
            x')).2 hc.le
      have h4 : 4 / (K.prime_sum_constant_2 * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) := (div_le_iff₀ hc).2 h_le_1883
      simp only [add_div] at h1
      simp only [PrimeTestData.masked_submodule_weight]
      linarith
    matrix_eq_zero := fun o b hb hf => by
      have h_mem_2233 : (is_term_eval_section b).y = pt o ∨ ((is_term_eval_section b).y = 0 ∧ (is_term_eval_section b).s ≤ (is_term_eval_section b).t) ∨
          (pt o = 0 ∧ integer_vector_condition K a.q a.exponents_1 (is_term_eval_section b).y) := by
        rcases o with _ | v
        · exact Or.inr (Or.inr ⟨rfl, h_loc_18716 _ (hb.2.2.2 hf)⟩)
        · rcases (hf : b.y = (v, true) ∨ determinant_system_condition.residue_space.FunctionFieldFrameBounds T b) with h1 | ⟨h0, hst⟩
          · left
            change exists_cleared_numerator a.q a.exponents_1 y e b.y.1 = _
            rw [h1]
            rfl
          · refine Or.inr (Or.inl ⟨?_, hst⟩)
            change exists_cleared_numerator a.q a.exponents_1 y e b.y.1 = 0
            rw [h0]
            exact hz
      have h1 := V.masked_weight_lower_bound hU hs (pt o) (is_term_eval_section b) (exists_ad_nilpotent_eigenvector_of_row_pairings o) (h_loc_2816 hb) h_mem_2233
      rw [le_div_iff₀ hc]
      linarith
    continuity := fun r hr f hf => by
      obtain ⟨h_linIndep_45, hg0, h_loc_7537⟩ := (h_le_3337 r hr).2 f hf
      have hpos := ((wed_100.height_data_reindex r hr).1 f hf).1
      have h1 := V.divisible_coordinate_bound h hs (exists_cleared_numerator a.q a.exponents_1 y e r.z) f.ϖ (y r.z
          f.ϖ).natAbs
        (f.g * s.N) (G.o097893 T.dep {f.ϖ} * s.A - r.θ * s.N)
        (fun β => if G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β ∈ ({f.ϖ} : Finset T.ι) then 1 else 0) (hadm r.z) h_linIndep_45
        (mul_pos hpos (pow_pos (by exact_mod_cast a.q.2.pos) _))
        (dvd_mul_of_dvd_left (Int.natAbs_dvd.2 dvd_rfl) _) hg0 h_loc_7537
        (fun β => by simp only [Finset.mem_singleton])
      have e1 : is_term_eval_section (G.RationalUltrascale.mab_100 T.dep s (0 : determinant_system_condition.residue_index_type T) {f.ϖ} (f.g +
          r.θ)) =
          ⟨0, fun β => if G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β ∈ ({f.ϖ} : Finset T.ι) then 1 else 0, 0,
            G.o097893 T.dep {f.ϖ} * s.A - r.θ * s.N - f.g * s.N⟩ := by
        change (⟨exists_cleared_numerator a.q a.exponents_1 y e T.o,
          fun β => if G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β ∈ ({f.ϖ} : Finset T.ι) then 1 else 0, 0,
          G.o097893 T.dep {f.ϖ} * s.A - (f.g + r.θ) * s.N⟩ : G.WeightedResidueData T.dep (T.ι →
              ℤ)) = _
        rw [hz]
        congr 1
        ring
      rw [e1, div_le_iff₀ hc]
      exact h1.trans (by linarith)
    liouville := fun r hr x x' hx hx' _ _ hw hβ h_loc_11894 => by
      obtain ⟨hω, -⟩ := h_le_3337 r hr
      have hw' : matrix_list_prod_bound (x.map is_term_eval_section) + matrix_list_prod_bound (x'.map is_term_eval_section) ≤ K.Q := by
        rw [Pri_101.prime_power_bound_condition.list_prod_bound_map, Pri_101.prime_power_bound_condition.list_prod_bound_map, hQ]
        omega
      have h_loc_22479 : ∀ l, r.ω l ≠ T.τ l → exists_cleared_numerator a.q a.exponents_1 y e r.z l = 0 :=
          fun l hl => by
        rcases wed_100.wt r hr l with h1 | ⟨-, h0⟩
        · exact absurd h1 hl
        · simp only [exists_cleared_numerator, h0, zero_mul]
      have hL := V.local_bound_of_density_zero hU hs (exists_cleared_numerator a.q a.exponents_1 y e r.z) r.ω (r.γ * s.N)
          (x.map is_term_eval_section)
        (x'.map is_term_eval_section) (hadm r.z) (h_lt_44 r hr) hω h_loc_22479 (h_loc_2289 hx) (h_loc_2289 hx') hw'
        (fun β => by rw [BoundedLatticePairs.ring_expr_eval_map, ← house_zero_2]; exact hβ β)
        (by rw [BoundedLatticePairs.ring_expr_eval_map, BoundedLatticePairs.ring_expr_eval_map, ← house_zero_2]; exact h_loc_11894)
      rw [BoundedLatticePairs.ring_expr_eval_map, BoundedLatticePairs.ring_expr_eval_map] at hL
      have hcop : Pairwise fun i j : Fin r.pl.length =>
          Nat.Coprime (y r.z r.pl[i].ϖ).natAbs (y r.z r.pl[j].ϖ).natAbs :=
              by
        intro i j hij
        have hlo_148 := (wed_100.height_data_reindex r hr).2
        rcases lt_or_gt_of_ne hij with h1 | h1
        · exact Int.isCoprime_iff_gcd_eq_one.1 (List.pairwise_iff_getElem.1 hlo_148 i j i.2 j.2 h1)
        · exact Nat.Coprime.symm
            (Int.isCoprime_iff_gcd_eq_one.1 (List.pairwise_iff_getElem.1 hlo_148 j i j.2 i.2 h1))
      have abv_100 := (PrimeCounting_1.prime_lipschitz_criteria.local_pair_weight_1 A d a.q _ _ (h_loc_15247 x) (h_loc_15247 x')).2.2 (Fin
          r.pl.length)
        (fun i => (y r.z r.pl[i].ϖ).natAbs) (fun i => r.pl[i].g * s.N * K.prime_sum_constant_2)
        (fun i => parabolic_lie_automorphism_exp_of_nilpotent_ad r hr _ (List.getElem_mem i.2)) (fun i => h_loc_9963 r hr _ (List.getElem_mem i.2))
        hcop
      simp only [← prime_factor_sum_eq_log_nat_abs] at abv_100
      have key := weighted_log_error_estimate (κ := Fin r.pl.length)
          (fun i => w_arith.derivation_finset_prod (y r.z r.pl[i].ϖ))
        (fun i => PrimeIndexedFamilies.local_pair_weight_1 A (y r.z r.pl[i].ϖ).natAbs (r.pl[i].g * s.N * K.prime_sum_constant_2)
          (x.eval fun b => V.weighted_residue_subobject (is_term_eval_section b)) (x'.eval fun b => V.weighted_residue_subobject (is_term_eval_section b)))
        (fun i => r.pl[i].g * s.N) hU.prime_sum_constant_pos_1 hU.scale_j_pos
        (R := Con_101.rel (x.eval fun b => V.weighted_residue_subobject (is_term_eval_section b))
          (x'.eval fun b => V.weighted_residue_subobject (is_term_eval_section b)))
        abv_100 hL (ε := 1 / (1200 * (m : ℝ) ^ 6)) (by linarith only [hlo_101, hε])
      rw [← sum_fin_eq_list_map_sum, ← sum_fin_eq_list_map_sum]
      exact key }, fun x => congrArg Con_101.val (BoundedLatticePairs.ring_expr_eval_map V.weighted_residue_subobject is_term_eval_section x).symm⟩

end ExplicitBounds_1.RationalUltrascale
