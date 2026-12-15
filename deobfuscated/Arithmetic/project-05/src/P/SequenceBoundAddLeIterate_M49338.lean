module
public import P.ExistsAlgebraHomOnGeneratedSubalgebra_M54859
public import P.HomogeneousFamilySizeEstimate_M31381
public import P.PowAndMulLeIterate_M98712
public import P.EffectiveCosetPolynomialBound_M49177
public import P.FiniteSupportLogSupPlaces_M69173
public import P.Jump_M35996
public import P.LeadingTermEqNegSumOfRoot_M39436
import P.AevalSmulOfHomogeneous_M19194
import P.FgAdjoinAndIsTranscendenceBasis_M56140
import P.AdjoinEqTopOfConsecutiveOrders_M71365

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1
open NumberField Height Module MvPolynomial

namespace EffectiveForm_1
open w_arith.V.EffectiveForm_1

private theorem sequence_bound_add_le_iterate {G : ℕ → ℕ} (hG : Num_100 G) (y b : ℕ) :
    sequence_bound_2 (growth_index G) y + b ≤ G^[99] (y + b) := by
  have h1 : 1 ≤ G^[16] (y + b) := le_trans (by omega) (hG.add_le_iterate_succ_of_le_iterate_2 16 (y + b))
  have ha : growth_index G y + 1 ≤ G^[17] (y + b) :=
    hG.lev_100 (hG.iterate_le_size_add_mul le_rfl (Nat.le_add_right y b)) h1
  have hp : (growth_index G y + 1) ^ (growth_index G y + 1) ≤ G^[18] (y + b) := hG.pow_le_span_bounded_monomials ha ha
  have hy : y ≤ G^[18] (y + b) := (Nat.le_add_right y b).trans (hG.le_iterate_of_growth 18 _)
  have hb : b ≤ G^[18] (y + b) := (Nat.le_add_left b y).trans (hG.le_iterate_of_growth 18 _)
  exact hG.up (hG.lev_100 (max_le hy hp) hb) (by norm_num)

private theorem iterate_le_enlarged_bound {G G' : ℕ → ℕ} (blo_104 : theta_locus_at 4 G G') {g b c m x : ℕ} (hgb : g ≤ b)
    (hc : c ≤ G g) (hm : m ≤ (sequence_bound_2 (growth_index G))^[c] (G g)) (hx : x ≤ G^[99] (m + b)) :
    x ≤ G' b := by
  have hG := blo_104.1
  refine hx.trans ((hG.1.iterate 99 (Nat.add_le_add_right hm b)).trans ?_)
  refine (hG.iterate_le_jump_1 (b := b) (n := c)
    (x := fun j => (sequence_bound_2 (growth_index G))^[j] (G g) + b) ?_ ?_ ?_).trans ?_
  · exact hc.trans (hG.iterate_le_size_add_mul (i := 1) (by norm_num) hgb)
  · have h1 : G g ≤ G^[1] b := hG.1 hgb
    exact hG.up (hG.lev_100 h1 (hG.le_iterate_of_growth 1 b)) (by norm_num)
  · intro j _
    simp only [Function.iterate_succ_apply']
    exact sequence_bound_add_le_iterate hG _ _
  · have h := hG.iterate_jump_le_add 1 3 b
    simp only [Function.iterate_one] at h
    exact h.trans (blo_104.2 b)

private lemma log_mul_le_add_log {a a' M U : ℝ} (ha : 0 ≤ a) (idempotent_1 : a ≤ a') (ha' : 1 ≤ a') (hM : 1 ≤ M)
    (hMU : M ≤ U) :
    Real.log (a * M) ≤ Real.log a' + Real.log U := by
  rw [← Real.log_mul (by positivity) (by linarith)]
  rcases ha.eq_or_lt with h | h
  · rw [← h, zero_mul, Real.log_zero]
    exact Real.log_nonneg (by nlinarith)
  · exact Real.log_le_log (by positivity) (mul_le_mul idempotent_1 hMU (by linarith) (by linarith))

end EffectiveForm_1

open EffectiveForm_1 w_arith.V.EffectiveForm_1 in
theorem field_extension_principle_4 : effective_faltings_cosets_4 := by
  classical
  intro G G' blo_104 h_loc_23921 hlift hgen htan h_loc_7363 scaled_root_bound h_loc_9818 g k _ _ θ r ι _ ρ deg hρ ω hlo_122 qs e hq
    he lie_bracket_eq_zero_of_ne hs F _ _ _ z hz log_height_le_of_size_bound
  have hG : Num_100 G := blo_104.1
  have hL : Pol_100.EquivariantRadialContraction G := h_loc_23921 G fun _ => le_rfl
  have h_loc_8439 : z ≠ 0 := by
    rintro rfl
    apply log_height_le_of_size_bound
    have h := hs.aeval_smul_of_homogeneous (0 : F) (0 : Fin (r + 1) → F)
    simp only [zero_mul, zero_pow he.ne'] at h
    exact h
  obtain ⟨o, ho⟩ := Function.ne_iff.mp h_loc_8439
  set B : Finset (Fin (r + 1)) := Finset.univ.filter fun b => z b ≠ 0 with h_arg_4920
  have hB : ∀ b, b ∈ B ↔ z b ≠ 0 := fun b => by simp [h_arg_4920]
  obtain ⟨_, -, -, ⟨intermediate_field_matrix_condition_8⟩⟩ := number_field_polynomial_size_bound hG hL hlift hgen htan (h_loc_7363 G fun _ => le_rfl)
    hlo_122.adjoin_eq_top_of_consecutive_orders hlo_122.specialization_of_nonzero_coeff hlo_122.succ_rank_le_genus ρ deg hρ hlo_122.equation_complexity_bound qs hq lie_bracket_eq_zero_of_ne
    z hz o ho B hB
  obtain ⟨N, h_loc_2025, S, R, lie_103, hN, hR, h_le_2444, h_arg_619, dimension_eq, h_loc_4271⟩ :=
    homogeneous_family_size_estimate hG hL hρ ω hlo_122 hs log_height_le_of_size_bound hB le_rfl intermediate_field_matrix_condition_8 (scaled_root_bound G fun _ => le_rfl)
  obtain ⟨h_arg_1104, dimension_eq_1, analytic_norm_bound_eq, hframes⟩ :=
    homogeneous_family_size_bound hG hL hρ ω hlo_122 hq hs log_height_le_of_size_bound hB le_rfl intermediate_field_matrix_condition_8
  have h_loc_20058 : Field.subgroup_growth_condition (G^[12] intermediate_field_matrix_condition_8.m) (fun t : intermediate_field_matrix_condition_8.T => intermediate_field_matrix_condition_8.w t) (h_loc_2025 ∪ h_arg_1104) := by
    have h_le_7571 : G^[11] intermediate_field_matrix_condition_8.m ≤ G^[12] intermediate_field_matrix_condition_8.m := hG.iterate_le_size_add_mul (by norm_num) le_rfl
    refine ⟨(Finset.card_union_le _ _).trans (hG.lev_100 dimension_eq.1 dimension_eq_1.1), fun x hx => ?_⟩
    obtain ⟨H, h_ne_zero_173, h_loc_24104, h_loc_17913⟩ := (Finset.mem_union.mp hx).elim (dimension_eq.2 x) (dimension_eq_1.2 x)
    exact ⟨H, h_ne_zero_173, h_loc_24104.mono h_le_7571, h_loc_17913⟩
  obtain ⟨φ, h_loc_14065, hφ⟩ := intermediate_field_matrix_condition_8.points _ h_loc_20058
  have h_loc_4933 : intermediate_field_matrix_condition_8.Z.field_valued_point_coordinate_condition h_loc_2025 z φ := PointedFieldExtension.field_valued_point_coordinate_condition.mono intermediate_field_matrix_condition_8.Z Finset.subset_union_left h_loc_14065
  have h_loc_13425 : intermediate_field_matrix_condition_8.Z.field_valued_point_coordinate_condition h_arg_1104 z φ := PointedFieldExtension.field_valued_point_coordinate_condition.mono intermediate_field_matrix_condition_8.Z Finset.subset_union_right h_loc_14065
  obtain ⟨hγ, hloc⟩ := h_loc_4271 φ h_loc_4933 hφ
  have hD : ∀ j i, intermediate_field_matrix_condition_8.Z.D j (intermediate_field_matrix_condition_8.w i) ∈ φ.A := fun j i =>
    h_loc_14065.2.1 _ (Finset.mem_union_right _ (analytic_norm_bound_eq j i))
  choose bv hbv using fun v : AbsoluteValue F ℝ =>
    Finset.exists_max_image Finset.univ (fun b => v (z b)) Finset.univ_nonempty
  have h_mem_1908 : ∀ (v : AbsoluteValue F ℝ) b', v (z b') ≤ v (z (bv v)) := fun v b' =>
    (hbv v).2 b' (Finset.mem_univ _)
  choose h_arg_10118 hI using fun v => hframes φ h_loc_13425 hφ v (bv v) (h_mem_1908 v)
  have hpos : ∀ v : AbsoluteValue F ℝ,
      0 < point_absolute_value_condition intermediate_field_matrix_condition_8.Z ω (aeval intermediate_field_matrix_condition_8.Z.ξ (specialise_1 θ qs)) e φ v (bv v) := by
    intro v
    obtain ⟨I, hI0⟩ := Function.ne_iff.mp hγ
    have hmem : intermediate_field_matrix_condition_8.Z.row_100 (extension_coordinates intermediate_field_matrix_condition_8.Z ω) I ∈
        intermediate_field_matrix_condition_8.Z.coordinate_value_finset (extension_coordinates intermediate_field_matrix_condition_8.Z ω) (aeval intermediate_field_matrix_condition_8.Z.ξ (specialise_1 θ qs)) e (bv v) :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ I))
    exact (v.pos hI0).trans_le (le_ciSup (f := fun f : intermediate_field_matrix_condition_8.Z.coordinate_value_finset (extension_coordinates intermediate_field_matrix_condition_8.Z ω)
      (aeval intermediate_field_matrix_condition_8.Z.ξ (specialise_1 θ qs)) e (bv v) => v (φ.val f))
        (Set.finite_range _).bddAbove ⟨_, hmem⟩)
  have hsum := effective_coset_polynomial_bound hG ω hlo_122 hq hs log_height_le_of_size_bound hB le_rfl intermediate_field_matrix_condition_8 h_loc_9818 φ hφ hD bv hpos h_arg_10118 hI
  have hxz : (fun l => z l / z o) = (z o)⁻¹ • z := funext fun l => by simp [div_eq_inv_mul]
  have hx0 : (fun l => z l / z o) ≠ 0 := by rw [hxz]; exact smul_ne_zero (inv_ne_zero ho) h_loc_8439
  have ht : aeval (fun l => z l / z o) (specialise_1 θ qs) ≠ 0 := by
    have h := hs.aeval_smul_of_homogeneous (z o)⁻¹ z
    rw [show (fun l => z l / z o) = fun i => (z o)⁻¹ * z i from hxz, h]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero ho)) log_height_le_of_size_bound
  let y : Option S → F := fun c => c.elim 1 fun c => algebraMap k F c.1
  have hy1 : ∀ v : AbsoluteValue F ℝ, 1 ≤ ⨆ i, v (y i) := fun v =>
    le_ciSup_of_le (Set.finite_range _).bddAbove none (by simp [y])
  have hnA : ∀ w : FinitePlace F, IsNonarchimedean w.1 := fun w => FinitePlace.add_le w
  have h_loc_12753 : ∀ v : AbsoluteValue F ℝ, (e : ℝ) * Real.log (⨆ i, v ((fun l => z l / z o) i)) +
      (N : ℝ) * Real.log (⨆ I, v ((fun I => φ.val (intermediate_field_matrix_condition_8.Z.row_100 (extension_coordinates intermediate_field_matrix_condition_8.Z ω) I)) I)) +
        (-1) * Real.log (v (aeval (fun l => z l / z o) (specialise_1 θ qs))) ≤
      (N : ℝ) * Real.log (point_absolute_value_condition intermediate_field_matrix_condition_8.Z ω (aeval intermediate_field_matrix_condition_8.Z.ξ (specialise_1 θ qs)) e φ v (bv v)) +
        (Real.log (if IsNonarchimedean v then 1 else max 1 (R : ℝ)) + Real.log (⨆ i, v (y i))) := by
    intro v
    have h := hloc v (bv v) (h_mem_1908 v)
    have hM : max 1 (⨆ c : S, v (algebraMap k F c)) ≤ ⨆ i, v (y i) := by
      refine max_le (hy1 v) ?_
      rcases isEmpty_or_nonempty S with hS | hS
      · rw [Real.iSup_of_isEmpty]
        linarith [hy1 v]
      · exact ciSup_le fun c => le_ciSup_of_le (Set.finite_range _).bddAbove (some c) le_rfl
    have hc := log_mul_le_add_log (a := if IsNonarchimedean v then 1 else (R : ℝ))
      (a' := if IsNonarchimedean v then 1 else max 1 (R : ℝ)) (by split_ifs <;> positivity)
      (by split_ifs <;> simp) (by split_ifs <;> simp) (le_max_left _ _) hM
    simp only at h ⊢
    linarith
  have h_le_3095 : (Function.support fun w : FinitePlace F =>
      (N : ℝ) *
        Real.log (point_absolute_value_condition intermediate_field_matrix_condition_8.Z ω (aeval intermediate_field_matrix_condition_8.Z.ξ (specialise_1 θ qs)) e φ w.1 (bv w.1))).Finite :=
    (Set.finite_iUnion fun b => finite_support_log_sup_places (fun f : intermediate_field_matrix_condition_8.Z.coordinate_value_finset (extension_coordinates intermediate_field_matrix_condition_8.Z ω)
      (aeval intermediate_field_matrix_condition_8.Z.ξ (specialise_1 θ qs)) e b => φ.val f.1)).subset fun w hw =>
        Set.mem_iUnion.mpr ⟨bv w.1, right_ne_zero_of_mul hw⟩
  have h_loc_24439 : (Function.support fun w : FinitePlace F =>
      Real.log (if IsNonarchimedean w.1 then 1 else max 1 (R : ℝ)) +
        Real.log (⨆ i, w.1 (y i))).Finite := by
    refine (finite_support_log_sup_places y).subset fun w hw => ?_
    simpa [hnA w] using hw
  have key := global_bound_of_local_bounds_1 (fun l => z l / z o)
    (fun I => φ.val (intermediate_field_matrix_condition_8.Z.row_100 (extension_coordinates intermediate_field_matrix_condition_8.Z ω) I))
    (aeval (fun l => z l / z o) (specialise_1 θ qs)) hx0 hγ ht (e : ℝ) (N : ℝ) (-1) _ _ h_loc_12753 h_le_3095
    h_loc_24439
  have h_le_7228 : ∀ v : AbsoluteValue F ℝ, Real.log (if IsNonarchimedean v then 1 else max 1 (R : ℝ)) ≤
      Real.log (max 1 (R : ℝ)) := fun v => by
    split_ifs
    · rw [Real.log_one]
      exact Real.log_nonneg (le_max_left _ _)
    · exact le_rfl
  have hinf : ∑ w : InfinitePlace F, (w.mult : ℝ) *
      ((N : ℝ) * Real.log (point_absolute_value_condition intermediate_field_matrix_condition_8.Z ω (aeval intermediate_field_matrix_condition_8.Z.ξ (specialise_1 θ qs)) e φ w.1 (bv w.1)) +
        (Real.log (if IsNonarchimedean w.1 then 1 else max 1 (R : ℝ)) +
          Real.log (⨆ i, w.1 (y i)))) ≤
      N * ∑ w : InfinitePlace F, (w.mult : ℝ) *
          Real.log (point_absolute_value_condition intermediate_field_matrix_condition_8.Z ω (aeval intermediate_field_matrix_condition_8.Z.ξ (specialise_1 θ qs)) e φ w.1 (bv w.1)) +
        finrank ℚ F * Real.log (max 1 (R : ℝ)) +
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (⨆ i, w.1 (y i)) := by
    have hd : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    rw [← hd, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have h0 : (0 : ℝ) ≤ w.mult := by positivity
    have := mul_le_mul_of_nonneg_left (h_le_7228 w.1) h0
    linarith
  have hfin : ∑ᶠ w : FinitePlace F,
      ((N : ℝ) * Real.log (point_absolute_value_condition intermediate_field_matrix_condition_8.Z ω (aeval intermediate_field_matrix_condition_8.Z.ξ (specialise_1 θ qs)) e φ w.1 (bv w.1)) +
        (Real.log (if IsNonarchimedean w.1 then 1 else max 1 (R : ℝ)) +
          Real.log (⨆ i, w.1 (y i)))) =
      N * ∑ᶠ w : FinitePlace F,
          Real.log (point_absolute_value_condition intermediate_field_matrix_condition_8.Z ω (aeval intermediate_field_matrix_condition_8.Z.ξ (specialise_1 θ qs)) e φ w.1 (bv w.1)) +
        ∑ᶠ w : FinitePlace F, Real.log (⨆ i, w.1 (y i)) := by
    simp only [hnA, ite_true, Real.log_one, zero_add]
    rw [finsum_add_distrib h_le_3095 (finite_support_log_sup_places y), mul_finsum]
  have hy := log_height_eq_sum_places_1 (x := y) fun h => one_ne_zero (congrFun h none)
  have h_le_6990 : 1 ≤ G^[11] intermediate_field_matrix_condition_8.m := le_trans (by omega) (hG.add_le_iterate_succ_of_le_iterate_2 11 intermediate_field_matrix_condition_8.m)
  have hyh : logHeight y ≤ ((S.card + 1) * G^[11] intermediate_field_matrix_condition_8.m : ℕ) * finrank ℚ F := by
    have h := log_height_le_of_annihilating_polynomials (x := y) (g := G^[11] intermediate_field_matrix_condition_8.m) fun c => by
      rcases c with _ | c
      · refine ⟨Polynomial.X - Polynomial.C 1, Polynomial.X_sub_C_ne_zero 1, by simp [y], ?_⟩
        have h2 : 2 ≤ 2 ^ G^[11] intermediate_field_matrix_condition_8.m := le_trans (by norm_num) (Nat.pow_le_pow_right two_pos h_le_6990)
        have h2' : ∑ k ∈ Finset.range (1 + 1),
            ((Polynomial.X - Polynomial.C 1 : Polynomial ℤ).coeff k).natAbs = 2 := by
          simp [Finset.sum_range_succ, Polynomial.coeff_X, Polynomial.coeff_one]
        rw [Polynomial.natDegree_X_sub_C, h2']
        exact h2
      · obtain ⟨p, hp0, hpb, hpc⟩ := h_arg_619 c c.2
        refine exists_integer_annihilator_with_bound hp0 hpb ?_
        have h := congrArg (algebraMap k F) hpc
        rw [map_zero, ← MvPolynomial.aeval_algebraMap_apply] at h
        exact h
    simpa [Fintype.card_option] using h
  have hgm : G g ≤ intermediate_field_matrix_condition_8.m := intermediate_field_matrix_condition_8.index_and_power_bounds
  have par_101 : g + 2 ≤ intermediate_field_matrix_condition_8.m := (hG.add_two_le_majorant_1 g).trans hgm
  have hcard : Fintype.card (marked_index_space r B) ≤ G g := card_marked_index_le hG hlo_122.succ_rank_le_genus
  have commute_adjoin_of_commute_pow : Fintype.card (marked_index_space r B) ≤ intermediate_field_matrix_condition_8.m := hcard.trans hgm
  have he1 : (1 : ℝ) ≤ e := by exact_mod_cast he
  have h_loc_8214 :
      (N : ℝ) * (((Fintype.card (marked_index_space r B) * (e + 2) : ℕ) : ℝ) / (absolute_value_growth_bound G intermediate_field_matrix_condition_8.m + 1)) ≤
        e / 2 := by
    have log_height_nat_cast_le_finrank_mul : 2 * N * (Fintype.card (marked_index_space r B) * (e + 2)) ≤ absolute_value_growth_bound G intermediate_field_matrix_condition_8.m := by
      have hmm : intermediate_field_matrix_condition_8.m * intermediate_field_matrix_condition_8.m ≤ G^[1] intermediate_field_matrix_condition_8.m := hG.mat_101 (i := 0) le_rfl le_rfl
      have h_le_40 : intermediate_field_matrix_condition_8.m * (intermediate_field_matrix_condition_8.m * intermediate_field_matrix_condition_8.m) ≤ G^[2] intermediate_field_matrix_condition_8.m := hG.mat_101 (hG.le_iterate_of_growth 1 _) hmm
      have hQ : 2 * (Fintype.card (marked_index_space r B) * (e + 2)) ≤ G^[8] intermediate_field_matrix_condition_8.m :=
        hG.up ((Nat.mul_le_mul (by omega) (Nat.mul_le_mul commute_adjoin_of_commute_pow (by omega))).trans h_le_40) (by norm_num)
      calc 2 * N * (Fintype.card (marked_index_space r B) * (e + 2))
          = N * (2 * (Fintype.card (marked_index_space r B) * (e + 2))) := by ring
        _ ≤ G^[9] intermediate_field_matrix_condition_8.m := hG.mat_101 hN hQ
        _ ≤ absolute_value_growth_bound G intermediate_field_matrix_condition_8.m := hG.iterate_le_size_add_mul (by norm_num) le_rfl
    have hden : (0 : ℝ) < absolute_value_growth_bound G intermediate_field_matrix_condition_8.m + 1 := by positivity
    have h_loc_20964 : ((2 * N * (Fintype.card (marked_index_space r B) * (e + 2)) : ℕ) : ℝ) ≤
        absolute_value_growth_bound G intermediate_field_matrix_condition_8.m := by
      exact_mod_cast log_height_nat_cast_le_finrank_mul
    rw [← mul_div_assoc, div_le_iff₀ hden]
    push_cast at h_loc_20964 ⊢
    nlinarith
  have hA : 2 * N ≤ G' g := by
    refine iterate_le_enlarged_bound blo_104 le_rfl hcard intermediate_field_matrix_condition_8.nat_abs_le_level_bound (hG.up (hG.mat_101 (i := 8) ?_ ?_) (by norm_num))
    · exact (by omega : 2 ≤ intermediate_field_matrix_condition_8.m + g).trans (hG.le_iterate_of_growth 8 _)
    · exact hN.trans (hG.iterate_le_size_add_mul le_rfl (Nat.le_add_right _ _))
  set d := finrank ℚ F with hd
  have hK : 2 * N * absolute_value_degree_bound G intermediate_field_matrix_condition_8.m d + 2 * (d * R) + 2 * ((S.card + 1) * G^[11] intermediate_field_matrix_condition_8.m * d) ≤
      faltings_coset_bound G' g d := by
    refine iterate_le_enlarged_bound blo_104 (Nat.le_add_right g d) hcard intermediate_field_matrix_condition_8.nat_abs_le_level_bound ?_
    set T := intermediate_field_matrix_condition_8.m + (g + d) with hT
    have h_le_5685 : ∀ i x, x ≤ T → x ≤ G^[i] T := fun i x hx => hx.trans (hG.le_iterate_of_growth i T)
    have h_le_4108 : ∀ i, G^[i] intermediate_field_matrix_condition_8.m ≤ G^[i] T := fun i => hG.iterate_le_size_add_mul le_rfl (Nat.le_add_right _ _)
    have h_loc_20011 : 2 ≤ T := by omega
    have hfc : absolute_value_degree_bound G intermediate_field_matrix_condition_8.m d ≤ G^[15] T :=
      hG.mat_101 (h_le_5685 14 2 h_loc_20011) (hG.apply_le_iterate_succ (hG.lev_100 (h_le_4108 12) (h_le_5685 12 d (by omega))))
    have h₁ : 2 * N * absolute_value_degree_bound G intermediate_field_matrix_condition_8.m d ≤ G^[17] T :=
      hG.mat_101 (hG.mat_101 (h_le_5685 15 2 h_loc_20011) (hG.up (hN.trans (h_le_4108 8)) (by norm_num)))
        (hG.up hfc (by norm_num))
    have h₂ : 2 * (d * R) ≤ G^[17] T :=
      hG.up (hG.mat_101 (h_le_5685 12 2 h_loc_20011) (hG.mat_101 (h_le_5685 11 d (by omega)) (hR.trans (h_le_4108 11))))
        (by norm_num)
    have h₃ : 2 * ((S.card + 1) * G^[11] intermediate_field_matrix_condition_8.m * d) ≤ G^[17] T := by
      have hS1 : S.card + 1 ≤ G^[12] T := hG.lev_100 (h_le_2444.trans (h_le_4108 11)) (h_le_5685 11 1 (by omega))
      have h_loc_22687 : (S.card + 1) * G^[11] intermediate_field_matrix_condition_8.m ≤ G^[13] T :=
        hG.mat_101 hS1 (hG.up (h_le_4108 11) (by norm_num))
      exact hG.up (hG.mat_101 (h_le_5685 14 2 h_loc_20011) (hG.mat_101 h_loc_22687 (h_le_5685 13 d (by omega)))) (by norm_num)
    exact hG.up (hG.lev_100 (hG.lev_100 h₁ (hG.up h₂ (by norm_num))) (hG.up h₃ (by norm_num)))
      (by norm_num)
  have h_loc_17913 : logHeight (fun l => z l / z o) = logHeight z := by
    rw [hxz, logHeight_smul_eq_logHeight z (inv_ne_zero ho)]
  have h_ne_zero_669 := logHeight_nonneg (fun I => φ.val (intermediate_field_matrix_condition_8.Z.row_100 (extension_coordinates intermediate_field_matrix_condition_8.Z ω) I))
  have h_ne_zero_173 := logHeight_nonneg z
  have hZC := tuple_height_weight_nonneg z (aeval z (specialise_1 θ qs)) e
  have h_lt_325 := log_abs_number_field_discr_nonneg_1 F
  have hlo_118 : (0 : ℝ) ≤ R := by positivity
  have hmax : max 1 (R : ℝ) ≤ 1 + R := max_le (by linarith) (by linarith)
  have h_loc_15062 : Real.log (max 1 (R : ℝ)) ≤ R :=
    (Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < max 1 (R : ℝ))).trans (by linarith)
  have grading_compatibility_of_conjugation := key.trans (add_le_add hinf hfin.le)
  rw [h_loc_17913] at grading_compatibility_of_conjugation
  have height_bound_prod := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have h_loc_5567 := mul_le_mul_of_nonneg_right h_loc_8214 h_ne_zero_173
  have h_le_479 := mul_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) h_ne_zero_669
  have hdR := mul_le_mul_of_nonneg_left h_loc_15062 (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  have hA' : ((2 * N : ℕ) : ℝ) ≤ G' g := by exact_mod_cast hA
  have hK' : ((2 * N * absolute_value_degree_bound G intermediate_field_matrix_condition_8.m d + 2 * (d * R) + 2 * ((S.card + 1) * G^[11] intermediate_field_matrix_condition_8.m * d) :
      ℕ) : ℝ) ≤ faltings_coset_bound G' g d := by
    exact_mod_cast hK
  have hH : logHeight z ≤ e * logHeight z := le_mul_of_one_le_left h_ne_zero_173 he1
  push_cast at hyh hA' hK' ⊢
  have h₁ := mul_le_mul_of_nonneg_right hA' hZC
  have h₂ := mul_le_mul_of_nonneg_right hK' (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
  have h₃ := mul_nonneg
    (by positivity : (0 : ℝ) ≤ 2 * (d * R) + 2 * ((S.card + 1) * G^[11] intermediate_field_matrix_condition_8.m * d)) h_lt_325
  linarith

end Corollaries_1.GeneratedCotangent_1
