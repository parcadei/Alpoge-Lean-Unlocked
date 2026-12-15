import P.RatHeightEqLogMax_M73092
import P.ParameterInequality_M39834

noncomputable section

namespace w_arith.ExtensionMatrices.small_row_combination

open AbcStatement_1 Matrix w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Field w_arith.V.weighted_order_bound w_arith.V.EffectiveHeightBounds w_arith.Variants_1.residue_model_polynomial_vector_condition
open w_arith.V.weighted_order_bound.is_surjective_mod_prime (exists_alg_closed_valuation_extension)
open Fintype (card)

theorem prime_specialization_of_uniformizer {G G' : ℕ → ℕ} (hS : number_field_tower_condition) (hP : weighted_order_bound.is_surjective_mod_prime.AbsoluteValueExtensionLaws) (hL : Lift G G') (h_loc_18029 : Pol_100.EquivariantRadialContraction G)
    (hV : ded_100 G) (hC : number_field_condition_22 G) (X : AnalyticLocalSection) (A : LocalDerivationBasis X) (Φ : Finset X.K) (g : ℕ) (J : ℝ)
    (hR : X.ArithmeticScaleConditions g (G' g) J) (hΦ : X.PrimePowerFiberScaling g Φ) (k : Fin X.m) :
    ∃ t : ℚ, t ≠ 0 ∧ ∀ w, ∃ c : Fin X.s → ℚ, ∀ f ∈ Φ,
      rational_place_norm w (t * X.row A.aev_100 f (Fin.castAdd X.s k) + ∑ a, c a * X.row X.D f a) ≤ bound (J / (g + 1)) w := by
  classical
  have hG : Num_100 G := hL.1
  have log_height_le_of_size_bound : Sized_1 g X.toFieldWithFinitelyGeneratedSubfield X.y X.c X.w := hR.1
  have hy : AlgebraicIndependent ℚ X.y := log_height_le_of_size_bound.indep
  have nonvanishing_on_closed_ball_of_frequently := log_height_le_of_size_bound.card_le
  simp only [Fintype.card_sum, Fintype.card_fin] at nonvanishing_on_closed_ball_of_frequently
  have hms : X.m + X.s ≤ g := by omega
  have hγ : card X.γ ≤ g := by omega
  have h_mem_1466 := h_loc_18029.1
  have h_loc_22492 := h_loc_18029.2.1
  have h_loc_4808 := h_loc_18029.2.2.2.2.2.2.2.1
  have h_loc_17076 : X.D = fun a => A.aev_100 (Fin.natAdd X.m a) := funext fun a => (A.vertical a).symm
  have hΦs : ∀ f ∈ Φ, Alg_102 (g + 2) X.y f := fun f hf => AlgebraicComputation.alg_111 (hΦ.1.2 f hf) (by omega)
  have hcs : ∀ i, Alg_102 (g + 2) X.y (X.c (X.j i)) := fun i =>
    AlgebraicComputation.alg_111 (Moc_101.specialized_height_estimate.alg_106 X.y (Sum.inl i)) (by omega)
  have hfr : ∀ f ∈ Φ, ∀ I : Fin X.s → Φ, ∀ i, Alg_102 (g + 2) X.y (valuation_comparison_of_linear_forms X k f (Subtype.val ∘ I) i) := by
    intro f hf I i
    refine Fin.addCases (motive := fun i => Alg_102 (g + 2) X.y (valuation_comparison_of_linear_forms X k f (Subtype.val ∘ I) i))
      (fun i => ?_) (fun b => ?_) i
    · by_cases h : i = k
      · rw [h, linear_form_tuple_cast_add]
        exact hΦs f hf
      · rw [linear_form_cast_add h]
        exact hcs i
    · rw [linear_form_tuple_nat_add]
      exact hΦs _ (I b).2
  obtain ⟨g₁, hg₁⟩ : ∃ n, n = G (G (G (g + 2))) + (X.m + X.s) + card ((Fin X.s → Φ) × Φ) := ⟨_, rfl⟩
  have h_le_5228 : card ((Fin X.s → Φ) × Φ) = Φ.card ^ X.s * Φ.card := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  have abv_100 : g₁ ≤ G^[6] g := by
    rw [hg₁, h_le_5228]
    exact galois_displacement_estimate hG hΦ.1.1 (by omega) hms
  have h3g : g + 2 ≤ G (G (G (g + 2))) := hG.le_iterate_of_growth 3 (g + 2)
  have h7 : G g₁ ≤ G^[7] g := hG.apply_le_iterate_succ abv_100
  have h_loc_9582 : G (G g₁) ≤ G^[8] g := hG.apply_le_iterate_succ h7
  have h_le_5052 : g₁ < G g₁ := hG.weight_lt_of_boundary_bound g₁
  have h_le_5658 : G g₁ < G (G g₁) := hG.weight_lt_of_boundary_bound (G g₁)
  have h_loc_20930 : X.ArithmeticScaleConditions (G g₁) (G (G g₁)) J :=
    AlgebraicComputation.AnalyticLocalSection.arithmetic_scale_of_bound_le X hR (by omega) (hL.le h_loc_9582 (by norm_num))
  have h_loc_15113 := (hV X (G g₁) J).2 h_loc_20930
  have hmem : ∀ x, Alg_102 (G g₁) X.y x → x ∈ X.z.A := fun x hx =>
    h_loc_20930.2.2.2 x (AlgebraicComputation.alg_111 hx h_le_5658.le)
  have height_linear_forms_le : ∀ x, Alg_102 (G (G (G (g + 2)))) X.y x → Alg_102 (G g₁) X.y x := fun x hx =>
    AlgebraicComputation.alg_111 hx (by omega)
  have h_le_4976 : G (G (g + 2)) ≤ G (G (G (g + 2))) := (hG.weight_lt_of_boundary_bound _).le
  have h_loc_576 : ∀ r {x : X.K}, Alg_102 (g + 2) X.y x → A.aev_100 r x / x ∈ X.z.A := fun r x hx =>
    hmem _ (height_linear_forms_le _ (AlgebraicComputation.alg_111 (derivative_algebraic_size_bound A h_mem_1466 h_loc_4808 hy hms r hx) h_le_4976))
  have h_loc_9057 : ∀ a {x : X.K}, Alg_102 (g + 2) X.y x → X.D a x / x ∈ X.z.A := fun a x hx => by
    rw [← A.vertical a]
    exact h_loc_576 _ hx
  let B := {p : (Fin X.s → Φ) × Φ // der_108 (⇑A.aev_100) (valuation_comparison_of_linear_forms X k p.2 (Subtype.val ∘ p.1)) ≠ 0}
  let u : B → Fin (X.m + X.s) → X.K := fun p => valuation_comparison_of_linear_forms X k p.1.2 (Subtype.val ∘ p.1.1)
  have hB : card B ≤ card ((Fin X.s → Φ) × Φ) := Fintype.card_subtype_le _
  have hlj : ∀ p : B, Alg_102 g₁ X.y (der_108 (⇑A.aev_100) (u p)) := fun p =>
    AlgebraicComputation.alg_111 (independent_coordinate_family_bound A hG h_mem_1466 h_loc_4808 h_loc_22492 hy hms (fun r => r) (u p)
      (by simp only [Fintype.card_fin]; exact hms) (hfr _ p.1.2.2 p.1.1)) (by omega)
  obtain ⟨ψ, S, 𝒢, h_loc_20058, h_arg_2137, h_arg_8661, hz⟩ := hC g₁ X.toFieldWithFinitelyGeneratedSubfield (Fin X.m ⊕ Fin X.s) X.γ X.ι X.y X.c X.w
    (AlgebraicComputation.AnalyticLocalSection.polynomial_size_bounds_mono_2 X hR.1 (by omega)) X.K A.top_fg (RingHom.id X.K) (X.m + X.s) A.aev_100 X.T rfl B u
    (by omega) (fun p i => AlgebraicComputation.alg_111 (hfr _ p.1.2.2 p.1.1 i) (by omega)) fun p => ⟨p.2, hlj p⟩
  obtain ⟨hψ, noe_100⟩ := hz ℚ X.z fun f hf => hmem f (h_loc_20058.2 f hf)
  have com_102 : ∀ x, Alg_102 (G g₁) X.y x → x ≠ 0 → X.z.val x ≠ 0 := fun x hx h0 => (h_loc_15113 x hx).1 h0
  have nor_101 : ∀ i, Alg_102 (G g₁) X.y (X.c (X.j i)) := fun i => height_linear_forms_le _ (AlgebraicComputation.alg_111 (hcs i) h3g)
  have h_le_1258 : ∀ i, X.z.val (X.c (X.j i)) ≠ 0 := fun i => com_102 _ (nor_101 i) (hy.ne_zero (Sum.inl i))
  have hci : ∀ i, X.z.val (X.c (X.j i))⁻¹ ≠ 0 := fun i => by
    rw [(AlgebraicComputation.map_inv_of_mem X.z X.isLocal (hmem _ (nor_101 i)) (h_le_1258 i)).2]
    exact inv_ne_zero (h_le_1258 i)
  obtain ⟨BoundedMatrixComparison, h_loc_13041⟩ : ∃ x : ℚ, x = ∏ i ∈ Finset.univ.erase k, X.z.val (X.c (X.j i))⁻¹ := ⟨_, rfl⟩
  obtain ⟨polynomial_ideal_point_set_condition, h_exists_127⟩ : ∃ x : ℚ, x = ∏ a ∈ S, ((X.z.val a).den : ℚ) := ⟨_, rfl⟩
  have h_ne_zero_1234 : BoundedMatrixComparison ≠ 0 := by
    rw [h_loc_13041]
    exact Finset.prod_ne_zero_iff.2 fun i _ => hci i
  have h_ne_zero_1030 : polynomial_ideal_point_set_condition ≠ 0 := by
    rw [h_exists_127]
    exact Finset.prod_ne_zero_iff.2 fun a _ => by exact_mod_cast (X.z.val a).den_nz
  obtain ⟨t, h_arg_10601⟩ : ∃ x : ℚ, x = X.z.val ψ * BoundedMatrixComparison * polynomial_ideal_point_set_condition := ⟨_, rfl⟩
  have h_le_6531 : 1 ≤ G' g := hL.le (i := 1) (show 1 ≤ G^[1] g from Nat.one_le_of_lt (hG.weight_lt_of_boundary_bound g)) (by norm_num)
  have hP0 : (0 : ℝ) < G' g := by exact_mod_cast h_le_6531
  have hPJ : (G' g : ℝ) ≤ J := hR.2.2.1.1
  have h_le_7883 : 0 ≤ J / G' g := div_nonneg (hP0.le.trans hPJ) hP0.le
  have h_loc_7048 : ∀ c : X.γ, ht (X.z.val (X.c c)) ≤ J / G' g := fun c => by
    rw [le_div_iff₀ hP0, mul_comm]
    exact hR.2.2.1.2 c
  have h_le_6154 : ∑ c, ht (X.z.val (X.c c)) ≤ g * (J / G' g) := by
    calc ∑ c, ht (X.z.val (X.c c)) ≤ ∑ _c : X.γ, J / G' g := Finset.sum_le_sum fun c _ => h_loc_7048 c
      _ = card X.γ * (J / G' g) := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ ≤ g * (J / G' g) := mul_le_mul_of_nonneg_right (by exact_mod_cast hγ) h_le_7883
  have h_le_2444 : S.card ≤ G g₁ := (Finset.card_le_card h_arg_8661).trans h_loc_20058.1
  have hσ : ∑ a ∈ S, ht (X.z.val a) ≤ G g₁ * (G (G g₁) * (1 + g * (J / G' g))) := by
    have hS1 : ∀ a ∈ S, ht (X.z.val a) ≤ G (G g₁) * (1 + g * (J / G' g)) := fun a haS =>
      ((h_loc_15113 a (h_loc_20058.2 a (h_arg_8661 haS))).2.2 (h_arg_2137 a haS)).trans
        (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
    calc ∑ a ∈ S, ht (X.z.val a) ≤ ∑ _a ∈ S, G (G g₁) * (1 + g * (J / G' g)) := Finset.sum_le_sum hS1
      _ = S.card * (G (G g₁) * (1 + g * (J / G' g))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ G g₁ * (G (G g₁) * (1 + g * (J / G' g))) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_2444)
          (mul_nonneg (Nat.cast_nonneg _) (add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) h_le_7883)))
  have h_le_3194 : g + 1 ≤ G^[8] g := (by omega : g + 1 ≤ g + 8).trans (hG.add_le_iterate_succ_of_le_iterate_2 8 g)
  have h_loc_10099 : (g + 1) * (G g₁ + G g₁ * G (G g₁) * (g + 1)) ≤ G' g := by
    have h_loc_14860 := hG.up h7 (show 7 ≤ 8 by norm_num)
    have field_condition_of_matrix_valuation := hG.mat_101 h_loc_14860 h_loc_9582
    have frame_sub_ne_zero := hG.mat_101 field_condition_of_matrix_valuation (hG.up h_le_3194 (show 8 ≤ 8 + 1 by norm_num))
    have h_loc_8636 := hG.lev_100 (hG.up h_loc_14860 (show 8 ≤ 8 + 1 + 1 by norm_num)) frame_sub_ne_zero
    have h_loc_20796 := hG.mat_101 (hG.up h_le_3194 (show 8 ≤ 8 + 1 + 1 + 1 by norm_num)) h_loc_8636
    exact hL.le h_loc_20796 (by norm_num)
  have hQ : ((g : ℝ) + 1) * (G g₁ + G g₁ * G (G g₁) * (g + 1)) ≤ G' g := by exact_mod_cast h_loc_10099
  have hinfty : (G g₁ : ℝ) * Real.exp (∑ a ∈ S, ht (X.z.val a)) ≤ Real.exp (J / (g + 1)) :=
    parameter_inequality (G g₁) (G (G g₁)) g (G' g) J _ (by omega) hP0 hPJ hσ hQ
  refine ⟨t, by rw [h_arg_10601]; exact mul_ne_zero (mul_ne_zero hψ h_ne_zero_1234) h_ne_zero_1030, fun w => ?_⟩
  haveI : Nonempty (Fin X.s → Φ) := ⟨fun b => ⟨X.T b, (hΦ.2.2 b).1⟩⟩
  obtain ⟨associated_submodule, hIm⟩ := Finite.exists_max fun I : Fin X.s → Φ => rational_place_norm w (X.z.val (der_108 X.D (Subtype.val ∘ I)))
  obtain ⟨I, hI⟩ : ∃ I : Fin X.s → X.K, I = Subtype.val ∘ associated_submodule := ⟨_, rfl⟩
  have hIs : ∀ b, Alg_102 (g + 2) X.y (I b) := fun b => by
    rw [hI]
    exact hΦs _ (associated_submodule b).2
  have h_lt_451 : X.z.val (der_108 X.D I) = (section_coordinate_matrix X I).det := residue_jacobian_eq_det fun a b => h_loc_9057 a (hIs b)
  have adj_101 : X.z.val (der_108 X.D X.T) ≠ 0 := by
    refine com_102 _ ?_ (jacobian_ne_zero_of_nonzero_parameters fun b => hΦ.2.1 _ (hΦ.2.2 b).1)
    rw [h_loc_17076]
    exact height_linear_forms_le _ (independent_coordinate_family_bound A hG h_mem_1466 h_loc_4808 h_loc_22492 hy hms (Fin.natAdd X.m) X.T
      (by simp only [Fintype.card_fin]; omega) fun b => hΦs _ (hΦ.2.2 b).1)
  have h_loc_16021 : X.z.val (der_108 X.D I) ≠ 0 := by
    intro h0
    have h1 : rational_place_norm w (X.z.val (der_108 X.D X.T)) ≤ rational_place_norm w (X.z.val (der_108 X.D I)) := by
      rw [hI]
      exact hIm fun b => ⟨X.T b, (hΦ.2.2 b).1⟩
    have h2 : 0 < rational_place_norm w (X.z.val (der_108 X.D X.T)) := by
      rw [← hP.1]
      exact (exists_alg_closed_valuation_extension w).pos adj_101
    have h3 : rational_place_norm w (0 : ℚ) = 0 := by
      rw [← hP.1]
      exact map_zero _
    rw [h0, h3] at h1
    linarith
  have dif_105 : IsUnit (section_coordinate_matrix X I).det := isUnit_iff_ne_zero.2 (by rw [← h_lt_451]; exact h_loc_16021)
  obtain ⟨rk, hrk⟩ : ∃ v : Fin X.s → ℚ, v = fun b => X.row A.aev_100 (I b) (Fin.castAdd X.s k) := ⟨_, rfl⟩
  obtain ⟨c₀, h_arg_10403⟩ : ∃ v : Fin X.s → ℚ, v = -(rk ᵥ* (section_coordinate_matrix X I)⁻¹) := ⟨_, rfl⟩
  have wed_100 : c₀ ᵥ* section_coordinate_matrix X I = -rk := by
    rw [h_arg_10403, Matrix.neg_vecMul, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ dif_105, Matrix.vecMul_one]
  have hc₀ : ∀ b, X.row A.aev_100 (I b) (Fin.castAdd X.s k) + ∑ a, c₀ a * X.row X.D (I b) a = 0 := by
    intro b
    have h := congrFun wed_100 b
    simp only [Matrix.vecMul, dotProduct, Pi.neg_apply, section_coordinate_matrix, Matrix.of_apply, hrk] at h
    linarith
  refine ⟨fun a => t * c₀ a, fun f hf => ?_⟩
  obtain ⟨quadratic_differences, h_mem_1205⟩ : ∃ x : ℚ, x = X.row A.aev_100 f (Fin.castAdd X.s k) + ∑ a, c₀ a * X.row X.D f a :=
    ⟨_, rfl⟩
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : t * X.row A.aev_100 f (Fin.castAdd X.s k) + ∑ a, t * c₀ a * X.row X.D f a = t * quadratic_differences := by
    rw [h_mem_1205, mul_add, Finset.mul_sum]
    simp only [mul_assoc]
  beta_reduce
  rw [parabolic_lie_automorphism_exp_of_nilpotent_ad, ← hP.1]
  have h_loc_2255 : ∀ i, Alg_102 (g + 2) X.y (valuation_comparison_of_linear_forms X k f I i) := by
    rw [hI]
    exact hfr f hf associated_submodule
  have h_loc_24748 : X.z.val (der_108 (⇑A.aev_100) (valuation_comparison_of_linear_forms X k f I)) = BoundedMatrixComparison * X.z.val (der_108 X.D I) * quadratic_differences := by
    rw [jacobian_eq_matrix_det A fun r i => h_loc_576 r (h_loc_2255 i), transformed_jacobian_factorization A hS k f I c₀ hc₀, h_lt_451, ← h_mem_1205, ← h_loc_13041]
  have hpos : 0 < exists_alg_closed_valuation_extension w (X.z.val (der_108 X.D I)) := (exists_alg_closed_valuation_extension w).pos h_loc_16021
  by_cases hB0 : der_108 (⇑A.aev_100) (valuation_comparison_of_linear_forms X k f I) = 0
  · have h0 : quadratic_differences = 0 := by
      rw [hB0, AlgebraicComputation.place_val_zero] at h_loc_24748
      rcases mul_eq_zero.1 h_loc_24748.symm with h | h
      · exact absurd h (mul_ne_zero h_ne_zero_1234 h_loc_16021)
      · exact h
    rw [h0, mul_zero, map_zero]
    exact height_bound_nonneg _ w
  have hBI : der_108 (⇑A.aev_100) (valuation_comparison_of_linear_forms X k f (Subtype.val ∘ associated_submodule)) ≠ 0 := by
    rw [← hI]
    exact hB0
  let p : B := ⟨(associated_submodule, ⟨f, hf⟩), hBI⟩
  obtain ⟨monodromy_sup, hmw⟩ : ∃ x : ℝ, x = ∏ a ∈ S, max 1 (rational_place_norm w (X.z.val a)) := ⟨_, rfl⟩
  have bounded_field_representation_one : ∀ T : Finset X.K, 1 ≤ ∏ a ∈ T, max 1 (rational_place_norm w (X.z.val a)) := fun T =>
    Finset.prod_induction _ (fun x => 1 ≤ x) (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl
      fun x _ => le_max_left _ _
  have hm1 : 1 ≤ monodromy_sup := by
    rw [hmw]
    exact bounded_field_representation_one S
  have ha : ∀ a ∈ S, exists_alg_closed_valuation_extension w (X.z.val a) ≤ monodromy_sup := by
    intro a haS
    rw [hP.1, hmw, ← Finset.mul_prod_erase S (fun x => max 1 (rational_place_norm w (X.z.val x))) haS]
    exact (le_max_right _ _).trans (le_mul_of_one_le_right (zero_le_one.trans (le_max_left _ _)) (bounded_field_representation_one _))
  obtain ⟨e, he0, hinf, hnon⟩ := noe_100 (exists_alg_closed_valuation_extension w) monodromy_sup hm1 ha p
  have h_loc_13553 : X.z.val (der_108 X.D (valuation_comparison_of_linear_forms X k f (Subtype.val ∘ associated_submodule) ∘ e)) ≠ 0 := he0
  have h_loc_22637 : exists_alg_closed_valuation_extension w (X.z.val ψ * X.z.val (der_108 (⇑A.aev_100) (valuation_comparison_of_linear_forms X k f (Subtype.val ∘ associated_submodule)))) ≤
      G g₁ * monodromy_sup * exists_alg_closed_valuation_extension w (X.z.val (der_108 X.D (valuation_comparison_of_linear_forms X k f (Subtype.val ∘ associated_submodule) ∘ e))) := hinf
  have h_loc_21017 : IsNonarchimedean (exists_alg_closed_valuation_extension w) →
      exists_alg_closed_valuation_extension w (X.z.val ψ * X.z.val (der_108 (⇑A.aev_100) (valuation_comparison_of_linear_forms X k f (Subtype.val ∘ associated_submodule)))) ≤
        monodromy_sup * exists_alg_closed_valuation_extension w (X.z.val (der_108 X.D (valuation_comparison_of_linear_forms X k f (Subtype.val ∘ associated_submodule) ∘ e))) := hnon
  rw [← hI] at h_loc_13553 h_loc_22637 h_loc_21017
  have hcol : ∀ b, ∃ q : Φ, valuation_comparison_of_linear_forms X k f I (e b) = q := by
    intro b
    refine Fin.addCases (motive := fun i => e b = i → ∃ q : Φ, valuation_comparison_of_linear_forms X k f I i = q)
      (fun i hi => ?_) (fun b' _ => ⟨associated_submodule b', by rw [linear_form_tuple_nat_add, hI]; rfl⟩) (e b) rfl
    by_cases hik : i = k
    · rw [hik]
      exact ⟨⟨f, hf⟩, linear_form_tuple_cast_add k f I⟩
    · refine (h_loc_13553 ?_).elim
      rw [jacobian_eq_zero_of_constant_coordinate A (valuation_comparison_of_linear_forms X k f I ∘ e) b i (by rw [Function.comp_apply, hi, linear_form_cast_add hik]),
        AlgebraicComputation.place_val_zero]
  choose I' hI' using hcol
  have hcomp : valuation_comparison_of_linear_forms X k f I ∘ e = Subtype.val ∘ I' := funext fun b => hI' b
  have hJ' : exists_alg_closed_valuation_extension w (X.z.val (der_108 X.D (valuation_comparison_of_linear_forms X k f I ∘ e))) ≤ exists_alg_closed_valuation_extension w (X.z.val (der_108 X.D I)) := by
    rw [hcomp, hP.1, hP.1, hI]
    exact hIm I'
  have local_valuation_transfer_of_variable_family : t * quadratic_differences * X.z.val (der_108 X.D I) =
      polynomial_ideal_point_set_condition * (X.z.val ψ * X.z.val (der_108 (⇑A.aev_100) (valuation_comparison_of_linear_forms X k f I))) := by
    rw [h_loc_24748, h_arg_10601]
    ring
  have hA : exists_alg_closed_valuation_extension w (t * quadratic_differences) * exists_alg_closed_valuation_extension w (X.z.val (der_108 X.D I)) =
      exists_alg_closed_valuation_extension w polynomial_ideal_point_set_condition * exists_alg_closed_valuation_extension w (X.z.val ψ * X.z.val (der_108 (⇑A.aev_100) (valuation_comparison_of_linear_forms X k f I))) := by
    rw [← map_mul, ← map_mul, local_valuation_transfer_of_variable_family]
  have height_bound_prod : exists_alg_closed_valuation_extension w polynomial_ideal_point_set_condition * monodromy_sup ≤ ∏ a ∈ S, bound (ht (X.z.val a)) w := by
    rw [h_exists_127, hmw, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun a _ => mul_nonneg ((exists_alg_closed_valuation_extension w).nonneg _) (zero_le_one.trans (le_max_left _ _)))
      fun a _ => ?_
    rw [hP.1]
    exact denominator_mul_place_norm_le w (X.z.val a)
  have hm0 : 0 ≤ monodromy_sup := zero_le_one.trans hm1
  rcases w with _ | q
  · have h1 : exists_alg_closed_valuation_extension none (t * quadratic_differences) * exists_alg_closed_valuation_extension none (X.z.val (der_108 X.D I)) ≤
        G g₁ * (exists_alg_closed_valuation_extension none polynomial_ideal_point_set_condition * monodromy_sup) * exists_alg_closed_valuation_extension none (X.z.val (der_108 X.D I)) := by
      rw [hA]
      calc exists_alg_closed_valuation_extension none polynomial_ideal_point_set_condition * exists_alg_closed_valuation_extension none (X.z.val ψ * X.z.val (der_108 (⇑A.aev_100) (valuation_comparison_of_linear_forms X k f I)))
          ≤ exists_alg_closed_valuation_extension none polynomial_ideal_point_set_condition * (G g₁ * monodromy_sup * exists_alg_closed_valuation_extension none (X.z.val (der_108 X.D I))) :=
            mul_le_mul_of_nonneg_left (h_loc_22637.trans (mul_le_mul_of_nonneg_left hJ'
              (mul_nonneg (Nat.cast_nonneg _) hm0))) ((exists_alg_closed_valuation_extension none).nonneg _)
        _ = G g₁ * (exists_alg_closed_valuation_extension none polynomial_ideal_point_set_condition * monodromy_sup) * exists_alg_closed_valuation_extension none (X.z.val (der_108 X.D I)) := by ring
    calc exists_alg_closed_valuation_extension none (t * quadratic_differences) ≤ G g₁ * (exists_alg_closed_valuation_extension none polynomial_ideal_point_set_condition * monodromy_sup) := le_of_mul_le_mul_right h1 hpos
      _ ≤ G g₁ * ∏ a ∈ S, bound (ht (X.z.val a)) none := mul_le_mul_of_nonneg_left height_bound_prod (Nat.cast_nonneg _)
      _ = G g₁ * Real.exp (∑ a ∈ S, ht (X.z.val a)) := by rw [prod_degree_and_coeff_height_bound]; rfl
      _ ≤ bound (J / (g + 1)) none := hinfty
  · have h1 : exists_alg_closed_valuation_extension (some q) (t * quadratic_differences) * exists_alg_closed_valuation_extension (some q) (X.z.val (der_108 X.D I)) ≤
        exists_alg_closed_valuation_extension (some q) polynomial_ideal_point_set_condition * monodromy_sup * exists_alg_closed_valuation_extension (some q) (X.z.val (der_108 X.D I)) := by
      rw [hA]
      calc exists_alg_closed_valuation_extension (some q) polynomial_ideal_point_set_condition * exists_alg_closed_valuation_extension (some q) (X.z.val ψ * X.z.val (der_108 (⇑A.aev_100) (valuation_comparison_of_linear_forms X k f I)))
          ≤ exists_alg_closed_valuation_extension (some q) polynomial_ideal_point_set_condition * (monodromy_sup * exists_alg_closed_valuation_extension (some q) (X.z.val (der_108 X.D I))) :=
            mul_le_mul_of_nonneg_left ((h_loc_21017 (hP.2.1 q)).trans (mul_le_mul_of_nonneg_left hJ' hm0))
              ((exists_alg_closed_valuation_extension (some q)).nonneg _)
        _ = exists_alg_closed_valuation_extension (some q) polynomial_ideal_point_set_condition * monodromy_sup * exists_alg_closed_valuation_extension (some q) (X.z.val (der_108 X.D I)) := by ring
    calc exists_alg_closed_valuation_extension (some q) (t * quadratic_differences) ≤ exists_alg_closed_valuation_extension (some q) polynomial_ideal_point_set_condition * monodromy_sup := le_of_mul_le_mul_right h1 hpos
      _ ≤ ∏ a ∈ S, bound (ht (X.z.val a)) (some q) := height_bound_prod
      _ = bound (J / (g + 1)) (some q) := by rw [prod_degree_and_coeff_height_bound]; rfl

end w_arith.ExtensionMatrices.small_row_combination
