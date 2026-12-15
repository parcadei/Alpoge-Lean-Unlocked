import P.IsCompatible_M65258
import P.LocalFactorCongruence_M15162
import P.Jump_M35996

namespace AbelianSetting_1

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial Corollaries_1.LogCotangent_1
  w_arith.V.EffectiveForm_1

namespace is_compatible

theorem combine_iterate_bounds {G G' : ℕ → ℕ} (blo_104 : theta_locus_at 1 G G') {g r d : ℕ} (hr : r ≤ g) {h h_arg_2377 EvenHeightInequalities Sc L : ℝ}
    (h_loc_17533 : 0 ≤ h_arg_2377) (h_loc_7240 : 0 ≤ EvenHeightInequalities) (hL : 1 ≤ L)
    (hSc : Sc ≤ ((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) * ((G g : ℝ) * (h_arg_2377 + EvenHeightInequalities + d)))))
    (hh : h ≤ (G (G g + 3 * g + 1) : ℝ) * (0 + h_arg_2377 + Sc) + (G (G g + 3 * g + 1 + d) : ℝ) * L) :
    h ≤ (G' g : ℝ) * (h_arg_2377 + EvenHeightInequalities) + (G' (g + d) : ℝ) * L := by
  have hG := blo_104.1
  have hlift := blo_104.lift
  set A := G (G g + 3 * g + 1) with hA
  set M := (r + 1) * ((r + 1) * ((r + 1) * G g)) with hM
  have hsize : ∀ b, g ≤ b → A * M ≤ G^[5] b ∧ G g + 3 * g + 1 ≤ G^[3] b := by
    intro b hb
    have h1 : G g ≤ G^[1] b := by simpa using hG.iterate_le_size_add_mul (i := 1) (j := 1) le_rfl hb
    have h2 : g + 2 ≤ G^[1] b := (hG.add_two_le_majorant_1 g).trans h1
    have h3 : 3 * g + 1 ≤ G^[2] b := by
      have := hG.mat_101 h2 h2
      nlinarith
    have hg' : G g + 3 * g + 1 ≤ G^[3] b := by
      have := hG.lev_100 (hG.up h1 (by norm_num : 1 ≤ 2)) h3
      simpa [add_assoc] using this
    have hA' : A ≤ G^[4] b := hG.apply_le_iterate_succ hg'
    have hr1 : r + 1 ≤ G^[1] b := by omega
    have rea_104 : (r + 1) * (r + 1) ≤ G^[2] b := hG.mat_101 hr1 hr1
    have hlo_128 : (r + 1) * ((r + 1) * (r + 1)) ≤ G^[3] b := hG.mat_101 (hG.up hr1 (by norm_num)) rea_104
    have hM' : M ≤ G^[4] b := by
      have := hG.mat_101 hlo_128 (hG.up h1 (by norm_num : 1 ≤ 3))
      rw [hM]
      calc (r + 1) * ((r + 1) * ((r + 1) * G g)) = (r + 1) * ((r + 1) * (r + 1)) * G g := by ring
        _ ≤ _ := this
    exact ⟨hG.mat_101 hA' hM', hg'⟩
  obtain ⟨h5, -⟩ := hsize g le_rfl
  have hc1 : A + A * M ≤ G' g := by
    have matrix_submodule_law : A ≤ G^[5] g := hG.up (hG.apply_le_iterate_succ (hsize g le_rfl).2) (by norm_num)
    exact hlift.le (hG.lev_100 matrix_submodule_law h5) (by norm_num)
  have nor_101 : A * M * d + G (G g + 3 * g + 1 + d) ≤ G' (g + d) := by
    obtain ⟨h_le_825, hg3⟩ := hsize (g + d) (by omega)
    have hd : d ≤ G^[5] (g + d) := (Nat.le_add_left d g).trans (hG.le_iterate_of_growth 5 _)
    have hB : G (G g + 3 * g + 1 + d) ≤ G^[6] (g + d) := by
      have hlo_173 : d ≤ G^[3] (g + d) := (Nat.le_add_left d g).trans (hG.le_iterate_of_growth 3 _)
      exact hG.up (hG.apply_le_iterate_succ (hG.lev_100 hg3 hlo_173)) (by norm_num)
    exact hlift.le (hG.lev_100 (hG.mat_101 h_le_825 hd) hB) (by norm_num)
  have h_ne_zero_1003 : (A : ℝ) + A * M ≤ G' g := by exact_mod_cast hc1
  have h_le_6513 : (A : ℝ) * M * d + G (G g + 3 * g + 1 + d) ≤ G' (g + d) := by exact_mod_cast nor_101
  have h_loc_9784 : (M : ℝ) = ((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) * (G g : ℝ))) := by
    rw [hM]; push_cast; ring
  have h_le_5995 : Sc ≤ (M : ℝ) * (h_arg_2377 + EvenHeightInequalities + d) := by
    rw [h_loc_9784]; nlinarith [hSc]
  have h_ne_zero_861 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have first_period_eq : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) ≤ G (G g + 3 * g + 1 + d) := Nat.cast_nonneg _
  calc h ≤ (A : ℝ) * (0 + h_arg_2377 + Sc) + (G (G g + 3 * g + 1 + d) : ℝ) * L := hh
    _ ≤ (A : ℝ) * (h_arg_2377 + M * (h_arg_2377 + EvenHeightInequalities + d)) + (G (G g + 3 * g + 1 + d) : ℝ) * L := by
        gcongr
        linarith
    _ ≤ ((A : ℝ) + A * M) * (h_arg_2377 + EvenHeightInequalities) + ((A : ℝ) * M * d + G (G g + 3 * g + 1 + d)) * L := by
        have h1 : (A : ℝ) * M * d ≤ A * M * d * L := le_mul_of_one_le_right (by positivity) hL
        nlinarith [mul_nonneg h_ne_zero_861 h_loc_7240, mul_nonneg (mul_nonneg h_ne_zero_861 first_period_eq) h_loc_7240]
    _ ≤ (G' g : ℝ) * (h_arg_2377 + EvenHeightInequalities) + (G' (g + d) : ℝ) * L := by
        gcongr

theorem coeff_height_nonneg {F τ : Type} [Field F] [NumberField F] (p : MvPolynomial τ F) : 0 ≤ coeffHeight_1 p :=
  Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _

theorem one_le_one_add_log_abs_discr (F : Type) [Field F] [NumberField F] : 1 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  linarith

end is_compatible

open arithmetic_geometry_condition_11 is_compatible in
theorem is_compatible_holds : is_compatible := by
  intro uniform_basis_bound presentation G G' blo_104 h_loc_2020 h_loc_17475 g F _ A r c X m n σ law hσ hX h_loc_11455 hsize h_loc_6959 h_arg_13739 P z hz hP
  obtain ⟨n₀, ρ, ω, GradedFractionGenerators, f, hρ, span, closed, hΛ, hf⟩ := homogeneous_empty_support_case uniform_basis_bound presentation c
  haveI : IsAlgClosure F Algebraic_1 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  let S : SmoothHomogeneousPresentation := SmoothHomogeneousPresentation.mk F r (Fin n₀) ρ hρ ω GradedFractionGenerators span closed Algebraic_1
  have h_loc_11894 : ∀ Q y, c.affine_ratio_cover_point_coordinates Q y → (Set.range Q.left ⊆ X ↔ ∀ i, aeval y (σ i) = 0) := by
    intro Q y hQ
    have hy0 : y ≠ 0 := ((hf Q y).2 hQ).local_factor_congruence
    refine ⟨fun h => (hX y hy0).2 ⟨Q, hQ, h⟩, fun h => ?_⟩
    obtain ⟨Q', hQ', hX'⟩ := (hX y hy0).1 h
    have e : f (.ofMul Q') = f (.ofMul Q) := HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.ext ((hf Q' y).2 hQ') ((hf Q y).2 hQ)
    have e' : Q' = Q := by simpa using f.injective e
    exact e' ▸ hX'
  have h_loc_8776 := affine_ratio_cover_compatibility hf h_loc_11894
  obtain ⟨cc, hexpr, hcc⟩ := h_loc_2020 S g m n σ law hΛ hσ
    (fun y hy0 hy => by
      obtain ⟨Q, hQ, -⟩ := (hX y hy0).1 hy
      exact ⟨f (.ofMul Q), (hf Q y).2 hQ⟩)
    (fun P₁ Q₁ x y hP₁ hQ₁ hx hy => by
      obtain ⟨P', rfl⟩ : ∃ P', f (.ofMul P') = P₁ := ⟨(f.symm P₁).toMul, by simp⟩
      obtain ⟨Q', rfl⟩ : ∃ Q', f (.ofMul Q') = Q₁ := ⟨(f.symm Q₁).toMul, by simp⟩
      have h := h_loc_11455 P' Q' x y ((h_loc_8776 P').1 hP₁) ((h_loc_8776 Q').1 hQ₁) ((hf P' x).1 hx) ((hf Q' y).1 hy)
      refine ⟨h.1, fun j l hjl => ?_⟩
      have := (hf (P' * Q'⁻¹) _).2 (h.2 j l hjl)
      rwa [ofMul_mul, ofMul_inv, map_add, map_neg, ← sub_eq_add_neg] at this)
    hsize h_loc_6959 h_arg_13739
  rcases h_loc_17475 S (G g + 3 * g + 1) (r + 1) (Fin m) σ cc hσ hexpr (by show Fintype.card (Fin m) + r + (r + 1) ≤ _; simp only [Fintype.card_fin]; omega)
    (fun i => (h_loc_6959 i).trans (by omega)) (fun i b l => (hcc i b l).1.trans (by omega)) z (f (.ofMul P))
    ((hf P _).2 hz) ((h_loc_8776 P).2 hP) with ⟨H, hH, hb⟩ | hz'
  · refine .inl ⟨torus_approximation_of_linear_maps f H, ?_, fun b hb' => ?_⟩
    · exact Infinite.of_injective (β := H) (fun h => ⟨(f.symm h.1).toMul, by simp [mem_boundary_preimage_iff, h.2]⟩)
        fun h h' e => Subtype.ext (f.symm.injective (by simpa using congrArg (fun x => Additive.ofMul x.1) e))
    · rw [← h_loc_8776, ofMul_mul, map_add]
      exact hb _ ((mem_boundary_preimage_iff f H b).1 hb')
  · have h0 : S.ω.filtered_finite_place_log_norm_sum z = 0 := coordinate_height_eq_zero hΛ z
    rw [h0] at hz'
    refine .inr (combine_iterate_bounds blo_104 (by omega : r ≤ g)
      (Finset.sum_nonneg fun i _ => coeff_height_nonneg (σ i))
      (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => coeff_height_nonneg (law j l))
      (one_le_one_add_log_abs_discr F) ?_ hz')
    calc ∑ a, ∑ b, ∑ l, coeffHeight_1 (cc a b l)
        ≤ ∑ _a : Fin (r + 1), ∑ _b : Fin (r + 1), ∑ _l : Fin (r + 1), (G g : ℝ) *
          (∑ i, coeffHeight_1 (σ i) + ∑ j, ∑ l, coeffHeight_1 (law j l) + (finrank ℚ F : ℝ)) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun l _ => (hcc a b l).2
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem growth_filtration_condition_holds : growth_filtration_condition := by
  intro uniform_basis_bound cut presentation F _ A r c X hX
  obtain ⟨n', σ, h_le_7544, hσ⟩ := cut F A r c X hX
  obtain ⟨n, ρ, ω, G, f, hρ, -, -, hΛ, hf⟩ := arithmetic_geometry_condition_11.homogeneous_empty_support_case uniform_basis_bound presentation c
  have hsplit : ∀ y : Fin (r + 1) → Algebraic_1, (∀ i, aeval y (Fin.append ρ σ i) = 0) ↔
      (∀ i, aeval y (ρ i) = 0) ∧ ∀ i, aeval y (σ i) = 0 := fun y =>
    ⟨fun h => ⟨fun i => by simpa using h (Fin.castAdd n' i), fun i => by simpa using h (Fin.natAdd n i)⟩,
      fun h i => by
        induction i using Fin.addCases with
        | left i => simpa using h.1 i
        | right i => simpa using h.2 i⟩
  refine ⟨n + n', G.n, Fin.append ρ σ, G.law, fun i => ?_, fun y hy0 => ?_, ?_⟩
  · induction i using Fin.addCases with
    | left i => simpa using hρ i
    | right i => simpa using h_le_7544 i
  · rw [hsplit]
    constructor
    · rintro ⟨h_lt_1033, h_ne_zero_35⟩
      obtain ⟨o, ho⟩ := Function.ne_iff.1 hy0
      obtain ⟨Q, hQ⟩ : ∃ Q : G.FieldValuedPoint Algebraic_1, Q.BaseChangeCompatibility y :=
        HomogeneousCoefficientSystem.FieldValuedPoint.exists_point_of_homogeneous_zero (ω := ω) hρ h_lt_1033 ⟨o, hΛ o, ho⟩
      have hc : c.affine_ratio_cover_point_coordinates (f.symm Q).toMul y := (hf _ y).1 (by simpa using hQ)
      exact ⟨_, hc, (hσ _ y hc).2 h_ne_zero_35⟩
    · rintro ⟨Q, hQ, h_le_1874⟩
      have hQ' := (hf Q y).2 hQ
      exact ⟨fun i => hQ'.polynomial_window_estimate hρ i, (hσ Q y hQ).1 h_le_1874⟩
  · intro P Q x y _ _ hx hy
    have hx' := (hf P x).2 hx
    have hy' := (hf Q y).2 hy
    refine ⟨G.complete Algebraic_1 _ _ x y hx' hy', fun j l hjl => (hf _ _).1 ?_⟩
    rw [ofMul_mul, ofMul_inv, map_add, map_neg, ← sub_eq_add_neg]
    exact G.sound Algebraic_1 _ _ x y hx' hy' j l hjl

end AbelianSetting_1
