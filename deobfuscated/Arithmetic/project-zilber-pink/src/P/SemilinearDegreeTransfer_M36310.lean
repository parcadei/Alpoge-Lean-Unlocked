import Mathlib
import P.DistLeOfRareResidueError_M16618
set_option autoImplicit false

noncomputable section
namespace MatrixSubmoduleGeometry
open Matrix Complex Cardinal

variable {ι : Type} [Fintype ι]

private lemma eval_add_eq_mul (a b : ℝ) : eval_product_coeff_relation (a + b) = eval_product_coeff_relation a * eval_product_coeff_relation b := by
  unfold eval_product_coeff_relation; rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma product_coefficient_zero : eval_product_coeff_relation 0 = 1 := by simp [eval_product_coeff_relation]

private lemma exponential_nat_mul (n : ℕ) (t : ℝ) : eval_product_coeff_relation (n * t) = eval_product_coeff_relation t ^ n := by
  unfold eval_product_coeff_relation; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

private lemma integer_of_character_eq_one {t : ℝ} (h : eval_product_coeff_relation t = 1) : ∃ n : ℤ, t = n := by
  unfold eval_product_coeff_relation at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
  refine ⟨n, ?_⟩
  have : (t : ℂ) = n := by
    apply mul_left_cancel₀ Complex.two_pi_I_ne_zero
    rw [hn]; ring
  exact_mod_cast this

private lemma adjoint_separator_add_left_2 (E : Matrix ι ι ℤ) (x y z : ι → ℝ) :
    exists_integral_adjoint_separator E (x + y) z = exists_integral_adjoint_separator E x z + exists_integral_adjoint_separator E y z := by
  simp [exists_integral_adjoint_separator, add_dotProduct]

private lemma separator_triangle_inequality (E : Matrix ι ι ℤ) (x y z : ι → ℝ) :
    exists_integral_adjoint_separator E x (y + z) = exists_integral_adjoint_separator E x y + exists_integral_adjoint_separator E x z := by
  simp [exists_integral_adjoint_separator, mulVec_add, dotProduct_add]

private lemma separator_neg_left (E : Matrix ι ι ℤ) (x z : ι → ℝ) : exists_integral_adjoint_separator E (-x) z = -exists_integral_adjoint_separator E x z := by
  simp [exists_integral_adjoint_separator]

private lemma adjoint_separator_skew {E : Matrix ι ι ℤ} (hE : Eᵀ = -E) (x y : ι → ℝ) : exists_integral_adjoint_separator E x y = -exists_integral_adjoint_separator E y x := by
  have hA : (E.map (Int.cast : ℤ → ℝ))ᵀ = -(E.map (Int.cast : ℤ → ℝ)) := by
    ext i j
    have h := congrFun (congrFun hE j) i
    simp only [transpose_apply, neg_apply] at h
    simp [h]
  unfold exists_integral_adjoint_separator
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hA, neg_mulVec, dotProduct_neg]

private lemma skew_pairing_self_eq_zero {E : Matrix ι ι ℤ} (hE : Eᵀ = -E) (x : ι → ℝ) : exists_integral_adjoint_separator E x x = 0 := by
  have := adjoint_separator_skew hE x x; linarith

private lemma dual_add {E : Matrix ι ι ℤ} {L : AddSubgroup (ι → ℤ)} {y z : ι → ℝ}
    (hy : Dual E L y) (hz : Dual E L z) : Dual E L (y + z) := by
  intro a ha
  obtain ⟨m, hm⟩ := hy a ha
  obtain ⟨n, hn⟩ := hz a ha
  exact ⟨m + n, by rw [adjoint_separator_add_left_2, hm, hn]; push_cast; ring⟩

private lemma dual_neg_1 {E : Matrix ι ι ℤ} {L : AddSubgroup (ι → ℤ)} {y : ι → ℝ}
    (hy : Dual E L y) : Dual E L (-y) := by
  intro a ha
  obtain ⟨m, hm⟩ := hy a ha
  exact ⟨-m, by rw [separator_neg_left, hm]; push_cast; ring⟩

private def semilinear_degree_transfer (E : Matrix ι ι ℤ) (W : Submodule ℝ (ι → ℝ)) (w : W) :
    (W → ℂ) →ₗ[ℂ] (W → ℂ) where
  toFun F p := eval_product_coeff_relation (exists_integral_adjoint_separator E w p / 2) * F (p + w)
  map_add' F G := by funext p; simp only [Pi.add_apply]; ring
  map_smul' c F := by funext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private lemma translation_composition_cocycle {E : Matrix ι ι ℤ} (hE : Eᵀ = -E) {W : Submodule ℝ (ι → ℝ)} (w w' : W) :
    (semilinear_degree_transfer E W w).comp (semilinear_degree_transfer E W w') = eval_product_coeff_relation (exists_integral_adjoint_separator E w' w) • (semilinear_degree_transfer E W w').comp (semilinear_degree_transfer E W w) := by
  ext F p
  simp only [semilinear_degree_transfer, LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
    LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_add]
  have key : eval_product_coeff_relation (exists_integral_adjoint_separator E w p / 2) * eval_product_coeff_relation (exists_integral_adjoint_separator E w' (p + w) / 2) =
      eval_product_coeff_relation (exists_integral_adjoint_separator E w' w) * (eval_product_coeff_relation (exists_integral_adjoint_separator E w' p / 2) * eval_product_coeff_relation (exists_integral_adjoint_separator E w (p + w') / 2)) := by
    rw [← eval_add_eq_mul, ← eval_add_eq_mul, ← eval_add_eq_mul]
    congr 1
    rw [separator_triangle_inequality, separator_triangle_inequality, adjoint_separator_skew hE w w']
    ring
  rw [add_right_comm p w' w, ← mul_assoc, key]
  ring

private lemma transfer_comp_neg_eq_id {E : Matrix ι ι ℤ} (hE : Eᵀ = -E) {W : Submodule ℝ (ι → ℝ)} (w : W) :
    (semilinear_degree_transfer E W w).comp (semilinear_degree_transfer E W (-w)) = LinearMap.id := by
  ext F p
  simp only [semilinear_degree_transfer, LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
    LinearMap.id_coe, id_eq, Submodule.coe_add, Submodule.coe_neg, add_neg_cancel_right]
  rw [← mul_assoc, ← eval_add_eq_mul, separator_neg_left, separator_triangle_inequality, skew_pairing_self_eq_zero hE]
  have : exists_integral_adjoint_separator E w p / 2 + -(exists_integral_adjoint_separator E w p + 0) / 2 = 0 := by ring
  rw [this, product_coefficient_zero, one_mul]

private lemma translation_apply_shift {E : Matrix ι ι ℤ} {W : Submodule ℝ (ι → ℝ)}
    (h_loc_8922 : ∀ y z (f : (ι → ℝ) → ℂ), PeriodUniformization E y (PeriodUniformization E z f) = eval_product_coeff_relation (exists_integral_adjoint_separator E z y / 2) • PeriodUniformization E (y + z) f)
    (θ : (ι → ℝ) → ℂ) (w : W) (y : ι → ℝ) :
    semilinear_degree_transfer E W w (fun x : W => PeriodUniformization E y θ x) = eval_product_coeff_relation (exists_integral_adjoint_separator E y w / 2) • fun x : W => PeriodUniformization E (w + y) θ x := by
  funext p
  have h := congrFun (h_loc_8922 w y θ) p
  simp only [semilinear_degree_transfer, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_add, Pi.smul_apply]
  exact h

theorem curve_point_bound_of_matrix_identity : uniform_lie_comparison → curve_point_bound_3 := by
  intro hA1 ι _ _ E θ L W r hE ⟨y₀, hy₀, hθ⟩ h_linIndep_45
  have h_loc_8922 := (hA1 ι E 0).1
  let family : {y : ι → ℝ // Dual E L y} → (W → ℂ) := fun y x => PeriodUniformization E y.1 θ x
  obtain ⟨V, hV⟩ : ∃ V : Submodule ℂ (W → ℂ), V = Submodule.span ℂ (Set.range family) := ⟨_, rfl⟩
  obtain ⟨b, h_loc_20547, h_loc_21399, h_loc_3763⟩ := exists_linearIndependent ℂ (Set.range family)
  have hcard : #b < r := by
    by_contra h
    rw [not_lt] at h
    rw [← Cardinal.mk_fin r] at h
    obtain ⟨g⟩ := (Cardinal.le_def _ _).1 h
    choose y hy using fun i => h_loc_20547 (g i).2
    obtain ⟨ξ, hξ, hsum⟩ := h_linIndep_45 (fun i => (y i).1) (fun i => (y i).2)
    apply hξ
    funext i
    refine Fintype.linearIndependent_iff.1 (h_loc_3763.comp g g.injective) ξ ?_ i
    funext x
    have := hsum x x.2
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, ← hy]
    exact this
  have hrank : Module.rank ℂ V < r := by
    rw [hV, ← h_loc_21399, rank_span_set h_loc_3763]
    exact hcard
  have : FiniteDimensional ℂ V :=
    Module.rank_lt_aleph0_iff.1 (hrank.trans (Cardinal.natCast_lt_aleph0))
  have hpos : 0 < Module.finrank ℂ V := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    refine ⟨⟨family ⟨y₀, hy₀⟩, hV ▸ Submodule.subset_span ⟨_, rfl⟩⟩, fun h0 => hθ ?_⟩
    have h := congrFun (congrArg Subtype.val h0) 0
    simpa [family, PeriodUniformization, exists_integral_adjoint_separator, eval_product_coeff_relation] using h
  refine ⟨Module.finrank ℂ V, hpos, Module.finrank_lt_of_rank_lt hrank, ?_⟩
  intro w hw w' hw' h_loc_24226 h_arg_9515
  have hmaps : ∀ u : W, Dual E L u → ∀ F ∈ V, semilinear_degree_transfer E W u F ∈ V := by
    intro u hu F hF
    have hle : V ≤ V.comap (semilinear_degree_transfer E W u) := by
      rw [hV, Submodule.span_le]
      rintro _ ⟨y, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, translation_apply_shift h_loc_8922]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_, dual_add hu y.2⟩, rfl⟩)
    exact hle hF
  have dif_105 : ∀ (u : W) (hu : Dual E L u), LinearMap.det ((semilinear_degree_transfer E W u).restrict (hmaps u hu)) ≠ 0 := by
    intro u hu
    have h_loc_6260 : Dual E L ((-u : W) : ι → ℝ) := by
      rw [Submodule.coe_neg]; exact dual_neg_1 hu
    have h : ((semilinear_degree_transfer E W u).restrict (hmaps u hu)).comp ((semilinear_degree_transfer E W (-u)).restrict (hmaps (-u) h_loc_6260))
        = LinearMap.id := by
      refine LinearMap.ext fun F => Subtype.ext ?_
      simpa using LinearMap.congr_fun (transfer_comp_neg_eq_id hE u) F
    have h' := congrArg LinearMap.det h
    rw [LinearMap.det_comp, LinearMap.det_id] at h'
    exact left_ne_zero_of_mul_eq_one h'
  set a : W := ⟨w, hw⟩
  set a' : W := ⟨w', hw'⟩
  have hcomm : ((semilinear_degree_transfer E W a).restrict (hmaps a h_loc_24226)).comp ((semilinear_degree_transfer E W a').restrict (hmaps a' h_arg_9515))
      = eval_product_coeff_relation (exists_integral_adjoint_separator E w' w) • ((semilinear_degree_transfer E W a').restrict (hmaps a' h_arg_9515)).comp
        ((semilinear_degree_transfer E W a).restrict (hmaps a h_loc_24226)) := by
    refine LinearMap.ext fun F => Subtype.ext ?_
    simpa using LinearMap.congr_fun (translation_composition_cocycle hE a a') F
  have ten_101 : eval_product_coeff_relation (exists_integral_adjoint_separator E w' w) ^ Module.finrank ℂ V = 1 := by
    have h := congrArg LinearMap.det hcomm
    rw [LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_comp] at h
    have eva_108 := mul_ne_zero (dif_105 a h_loc_24226) (dif_105 a' h_arg_9515)
    refine mul_right_cancel₀ eva_108 ?_
    linear_combination -h
  obtain ⟨n, hn⟩ := integer_of_character_eq_one ((exponential_nat_mul _ _).trans ten_101)
  refine ⟨-n, ?_⟩
  rw [adjoint_separator_skew hE w w', mul_neg, hn]
  push_cast
  ring

end MatrixSubmoduleGeometry
