import P.WittSizeBoundZero_M26894
import P.RecursiveDegreeBoundMono_M56668
import P.PolynomialParametrizationConditionHold_M91036
import P.AevalEsymmMemWittSubmodule_M10468
import P.CoeffAddIterateVerschiebung_M91338

section

noncomputable section

namespace ExplicitBounds_1.PolynomialAlgebra_2

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 Polynomial

section Roots

variable {p : ℕ} [Fact p.Prime] {Ω : Type} [CommRing Ω] {N : ℕ}

private theorem pow_coeff_zero {R : Type} [CommRing R] (a : WittVector p R) (m : ℕ) :
    (a ^ m).coeff 0 = a.coeff 0 ^ m := by
  rw [← WittVector.constantCoeff_apply, map_pow, WittVector.constantCoeff_apply]

private abbrev witt_evaluation (i : Fin N) : WittVector p (Fin N → Ω) →+* WittVector p Ω :=
  WittVector.map (Pi.evalRingHom (fun _ : Fin N => Ω) i)

private abbrev constant_witt_hom : WittVector p Ω →+* WittVector p (Fin N → Ω) :=
  WittVector.map (Pi.constRingHom (Fin N) Ω)

private theorem witt_coeff_apply (a : WittVector p (Fin N → Ω)) (j : ℕ) (i : Fin N) :
    a.coeff j i = (witt_evaluation i a).coeff j := by
  simp [WittVector.map_coeff]

private theorem witt_vector_ext_of_projections {a b : WittVector p (Fin N → Ω)}
    (h : ∀ i, witt_evaluation i a = witt_evaluation i b) : a = b :=
  WittVector.ext fun j => funext fun i => by rw [witt_coeff_apply, witt_coeff_apply, h]

private theorem project_diagonal_witt_vector (i : Fin N) (a : WittVector p Ω) :
    witt_evaluation i (constant_witt_hom a) = a :=
  WittVector.ext fun j => by simp [WittVector.map_coeff]

private theorem witt_projection_mk (i : Fin N) (f : Fin N → WittVector p Ω) :
    witt_evaluation i (WittVector.mk p fun j i => (f i).coeff j) = f i :=
  WittVector.ext fun j => by simp [WittVector.map_coeff]

private theorem witt_projection_eval (i : Fin N) (q : (WittVector p Ω)[X]) (t : WittVector p (Fin N → Ω)) :
    witt_evaluation i ((q.map constant_witt_hom).eval t) = q.eval (witt_evaluation i t) := by
  rw [← eval₂_at_apply, ← eval_map, Polynomial.map_map]
  congr 1
  have : (witt_evaluation (p := p) (Ω := Ω) i).comp constant_witt_hom = RingHom.id _ :=
    RingHom.ext (project_diagonal_witt_vector i)
  rw [this, Polynomial.map_id]

private theorem witt_polynomial_coeff_zero {M : ℕ} (c : Fin (M + 1) → WittVector p Ω)
    (I : WittVector p (Fin N → Ω)) (i : Fin N) :
    (∑ j : Fin (M + 1), constant_witt_hom (c j) * I ^ (j : ℕ)).coeff 0 i =
      ∑ j : Fin (M + 1), (c j).coeff 0 * I.coeff 0 i ^ (j : ℕ) := by
  rw [← WittVector.constantCoeff_apply, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, Pi.mul_apply, Pi.pow_apply, WittVector.constantCoeff_apply,
    WittVector.constantCoeff_apply, WittVector.map_coeff]
  rfl

end Roots

private theorem sum_inv_pow_eq {F : Type} [Field F] {M : ℕ} {t z : F} (c : Fin (M + 1) → F)
    (ht : t ≠ 0) (h : t ^ M * z = ∑ j : Fin (M + 1), c j * t ^ (M - j)) :
    ∑ j : Fin (M + 1), c j * t⁻¹ ^ (j : ℕ) = z := by
  apply mul_left_cancel₀ (pow_ne_zero M ht)
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_sub₀ _ ht (Nat.lt_succ_iff.1 j.2), inv_pow]
  ring

theorem positive_definite_adjoint_identity (N M n k : ℕ) (hn : 0 < n) :
    ∃ E k' : ℕ, 0 < E ∧ ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η ζ Ω : Type)
      [Field Ω] [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin N → WittVector p Ω)
      (Z : Fin N → ζ → WittVector p Ω) (a : ζ → Fin (M + 1) → η) (R : Pol_101 K fun _ : ζ => n) (y : Ω),
      (∀ i, (coordinate_factor_1 ε i).coeff 0 ≠ 0) → (∀ j < N, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
      (∀ i w, ε i ^ M * Z i w = ∑ j, x (a w j) * ε i ^ (M - j)) → R ∈ weight_filtration_1 p _ K 1 k →
      (∀ i, y = ev K _ (Z i) R) →
      (∑ i, coordinate_factor_1 ε i ^ E).coeff 0 ^ p ^ (n - 1) * y ∈ witt_evaluation_submodule p K n x k' := by
  obtain ⟨c₂, hc₂⟩ := prime_field_polynomial_estimate_1 N 2 n
  obtain ⟨c₄, hc₄⟩ := prime_field_polynomial_estimate_1 1 (1 + M * c₂ + M * (N + 2)) n
  refine ⟨c₄ * k + 1, (N + 2 + 1) * (c₄ * k + 1), Nat.succ_pos _, ?_⟩
  intro p _ K _ _ η ζ Ω _ _ x ε Z a R y hw hx int_109 h_loc_23653 hy
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have gen : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)) (l : ι),
      witt_vector_size_bound p K n F ((1 : ℕ) : ℝ) (F l) := fun F l => by
    rw [Nat.cast_one]; exact witt_coordinate_size_bound K n F l
  obtain ⟨g, hg⟩ : ∃ g : (WittVector p Ω)[X], g = ∏ i, (X - C (ε i)) := ⟨_, rfl⟩
  have hgm : g.Monic := hg ▸ monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (ε i)
  have h_loc_11898 : g.natDegree = N := by
    rw [hg, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (ε i)]; simp
  obtain ⟨e, he⟩ : ∃ e : Fin N → Ω, e = fun i => (ε i).coeff 0 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin N → Ω, d = fun i => ((derivative g).eval (ε i)).coeff 0 := ⟨_, rfl⟩
  obtain ⟨v, wed_100⟩ : ∃ v : Fin N → Ω, v = fun i => (coordinate_factor_1 ε i).coeff 0 := ⟨_, rfl⟩
  have h_loc_4915 : ∀ i, v i = d i * e i := fun i => by
    simp only [wed_100, hd, he, coordinate_factor_1, ← hg, WittVector.mul_coeff_zero]
  have height_cons_one_le_sum : ∀ i, v i ≠ 0 := fun i => by rw [wed_100]; exact hw i
  have has_matrix_derivative_at_ratio : ∀ i, d i ≠ 0 := fun i => left_ne_zero_of_mul (h_loc_4915 i ▸ height_cons_one_le_sum i)
  have he0 : ∀ i, e i ≠ 0 := fun i => right_ne_zero_of_mul (h_loc_4915 i ▸ height_cons_one_le_sum i)
  obtain ⟨u₀, h_mem_1062⟩ : ∃ u₀ : Fin N → Ω, u₀ = fun i => (v i)⁻¹ := ⟨_, rfl⟩
  have hvu : v * u₀ = 1 := funext fun i => by
    simp only [Pi.mul_apply, Pi.one_apply, h_mem_1062]; exact mul_inv_cancel₀ (height_cons_one_le_sum i)
  have h_loc_16179 : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      (∀ l, witt_vector_size_bound p K n F ((1 : ℕ) : ℝ) (constant_witt_hom (x l))) →
        ∀ m, witt_vector_size_bound p K n F ((1 : ℕ) : ℝ) ((g.map constant_witt_hom).coeff m) := by
    intro ι F hF m
    rw [coeff_map]
    rcases lt_trichotomy m N with hm | hm | hm
    · obtain ⟨l, hl⟩ := hx m hm
      rw [← hg] at hl; rw [hl]; exact hF l
    · rw [hm, show g.coeff N = 1 from h_loc_11898 ▸ hgm.coeff_natDegree, map_one]
      simpa using (witt_size_bound_int_cast K n F 1).mono (Nat.cast_nonneg 1)
    · rw [coeff_eq_zero_of_natDegree_lt (h_loc_11898 ▸ hm), map_zero]; exact witt_size_bound_zero K n F _
  have h_loc_1555 : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      (∀ l, witt_vector_size_bound p K n F ((1 : ℕ) : ℝ) (constant_witt_hom (x l))) →
        ∀ m, witt_vector_size_bound p K n F ((1 : ℕ) : ℝ) (((derivative g).map constant_witt_hom).coeff m) := by
    intro ι F hF m
    rw [← derivative_map, coeff_derivative]
    have h1 : witt_vector_size_bound p K n F ((0 : ℕ) : ℝ) ((m : WittVector p (Fin N → Ω)) + 1) := by
      simpa using witt_size_bound_int_cast K n F (m + 1)
    simpa using (h_loc_16179 F hF (m + 1)).mul h1
  have h_loc_10118 : (g.map (constant_witt_hom (N := N))).natDegree ≤ N := natDegree_map_le.trans h_loc_11898.le
  have h_le_4383 : ((derivative g).map (constant_witt_hom (N := N))).natDegree ≤ N :=
    natDegree_map_le.trans ((natDegree_derivative_le g).trans (by rw [h_loc_11898]; exact Nat.sub_le N 1))
  have h_loc_22109 : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      witt_vector_size_bound p K n F ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) →
        (∀ l, witt_vector_size_bound p K n F ((1 : ℕ) : ℝ) (constant_witt_hom (x l))) →
        witt_vector_size_bound p K n F ((N + 1) * 1 : ℕ)
          (((derivative g).map constant_witt_hom).eval (WittVector.teichmuller p e)) :=
    fun F lie_bracket_eq_zero_of_ne hF => witt_vector_size_bound.eval _ (h_loc_1555 F hF) lie_bracket_eq_zero_of_ne h_le_4383
  have h_loc_13041 : (((derivative g).map constant_witt_hom).eval (WittVector.teichmuller p e)).coeff 0 = d :=
    funext fun i => by
      rw [witt_coeff_apply, witt_projection_eval]
      simp only [witt_evaluation, WittVector.map_teichmuller, hd]
      exact ExplicitBounds_1.witt_vector_ring.eval_coeff_zero_congr _ (by simp [WittVector.teichmuller_coeff_zero, he])
  have hΛ : (((derivative g).map constant_witt_hom).eval (WittVector.teichmuller p e) *
      WittVector.teichmuller p e).coeff 0 = v := by
    rw [WittVector.mul_coeff_zero, h_loc_13041, WittVector.teichmuller_coeff_zero]
    funext i; exact (h_loc_4915 i).symm
  set F₁ : Option η → WittVector p (Fin N → Ω) :=
    fun o => o.elim (WittVector.teichmuller p e) fun l => constant_witt_hom (x l)
  set F₂ : Option (Option η) → WittVector p (Fin N → Ω) :=
    fun o => o.elim (WittVector.teichmuller p u₀) F₁
  have h_loc_5261 : witt_vector_size_bound p K n F₁ ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) := gen F₁ none
  have h_loc_15826 : witt_vector_size_bound p K n F₂ ((1 : ℕ) : ℝ) (WittVector.teichmuller p u₀) := gen F₂ none
  have h_loc_22838 : witt_vector_size_bound p K n F₂ ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) := gen F₂ (some none)
  have h_loc_10354 : ∀ l, witt_vector_size_bound p K n F₁ ((1 : ℕ) : ℝ) (constant_witt_hom (x l)) := fun l => gen F₁ (some l)
  have h_loc_15626 : ∀ l, witt_vector_size_bound p K n F₂ ((1 : ℕ) : ℝ) (constant_witt_hom (x l)) :=
    fun l => gen F₂ (some (some l))
  have hv₁ : witt_vector_size_bound p K n F₁ ((N + 2 : ℕ) : ℝ) (WittVector.teichmuller p v) := by
    have h := ((h_loc_22109 F₁ h_loc_5261 h_loc_10354).mul h_loc_5261).witt_size_teichmuller
    rw [hΛ] at h
    exact h.mono (Nat.cast_le.2 (by omega))
  set compatible_presentation_maps := ((derivative g).map constant_witt_hom).eval (WittVector.teichmuller p e) *
    WittVector.teichmuller p u₀ with h_loc_17819
  have hI : witt_vector_size_bound p K n F₂ ((N + 2 : ℕ) : ℝ) compatible_presentation_maps :=
    ((h_loc_22109 F₂ h_loc_22838 h_loc_15626).mul h_loc_15826).mono (Nat.cast_le.2 (by omega))
  have hI0 : compatible_presentation_maps.coeff 0 = fun i => (e i)⁻¹ := by
    rw [h_loc_17819, WittVector.mul_coeff_zero, h_loc_13041, WittVector.teichmuller_coeff_zero]
    funext i
    simp only [Pi.mul_apply, h_mem_1062]
    rw [h_loc_4915 i, mul_inv, ← mul_assoc, mul_inv_cancel₀ (has_matrix_derivative_at_ratio i), one_mul]
  set h_loc_10962 : WittVector p (Fin N → Ω) := WittVector.mk p fun j i => (ε i).coeff j with h_loc_7603
  have hε0 : h_loc_10962.coeff 0 = e := by rw [h_loc_7603, WittVector.coeff_mk, he]
  have h_loc_25206 : (((derivative g).map constant_witt_hom).eval h_loc_10962).coeff 0 = d := funext fun i => by
    rw [witt_coeff_apply, witt_projection_eval, h_loc_7603, witt_projection_mk, hd]
  have h_loc_4254 : witt_vector_size_bound p K n F₂ c₂ h_loc_10962 := by
    refine hc₂ p K _ _ F₂ (g.map constant_witt_hom) h_loc_10962 (e * u₀) h_loc_10118
      (fun m => (h_loc_16179 F₂ h_loc_15626 m).mono (by norm_num)) ?_ ?_ ?_ ?_
    · refine witt_vector_ext_of_projections fun i => ?_
      rw [witt_projection_eval, h_loc_7603, witt_projection_mk, map_zero, hg, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    · rw [derivative_map, h_loc_25206]
      funext i
      simp only [Pi.mul_apply, Pi.one_apply, h_mem_1062]
      rw [h_loc_4915 i, mul_inv, mul_comm (d i)⁻¹, ← mul_assoc, mul_inv_cancel₀ (he0 i), one_mul,
        inv_mul_cancel₀ (has_matrix_derivative_at_ratio i)]
    · rw [hε0]; exact h_loc_22838.mono (by norm_num)
    · rw [map_mul]; exact (h_loc_22838.mul h_loc_15826).mono (by norm_num)
  set compatible_residues : ζ → WittVector p (Fin N → Ω) := fun w => WittVector.mk p fun j i => (Z i w).coeff j
    with h_loc_2215
  have h_diff : ∀ w, (∑ j : Fin (M + 1), constant_witt_hom (x (a w j)) * compatible_presentation_maps ^ (j : ℕ)).coeff 0 =
      (compatible_residues w).coeff 0 := fun w => by
    funext i
    rw [witt_polynomial_coeff_zero, hI0]
    simp only [h_loc_2215, WittVector.coeff_mk, he]
    have hz := congrArg WittVector.constantCoeff (int_109 i w)
    simp only [map_mul, map_pow, map_sum, WittVector.constantCoeff_apply] at hz
    exact sum_inv_pow_eq _ (by simpa [he] using he0 i) hz
  have hZc : ∀ w, witt_vector_size_bound p K n F₂ c₄ (compatible_residues w) := fun w => by
    have hA : witt_vector_size_bound p K n F₂ (M * c₂ : ℕ) (h_loc_10962 ^ M) := h_loc_4254.pow M
    have hB : witt_vector_size_bound p K n F₂ (1 + M * c₂ : ℕ)
        (-(∑ j : Fin (M + 1), constant_witt_hom (x (a w j)) * h_loc_10962 ^ (M - j))) :=
      witt_vector_size_bound.exi_106 <| witt_size_sum _ _ fun j _ => ((h_loc_15626 _).mul (h_loc_4254.pow (M - j))).mono
        (Nat.cast_le.2 (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _))
    have hΨ : witt_vector_size_bound p K n F₂ (1 + M * (N + 2) : ℕ)
        (∑ j : Fin (M + 1), constant_witt_hom (x (a w j)) * compatible_presentation_maps ^ (j : ℕ)) :=
      witt_size_sum _ _ fun j _ => ((h_loc_15626 _).mul (hI.pow j)).mono (Nat.cast_le.2
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 j.2)) _))
    refine hc₄ p K _ _ F₂
      (C (h_loc_10962 ^ M) * X + C (-(∑ j : Fin (M + 1), constant_witt_hom (x (a w j)) * h_loc_10962 ^ (M - j))))
      (compatible_residues w) ((compatible_presentation_maps ^ M).coeff 0) natDegree_linear_le ?_ ?_ ?_ ?_ ?_
    · intro m
      rw [coeff_add, coeff_C_mul_X, coeff_C]
      refine witt_vector_size_bound.add ?_ ?_
      · split_ifs
        · exact hA.mono (Nat.cast_le.2 ((Nat.le_add_left _ 1).trans (Nat.le_add_right _ _)))
        · exact witt_size_bound_zero K n F₂ _
      · split_ifs
        · exact hB.mono (Nat.cast_le.2 (Nat.le_add_right _ _))
        · exact witt_size_bound_zero K n F₂ _
    · refine witt_vector_ext_of_projections fun i => ?_
      rw [eval_add, eval_mul, eval_C, eval_X, eval_C]
      simp only [map_add, map_mul, map_pow, map_neg, map_sum, map_zero, h_loc_7603, h_loc_2215, witt_projection_mk,
        project_diagonal_witt_vector]
      rw [int_109 i w, add_neg_cancel]
    · simp only [derivative_add, derivative_C_mul_X, derivative_C, add_zero, eval_C]
      rw [pow_coeff_zero, pow_coeff_zero, hI0, hε0, ← mul_pow]
      have h1 : (fun i => (e i)⁻¹) * e = 1 := funext fun i => inv_mul_cancel₀ (he0 i)
      rw [h1, one_pow]
    · rw [← h_diff w]
      exact hΨ.witt_size_teichmuller.mono
        (Nat.cast_le.2 (Nat.add_le_add_right (Nat.le_add_right 1 _) _))
    · exact (hI.pow M).witt_size_teichmuller.mono (Nat.cast_le.2 (Nat.le_add_left _ _))
  have h_loc_14009 : ev K (fun _ : ζ => n) compatible_residues R = fun _ => y := funext fun i => by
    change Pi.evalAlgHom K (fun _ => Ω) i (ev K _ compatible_residues R) = y
    rw [hy i]
    unfold ev
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 1
  have hmem : (fun _ => y : Fin N → Ω) ∈ witt_evaluation_submodule p K n F₂ ((c₄ * k + 1 : ℕ) : ℝ) := by
    have h := witt_evaluation_submodule_le_scaled hZc k (Submodule.mem_map_of_mem h_loc_23653)
    rw [AlgHom.toLinearMap_apply, h_loc_14009] at h
    exact witt_evaluation_submodule_mono p K n F₂ (by push_cast; linarith) h
  have nonvanishing_on_closed_ball_of_frequently := polynomial_parametrization_condition_holds p K n (Option η) (Fin N → Ω) F₁ v u₀ (N + 2) (c₄ * k + 1) hn hvu hv₁ _
    hmem
  have h_exists_30 : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0 := by
    intro j hj
    obtain ⟨l, hl⟩ := hx j hj
    refine ⟨l, ?_⟩
    have h : ∏ i, (X - C (e i)) = (∏ i, (X - C (ε i))).map WittVector.constantCoeff := by
      simp [Polynomial.map_prod, he]
    rw [h, coeff_map, hl, WittVector.constantCoeff_apply]
  have h1 : (∑ i, coordinate_factor_1 ε i ^ (c₄ * k + 1)).coeff 0 = ∑ i, v i ^ (c₄ * k + 1) := by
    rw [← WittVector.constantCoeff_apply, map_sum]
    simp only [map_pow, WittVector.constantCoeff_apply, wed_100]
  rw [h1, sum_pow_char_pow (p := p), Finset.sum_mul]
  convert witt_root_product_coefficient_bound x e hn h_exists_30 nonvanishing_on_closed_ball_of_frequently using 2 with i
  simp only [Pi.mul_apply, Pi.pow_apply, pow_mul]

end ExplicitBounds_1.PolynomialAlgebra_2
