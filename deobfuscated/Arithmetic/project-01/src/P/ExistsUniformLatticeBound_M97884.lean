import P.NormKroneckerEqMul_M86950
set_option autoImplicit false

namespace ValuedPolynomialAlgebra.IntermediateFieldMvPolynomial
open MvPolynomial ValuedFieldExtensions_6 E291425 ValuedFieldExtensions_3 ArithmeticPolynomials_5 Height
noncomputable section
attribute [local irreducible] ArithmeticPolynomials_5.exists_ring_maps_with_nilpotent_images

theorem coe_algebra_map_rat (K : IntermediateField ℚ base_field) (a : ℚ) : ((algebraMap ℚ K a : K) : base_field) = (a : base_field) :=
  (IsScalarTower.algebraMap_apply ℚ K base_field a).symm.trans (eq_ratCast _ a)

theorem affine_height_rat_cast {ι : Type} [Fintype ι] (q : ι → ℚ) : affineHeight_1 (fun i => (q i : base_field)) = logHeight q := by
  let K := translated_modular_norm.gen (fun i => (q i : base_field))
  have h1 := affine_height_embedding_1 K (fun i => algebraMap ℚ K.F (q i))
  have h2 := log_height_algebra_map_eq_finrank_mul_2 (K := ℚ) (L := K.F) q
  have e : (fun i => ((algebraMap ℚ K.F (q i) : K.F) : base_field)) = fun i => (q i : base_field) :=
    funext fun i => coe_algebra_map_rat K.F (q i)
  rw [e] at h1
  rw [h1, h2]
  have hd : (Module.finrank ℚ K.F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  field_simp

def rational_grid (u : ℕ) : Finset ℚ :=
  (Finset.Icc (1 : ℕ) (3 ^ u) ×ˢ Finset.Icc (-((3 ^ u : ℕ) : ℤ)) ((3 ^ u : ℕ) : ℤ)).image fun p => (p.2 : ℚ) / p.1

theorem mem_height_finset_of_le (u : ℕ) (r : ℚ) (h : logHeight₁ r ≤ u) : r ∈ rational_grid u := by
  have hH : mulHeight₁ r ≤ (3 : ℝ) ^ u := by
    have e : mulHeight₁ r = Real.exp (logHeight₁ r) := by
      rw [logHeight₁_eq_log_mulHeight₁, Real.exp_log (mulHeight₁_pos r)]
    rw [e]
    calc Real.exp (logHeight₁ r) ≤ Real.exp u := Real.exp_le_exp.mpr h
      _ = Real.exp 1 ^ u := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ 3 ^ u := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) u
  rw [Rat.mulHeight₁_eq_max] at hH
  have h1 : (r.num.natAbs : ℝ) ≤ 3 ^ u := le_trans (by exact_mod_cast le_max_left r.num.natAbs r.den) hH
  have h2 : (r.den : ℝ) ≤ 3 ^ u := le_trans (by exact_mod_cast le_max_right r.num.natAbs r.den) hH
  have h_loc_21736 : r.num.natAbs ≤ 3 ^ u := by exact_mod_cast h1
  have h2' : r.den ≤ 3 ^ u := by exact_mod_cast h2
  have h3 : |r.num| ≤ ((3 ^ u : ℕ) : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast h_loc_21736
  exact Finset.mem_image.mpr ⟨(r.den, r.num), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt r.pos, h2'⟩,
    Finset.mem_Icc.mpr ⟨(abs_le.mp h3).1, (abs_le.mp h3).2⟩⟩, Rat.num_div_den r⟩

theorem card_infinite_places_le_finrank_1 (u : ℕ) : (rational_grid u).card ≤ 4 ^ (2 * u + 1) := by
  unfold rational_grid
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Nat.card_Icc, Int.card_Icc]
  have h3 : 3 ^ u ≤ 4 ^ u := Nat.pow_le_pow_left (by norm_num) u
  have h1 : 1 ≤ 3 ^ u := Nat.one_le_pow _ _ (by norm_num)
  generalize 3 ^ u = B at h3 h1 ⊢
  have e : ((B : ℤ) + 1 - -(B : ℤ)).toNat = 2 * B + 1 := by omega
  rw [e, Nat.add_sub_cancel]
  calc B * (2 * B + 1) ≤ 4 ^ u * (4 * 4 ^ u) := Nat.mul_le_mul h3 (by linarith)
    _ = 4 ^ (2 * u + 1) := by ring

theorem exists_linear_form_vanishing {M κ δ : ℕ} (D : OrthogonalMatrixSplitting M κ δ) (s : number_field_coordinates M) :
    ∃ l : OrthogonalTripotentDecomposition M base_field, l.IsHomogeneous 1 ∧ l ∉ D.I ∧ ∀ c : base_field, eval (c • s) l = 0 := by
  by_contra hno
  have key : ∀ l : OrthogonalTripotentDecomposition M base_field, l.IsHomogeneous 1 → (∀ c : base_field, eval (c • s) l = 0) → l ∈ D.I :=
    fun l hl wed_100 => by_contra fun hn => hno ⟨l, hl, hn, wed_100⟩
  obtain ⟨i0, a, ha⟩ : ∃ (i0 : Fin (M + 1)) (a : Fin (M + 1) → base_field), ∀ j (c : base_field),
      eval (c • s) (X j - MvPolynomial.C (a j) * X i0 : OrthogonalTripotentDecomposition M base_field) = 0 := by
    by_cases hs : s = 0
    · exact ⟨0, 0, fun j c => by simp [hs]⟩
    · obtain ⟨i0, mul_vec_mem_kernel⟩ := Function.ne_iff.mp hs
      have h_loc_1735 : s i0 ≠ 0 := mul_vec_mem_kernel
      refine ⟨i0, fun j => s j / s i0, fun j c => ?_⟩
      have e : s j / s i0 * (c * s i0) = c * s j := by
        rw [mul_comm c (s i0), ← mul_assoc, div_mul_cancel₀ _ h_loc_1735, mul_comm]
      simp only [map_sub, map_mul, eval_X, eval_C, Pi.smul_apply, smul_eq_mul]
      rw [e, sub_self]
  have hh : ∀ j, (X j - MvPolynomial.C (a j) * X i0 : OrthogonalTripotentDecomposition M base_field).IsHomogeneous 1 := fun j => by
    rw [← mem_homogeneousSubmodule, C_mul']
    exact Submodule.sub_mem _ ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X (R := base_field) (i := j)))
      (Submodule.smul_mem _ _ ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X (R := base_field) (i := i0))))
  have hI : ∀ j, (X j - MvPolynomial.C (a j) * X i0 : OrthogonalTripotentDecomposition M base_field) ∈ D.I := fun j => key _ (hh j) (ha j)
  let mk := Ideal.Quotient.mkₐ base_field D.I
  have hx : ∀ j, mk (X j) = a j • mk (X i0) := fun j => by
    have h0 : mk (X j - MvPolynomial.C (a j) * X i0) = 0 := by
      rw [Ideal.Quotient.mkₐ_eq_mk]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (hI j)
    have hc : mk (MvPolynomial.C (a j)) = algebraMap base_field _ (a j) := mk.commutes (a j)
    rw [map_sub, map_mul, hc, ← Algebra.smul_def, sub_eq_zero] at h0
    exact h0
  let φ : Polynomial base_field →ₐ[base_field] (OrthogonalTripotentDecomposition M base_field ⧸ D.I) := Polynomial.aeval (mk (X i0))
  let ψ : OrthogonalTripotentDecomposition M base_field →ₐ[base_field] Polynomial base_field := aeval fun j => Polynomial.C (a j) * Polynomial.X
  have hc : φ.comp ψ = mk := by
    apply MvPolynomial.algHom_ext; intro j
    simp only [AlgHom.comp_apply, ψ, φ, aeval_X, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    rw [hx j, Algebra.smul_def]
  have hs : Function.Surjective φ := fun z => by
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mkₐ_surjective base_field D.I z
    exact ⟨ψ P, by rw [← AlgHom.comp_apply, hc]⟩
  have h1 := trdeg_le_of_surjective φ hs
  rw [Polynomial.trdeg_of_isDomain, D.dim] at h1
  have h2 : κ + 1 ≤ 1 := by exact_mod_cast h1
  have := D.pos
  omega

theorem not_subspace_condition_of_bound {M κ δ : ℕ} (D : OrthogonalMatrixSplitting M κ δ) (k G : ℕ) (ok : D.AffineRelationSystem k G) (u : ℕ) (hu : ArithmeticPolynomials_5.T 6 (k + u) ≤ G)
    (hl : D.wit_100 1 u) : False := by
  classical
  let S : Finset (number_field_coordinates M) := (Fintype.piFinset fun _ : Fin (M + 1) => rational_grid u).image fun r j => (r j : base_field)
  choose l level_ne_one exc_100 h_loc_12444 using exists_linear_form_vanishing D
  have hH : (∏ s ∈ S, l s).IsHomogeneous S.card := by
    rw [Finset.card_eq_sum_ones]; exact IsHomogeneous.prod S l _ fun s _ => level_ne_one s
  have h_mem_1325 : (∏ s ∈ S, l s) ∉ D.I := fun h => by
    obtain ⟨s, _, hs⟩ := (Ideal.IsPrime.prod_mem_iff (hp := D.prime)).mp h
    exact exc_100 s hs
  have hk : M + 1 ≤ k := by have := ok.le; have := D.two; omega
  have hR : k + u ≤ ArithmeticPolynomials_5.T 0 (k + u) := ArithmeticPolynomials_5.le_iterate 0 (k + u)
  have hT : 4 ^ ((2 * u + 1) * (M + 1)) ≤ ArithmeticPolynomials_5.T 6 (k + u) := by
    refine ArithmeticPolynomials_5.flat_local_transfer_1 4 0 ?_
    refine ArithmeticPolynomials_5.Le.pow ArithmeticPolynomials_5.Le.exists_exponential_counting_parameters ?_
    refine ArithmeticPolynomials_5.Le.hei_100 (b := (4 * ArithmeticPolynomials_5.T 0 (k + u)) * ArithmeticPolynomials_5.T 0 (k + u)) ?_
      ((ArithmeticPolynomials_5.Le.mul ArithmeticPolynomials_5.Le.exists_exponential_counting_parameters (ArithmeticPolynomials_5.Le.measure_singleton_eq_zero le_rfl)).mul (ArithmeticPolynomials_5.Le.mono (k := 1) (ArithmeticPolynomials_5.Le.measure_singleton_eq_zero (j := 0) le_rfl) (by norm_num)))
    exact Nat.mul_le_mul (by omega) (by omega)
  have hcard : S.card ≤ G := by
    calc S.card ≤ (rational_grid u).card ^ (M + 1) := by
          refine Finset.card_image_le.trans ?_
          rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ (4 ^ (2 * u + 1)) ^ (M + 1) := Nat.pow_le_pow_left (card_infinite_places_le_finrank_1 u) _
      _ = 4 ^ ((2 * u + 1) * (M + 1)) := (pow_mul _ _ _).symm
      _ ≤ ArithmeticPolynomials_5.T 6 (k + u) := hT
      _ ≤ G := hu
  obtain ⟨x, hxP, hx⟩ := ok.dense _ ⟨h_mem_1325, S.card, hcard, hH⟩
  apply hx
  choose q hq using hxP.2.2.1
  have hxq : x = fun j => (q j : base_field) := funext hq
  have tan_101 : q ≠ 0 := fun h => hxP.1 (by rw [hxq, h]; funext j; simp)
  obtain ⟨i0, mul_vec_mem_kernel⟩ := Function.ne_iff.mp tan_101
  have h_loc_1735 : q i0 ≠ 0 := mul_vec_mem_kernel
  set r : Fin (M + 1) → ℚ := (q i0)⁻¹ • q with h_arg_5195
  have hr0 : r i0 = 1 := by simp [h_arg_5195, h_loc_1735]
  have hgr : logHeight r ≤ u := by
    rw [h_arg_5195, logHeight_smul_eq_logHeight q (inv_ne_zero h_loc_1735), ← affine_height_rat_cast, ← hxq]
    simpa [Matrix.one_mulVec] using hl x (D.dist_le_of_approximates_linear (le_trans (le_trans (by norm_num) (ArithmeticPolynomials_5.contains_special_linear_growth _ _)) hu) hxP)
  have hrR : ∀ j, r j ∈ rational_grid u := fun j => mem_height_finset_of_le u (r j) (by
    rw [logHeight₁_eq_logHeight]
    have e : ![r j, 1] = r ∘ ![j, i0] := by funext i; fin_cases i <;> simp [hr0]
    rw [e]; exact (logHeight_comp_le _ _).trans hgr)
  have hsS : (fun j => (r j : base_field)) ∈ S := Finset.mem_image.mpr ⟨r, Fintype.mem_piFinset.mpr hrR, rfl⟩
  have hc : (q i0 : base_field) ≠ 0 := by exact_mod_cast h_loc_1735
  have hxs : x = (q i0 : base_field) • fun j => (r j : base_field) := by
    rw [hxq]; funext j; simp [h_arg_5195, hc]
  rw [map_prod]
  exact Finset.prod_eq_zero hsS (by rw [hxs]; exact h_loc_12444 _ _)

theorem exists_map_of_coeff_mem {σ : Type} (K : IntermediateField ℚ base_field) (P : MvPolynomial σ base_field) (h : ∀ d, P.coeff d ∈ K) :
    ∃ P' : MvPolynomial σ K, map (algebraMap K base_field) P' = P := by
  classical
  refine ⟨∑ d ∈ P.support, monomial d ⟨P.coeff d, h d⟩, ?_⟩
  rw [map_sum]
  conv_rhs => rw [P.as_sum]
  exact Finset.sum_congr rfl fun d _ => by rw [map_monomial]; rfl

theorem homogeneous_of_map_2 {σ : Type} (K : IntermediateField ℚ base_field) {P : MvPolynomial σ K} {n : ℕ}
    (h : (map (algebraMap K base_field) P).IsHomogeneous n) : P.IsHomogeneous n := fun d hd =>
  h (by rwa [coeff_map, map_ne_zero_iff _ (algebraMap K base_field).injective])

theorem aeval_map_cast {σ : Type} (K : IntermediateField ℚ base_field) (P : MvPolynomial σ K) (y : σ → K) :
    aeval (fun i => (y i : base_field)) (map (algebraMap K base_field) P) = ((eval y P : K) : base_field) := by
  apply MvPolynomial.induction_on P
  · intro a; rw [map_C, aeval_C, eval_C]; rfl
  · intro p q hp hq; simp only [map_add, hp, hq] <;> rfl
  · intro p i hp; simp only [map_mul, map_X, aeval_X, eval_X, hp] <;> rfl

theorem ideal_le_annihilator_image {M κ δ : ℕ} (D : OrthogonalMatrixSplitting M κ δ) {z : number_field_coordinates M} (h : D.I ≤ eval_eq_zero_of_mapped_theta_vanishing base_field z) : D.I ≤ eval_eq_zero_of_mapped_theta_vanishing base_field (cont_diff_at_complex_linear_apply D.F z) :=
  fun P hP => by
    have := h (D.maps P hP)
    rw [eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker] at this ⊢
    rw [aeval_bind₁] at this; exact this

theorem exists_subspace_bound (polynomial_condition_of_trace : cocharacter_valuation_extension_condition) {M κ δ : ℕ} (D : OrthogonalMatrixSplitting M κ δ) (k G : ℕ) (ok : D.AffineRelationSystem k G) : ∃ U : ℝ, D.wit_100 1 U := by
  classical
  obtain ⟨t, -, ConvexEquivariantParametrization, hG⟩ := polynomial_condition_of_trace M κ δ D k G ok
  let poly : Fin (M + 1) ⊕ (Fin (M + 1) × Fin (M + 1)) → OrthogonalTripotentDecomposition M base_field := Sum.elim D.F fun p => ConvexEquivariantParametrization p.1 p.2
  let c : (Σ o, (poly o).support) → base_field := fun z => (poly z.1).coeff z.2.1
  have hcf : ∀ o d, (poly o).coeff d ∈ (translated_modular_norm.gen c).F := fun o d => by
    by_cases h : d ∈ (poly o).support
    · exact translated_modular_norm.coordinate_mem_generated_field c ⟨o, d, h⟩
    · have : (poly o).coeff d = 0 := by by_contra h'; exact h (mem_support_iff.mpr h')
      rw [this]; exact zero_mem _
  set K := translated_modular_norm.gen c with h_loc_10744
  choose F' hF' using fun j => exists_map_of_coeff_mem K.F (D.F j) (hcf (Sum.inl j))
  choose G' hG' using fun i j => exists_map_of_coeff_mem K.F (ConvexEquivariantParametrization i j) (hcf (Sum.inr (i, j)))
  have h_loc_23757 : ∀ i j, (G' i j).IsHomogeneous t := fun i j => homogeneous_of_map_2 K.F (by rw [hG' i j]; exact (hG i).2 j)
  have exi_115 : ∀ (P : OrthogonalTripotentDecomposition M K.F) (y : Fin (M + 1) → K.F),
      aeval (fun i => (y i : base_field)) (map (algebraMap K.F base_field) P) = ((eval y P : K.F) : base_field) :=
    fun P y => aeval_map_cast K.F P y
  have happ : ∀ y : Fin (M + 1) → K.F, cont_diff_at_complex_linear_apply D.F (fun i => (y i : base_field)) = fun j => ((eval y (F' j) : K.F) : base_field) :=
    fun y => by funext j; simp only [cont_diff_at_complex_linear_apply]; rw [← hF' j, exi_115]
  have local_valuation_transfer_of_variable_family : ∀ y : Fin (M + 1) → K.F, D.I ≤ eval_eq_zero_of_mapped_theta_vanishing base_field (fun i => (y i : base_field)) →
      ∀ i, ∑ j, eval y (G' i j) * eval y (F' j) = y i ^ (t + δ) := fun y hy i => by
    have hm := hy (hG i).1
    rw [eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker, map_sub, map_pow, aeval_X, map_sum] at hm
    simp only [map_mul, ← hG', ← hF', exi_115] at hm
    rw [sub_eq_zero] at hm
    apply Subtype.ext
    push_cast
    exact hm.symm
  obtain ⟨C0, analytic_geometry⟩ := logHeight_eval_ge' (K := K.F) (ι := Fin (M + 1)) (ι' := Fin (M + 1)) (M := t) (N := δ)
    (q := fun p => G' p.1 p.2) fun p => h_loc_23757 p.1 p.2
  have hd : (0 : ℝ) < Module.finrank ℚ K.F := Nat.cast_pos.mpr Module.finrank_pos
  obtain ⟨C1, integral_finset⟩ : ∃ C1 : ℝ, ∀ y : Fin (M + 1) → K.F, D.I ≤ eval_eq_zero_of_mapped_theta_vanishing base_field (fun i => (y i : base_field)) →
      C1 + δ * affineHeight_1 (fun i => (y i : base_field)) ≤ affineHeight_1 (cont_diff_at_complex_linear_apply D.F fun i => (y i : base_field)) := by
    refine ⟨C0 / Module.finrank ℚ K.F, fun y hy => ?_⟩
    have h1 := analytic_geometry F' (x := y) (local_valuation_transfer_of_variable_family y hy)
    rw [happ y, affine_height_embedding_1 K, affine_height_embedding_1 K]
    calc _ = (C0 + δ * logHeight y) / (Module.finrank ℚ K.F : ℝ) := by ring
      _ ≤ _ := by gcongr
  refine ⟨2 + |C1|, fun x hxP => ?_⟩
  rw [Matrix.one_mulVec]
  choose q hq using hxP.2.2.1
  have hx0 : x = fun i => ((algebraMap ℚ K.F (q i) : K.F) : base_field) := funext fun i => by rw [hq i, coe_algebra_map_rat]
  have h_mem_439 : ∀ n, ∃ y : Fin (M + 1) → K.F, (cont_diff_at_complex_linear_apply D.F)^[n] x = (fun i => (y i : base_field)) ∧
      D.I ≤ eval_eq_zero_of_mapped_theta_vanishing base_field (fun i => (y i : base_field)) ∧ (fun i => (y i : base_field)) ≠ 0 := by
    intro n
    induction n with
    | zero => exact ⟨_, hx0, by rw [← hx0]; exact hxP.2.1, by rw [← hx0]; exact hxP.1⟩
    | succ n ih =>
      obtain ⟨y, hy, hyI, hy0⟩ := ih
      refine ⟨fun j => eval y (F' j), ?_, ?_, ?_⟩
      · rw [Function.iterate_succ_apply', hy, happ]
      · rw [← happ y]; exact ideal_le_annihilator_image D hyI
      · rw [← happ y]; exact fun h => hy0 (D.nd _ hyI h)
  have exists_square_parameter_configuration : ∀ n, C1 + δ * affineHeight_1 ((cont_diff_at_complex_linear_apply D.F)^[n] x) ≤ affineHeight_1 ((cont_diff_at_complex_linear_apply D.F)^[n + 1] x) := fun n => by
    obtain ⟨y, hy, hyI, -⟩ := h_mem_439 n
    rw [Function.iterate_succ_apply', hy]; exact integral_finset y hyI
  obtain ⟨n, h⟩ := hxP.2.2.2.mem_of_iterate_smul_relation D.two affineHeight_1 (C := 0) fun _ => (add_zero _).ge
  have h1 := exists_square_parameter_configuration n
  rw [Function.iterate_succ_apply'] at h1
  rcases h with h | h <;> linarith [abs_nonneg C1, neg_abs_le C1]

theorem exists_uniform_lattice_bound_1 (polynomial_condition_of_trace : cocharacter_valuation_extension_condition) : theta_stabilizer_action_norm_bound := fun M κ δ D k G ok => ⟨exists_subspace_bound polynomial_condition_of_trace D k G ok, fun u hu hl => not_subspace_condition_of_bound D k G ok u hu hl⟩

end
end ValuedPolynomialAlgebra.IntermediateFieldMvPolynomial
