module
public import P.AffineRatioCover_M61271
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace w_arith.number_field_absolute_value_condition_33
open MvPolynomial w_arith.V.EffectiveForm_1 Fintype Matrix
open scoped Nat

theorem exists_retraction_of_saturated {E : Type} [Fintype E] (S : Submodule ℤ (E → ℤ))
    (hS : ∀ (n : ℕ) (c : E → ℤ), n ≠ 0 → (n : ℤ) • c ∈ S → c ∈ S) :
    ∃ ρ : (E → ℤ) →ₗ[ℤ] (E → ℤ), (∀ c, ρ c ∈ S) ∧ ∀ c ∈ S, ρ c = c := by
  have : Module.IsTorsionFree ℤ ((E → ℤ) ⧸ S) := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro r q hq
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective S q
    by_cases hr : r = 0
    · exact Or.inl hr
    right
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hq
    rw [Submodule.Quotient.mk_eq_zero]
    refine hS r.natAbs c (Int.natAbs_ne_zero.mpr hr) ?_
    rcases Int.natAbs_eq r with h | h
    · rwa [← h]
    · rw [h, neg_smul] at hq
      simpa using S.neg_mem hq
  obtain ⟨h, hh⟩ := Module.projective_lifting_property S.mkQ LinearMap.id S.mkQ_surjective
  refine ⟨LinearMap.id - h ∘ₗ S.mkQ, fun c => ?_, fun c hc => ?_⟩
  · have e := LinearMap.congr_fun hh (S.mkQ c)
    rw [← Submodule.Quotient.mk_eq_zero]
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq] at e
    simp only [LinearMap.sub_apply, LinearMap.id_coe, id_eq, LinearMap.coe_comp, Function.comp_apply,
      Submodule.Quotient.mk_sub]
    rw [← Submodule.mkQ_apply S (h _), e, Submodule.mkQ_apply, sub_self]
  · have : S.mkQ c = 0 := (Submodule.Quotient.mk_eq_zero S).2 hc
    simp [this]

def bounded_polynomial_matrix_image (D : ℕ) {σ μ ι : Type} [Fintype ι] (A : Matrix μ ι (MvPolynomial σ ℤ)) :
    Submodule ℤ (μ → MvPolynomial σ ℤ) where
  carrier := {w | ∃ (a : ℕ) (x : ι → MvPolynomial σ ℤ), A *ᵥ x = D ^ a • w}
  add_mem' := by
    rintro w₁ w₂ ⟨a₁, x₁, h₁⟩ ⟨a₂, x₂, h₂⟩
    refine ⟨a₁ + a₂, D ^ a₂ • x₁ + D ^ a₁ • x₂, ?_⟩
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, h₁, h₂, smul_add, smul_smul, smul_smul,
      ← pow_add, ← pow_add, add_comm a₂ a₁]
  zero_mem' := ⟨0, 0, by simp⟩
  smul_mem' := by
    rintro c w ⟨a, x, h⟩
    exact ⟨a, c • x, by rw [Matrix.mulVec_smul, h, smul_comm]⟩

private def polynomial_of_bounded_coefficients {σ μ : Type} (U : Finset (σ →₀ ℕ)) : (μ × U → ℤ) →ₗ[ℤ] (μ → MvPolynomial σ ℤ) where
  toFun c m := ∑ β : U, monomial (β : σ →₀ ℕ) (c (m, β))
  map_add' c d := by
    funext m
    simp [Finset.sum_add_distrib]
  map_smul' n c := by
    funext m
    simp [Finset.smul_sum, smul_monomial]

private theorem polynomial_of_coefficients_eq {σ μ : Type} (U : Finset (σ →₀ ℕ)) (y : μ → MvPolynomial σ ℤ)
    (hy : ∀ m, (y m).support ⊆ U) : polynomial_of_bounded_coefficients U (fun e => (y e.1).coeff e.2) = y := by
  funext m
  change ∑ β : U, monomial (β : σ →₀ ℕ) ((y m).coeff β) = y m
  rw [Finset.sum_coe_sort U (fun β => monomial β ((y m).coeff β))]
  conv_rhs => rw [(y m).as_sum]
  symm
  refine Finset.sum_subset (hy m) fun β _ hβ => ?_
  rw [notMem_support_iff.mp hβ, map_zero]

theorem map_int_coefficients_mul_vec {Λ : Type} [CommRing Λ] {σ μ ι : Type} [Fintype ι] (A : Matrix μ ι (MvPolynomial σ ℤ))
    (v : ι → MvPolynomial σ ℤ) : A.map (map_int_coefficients Λ) *ᵥ (map_int_coefficients Λ ∘ v) = map_int_coefficients Λ ∘ (A *ᵥ v) := by
  funext m
  exact (RingHom.map_mulVec _ _ _ _).symm

theorem map_integer_linear_combination {Λ : Type} [CommRing Λ] {σ ι E : Type} [Fintype E] (d : ℕ)
    (p : ι → MvPolynomial σ ℤ) (c : E → ℤ) (V : E → ι → MvPolynomial σ ℤ) :
    map_int_coefficients Λ ∘ (d • p - ∑ e, c e • V e) = (d : Λ) • (map_int_coefficients Λ ∘ p) - ∑ e, (c e : Λ) • (map_int_coefficients Λ ∘ V e) := by
  funext i
  simp [Finset.sum_apply, map_sum, Nat.cast_smul_eq_nsmul, Int.cast_smul_eq_zsmul]

theorem polynomial_matrix_kernel_criterion {Λ : Type} [CommRing Λ] {σ μ ι κ : Type} [Fintype μ] [Fintype ι] [Fintype κ]
    (D : ℕ) (hD0 : D ≠ 0) (hD : IsUnit (D : Λ))
    (A : Matrix μ ι (MvPolynomial σ ℤ)) (B : Matrix ι κ (MvPolynomial σ ℤ))
    (exists_det_difference_representation : ∀ v, A *ᵥ v = 0 → ∃ (a : ℕ) (z : κ → MvPolynomial σ ℤ), B *ᵥ z = D ^ a • v)
    (h_loc_13670 : ∀ (n : ℕ) (w : μ → MvPolynomial σ ℤ), n ≠ 0 → (∃ x, A *ᵥ x = n • w) →
      ∃ (a : ℕ) (x : ι → MvPolynomial σ ℤ), A *ᵥ x = D ^ a • w)
    (x : ι → MvPolynomial σ Λ) (hx : A.map (map_int_coefficients Λ) *ᵥ x = 0) :
    ∃ z, B.map (map_int_coefficients Λ) *ᵥ z = x := by
  classical
  have hK : ∀ v, A *ᵥ v = 0 → ∃ z, B.map (map_int_coefficients Λ) *ᵥ z = map_int_coefficients Λ ∘ v := by
    intro v wed_100
    obtain ⟨a, z, hz⟩ := exists_det_difference_representation v wed_100
    obtain ⟨u, hu⟩ := hD.pow a
    refine ⟨(↑u⁻¹ : Λ) • (map_int_coefficients Λ ∘ z), ?_⟩
    rw [Matrix.mulVec_smul, map_int_coefficients_mul_vec, hz]
    funext i
    simp only [Pi.smul_apply, Function.comp_apply, map_nsmul, ← Nat.cast_smul_eq_nsmul Λ, Nat.cast_pow, ← hu,
      smul_smul, Units.inv_mul, one_smul]
  set T : Finset (σ →₀ ℕ) := Finset.univ.biUnion fun i => (x i).support with hT
  let lam : ι × T → Λ := fun k => (x k.1).coeff k.2
  let exp_ad_of_small_fixed_vector : ι × T → ι → MvPolynomial σ ℤ := fun k => Pi.single k.1 (monomial (k.2 : σ →₀ ℕ) 1)
  have h_loc_238 : x = ∑ k, lam k • (map_int_coefficients Λ ∘ exp_ad_of_small_fixed_vector k) := by
    funext i
    have hsub : (x i).support ⊆ T := Finset.subset_biUnion_of_mem (fun i => (x i).support) (Finset.mem_univ i)
    rw [Finset.sum_apply, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Pi.smul_apply, Function.comp_apply, exp_ad_of_small_fixed_vector, lam, Pi.single_apply, apply_ite (map_int_coefficients Λ), map_zero,
      smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, map_int_coefficients, map_monomial, map_one,
      smul_monomial, smul_eq_mul, mul_one]
    rw [Finset.sum_coe_sort T (fun β => monomial β ((x i).coeff β))]
    conv_lhs => rw [(x i).as_sum]
    exact Finset.sum_subset hsub fun β _ hβ => by rw [notMem_support_iff.mp hβ, map_zero]
  let y : ι × T → μ → MvPolynomial σ ℤ := fun k => A *ᵥ exp_ad_of_small_fixed_vector k
  set U : Finset (σ →₀ ℕ) := Finset.univ.biUnion fun p : (ι × T) × μ => (y p.1 p.2).support with hU
  let exists_residue_unit_generator : ι × T → μ × U → ℤ := fun k e => (y k e.1).coeff e.2
  have h_loc_23892 : ∀ k, polynomial_of_bounded_coefficients U (exists_residue_unit_generator k) = y k := fun k =>
    polynomial_of_coefficients_eq U (y k) fun m => Finset.subset_biUnion_of_mem (fun p : (ι × T) × μ => (y p.1 p.2).support)
      (Finset.mem_univ (k, m))
  have hAx : ∑ k, lam k • (map_int_coefficients Λ ∘ y k) = 0 := by
    rw [← hx, h_loc_238, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mulVec_smul, map_int_coefficients_mul_vec]
  have hrel : ∀ e : μ × U, ∑ k, lam k * ((exists_residue_unit_generator k e : ℤ) : Λ) = 0 := by
    intro e
    have := congrArg (fun w => (w e.1).coeff e.2) hAx
    simpa [Finset.sum_apply, coeff_sum, exists_residue_unit_generator, map_int_coefficients, coeff_map] using this
  let S := (bounded_polynomial_matrix_image D A).comap (polynomial_of_bounded_coefficients U)
  have h_exists_135 : ∀ (n : ℕ) (c : μ × U → ℤ), n ≠ 0 → (n : ℤ) • c ∈ S → c ∈ S := by
    intro n c hn hc
    obtain ⟨a, v, wed_100⟩ := hc
    rw [map_smul, natCast_zsmul, smul_smul] at wed_100
    exact h_loc_13670 _ _ (mul_ne_zero (pow_ne_zero _ hD0) hn) ⟨v, wed_100⟩
  obtain ⟨ρ, h_mem_1920, h_arg_1133⟩ := exists_retraction_of_saturated S h_exists_135
  let u : μ × U → μ → MvPolynomial σ ℤ := fun e => polynomial_of_bounded_coefficients U (ρ fun j => if e = j then 1 else 0)
  have h_loc_99 : ∀ k, A *ᵥ exp_ad_of_small_fixed_vector k = ∑ e, exists_residue_unit_generator k e • u e := by
    intro k
    have hmem : exists_residue_unit_generator k ∈ S := ⟨0, exp_ad_of_small_fixed_vector k, by rw [pow_zero, one_smul]; exact (h_loc_23892 k).symm⟩
    have hsum : polynomial_of_bounded_coefficients U (ρ (exists_residue_unit_generator k)) = ∑ e, exists_residue_unit_generator k e • u e := by
      conv_lhs => rw [pi_eq_sum_univ (exists_residue_unit_generator k)]
      rw [map_sum, map_sum]
      simp only [map_smul, u]
    change y k = _
    rw [← hsum, h_arg_1133 _ hmem, h_loc_23892 k]
  choose a v wed_100 using fun e => h_mem_1920 fun j => if e = j then (1 : ℤ) else 0
  set directional_valuation_bounds := ∑ e, a e
  have hV : ∀ e, A *ᵥ (D ^ (directional_valuation_bounds - a e) • v e) = D ^ directional_valuation_bounds • u e := by
    intro e
    rw [Matrix.mulVec_smul, wed_100 e, smul_smul, ← pow_add,
      Nat.sub_add_cancel (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ e))]
  have hw : ∀ k, A *ᵥ (D ^ directional_valuation_bounds • exp_ad_of_small_fixed_vector k - ∑ e, exists_residue_unit_generator k e • (D ^ (directional_valuation_bounds - a e) • v e)) = 0 := by
    intro k
    have he : ∀ e, A *ᵥ (exists_residue_unit_generator k e • (D ^ (directional_valuation_bounds - a e) • v e)) = exists_residue_unit_generator k e • (D ^ directional_valuation_bounds • u e) := fun e => by
      rw [Matrix.mulVec_smul, hV]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_sum]
    simp_rw [he, h_loc_99 k, Finset.smul_sum]
    simp_rw [smul_comm (D ^ directional_valuation_bounds) (exists_residue_unit_generator k _)]
    exact sub_self _
  choose z hz using fun k => hK _ (hw k)
  have key : ∑ k, lam k • (map_int_coefficients Λ ∘ (D ^ directional_valuation_bounds • exp_ad_of_small_fixed_vector k - ∑ e, exists_residue_unit_generator k e • (D ^ (directional_valuation_bounds - a e) • v e))) =
      ((D : Λ) ^ directional_valuation_bounds) • x := by
    simp_rw [map_integer_linear_combination, smul_sub, Finset.smul_sum, smul_smul]
    rw [Finset.sum_sub_distrib, Finset.sum_comm]
    simp_rw [← Finset.sum_smul, hrel, zero_smul, Finset.sum_const_zero, sub_zero]
    conv_rhs => rw [h_loc_238, Finset.smul_sum]
    simp_rw [smul_smul, Nat.cast_pow, mul_comm]
  obtain ⟨w, hw'⟩ := hD.pow directional_valuation_bounds
  refine ⟨(↑w⁻¹ : Λ) • ∑ k, lam k • z k, ?_⟩
  rw [Matrix.mulVec_smul, Matrix.mulVec_sum]
  simp_rw [Matrix.mulVec_smul, hz]
  rw [key, ← hw', smul_smul, Units.inv_mul, one_smul]

theorem projective_point_field_condition.mono {g g' : ℕ} {σ μ ι : Type} [Fintype σ] [Fintype μ] [Fintype ι]
    {B : Matrix μ ι (MvPolynomial σ ℤ)} (h : projective_point_field_condition g B) (hg : g ≤ g') : projective_point_field_condition g' B :=
  ⟨h.1.trans hg, fun m i => ⟨(h.2 m i).1.trans hg, (h.2 m i).2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩⟩

theorem exists_common_denominator_mv_polynomial_1 {σ : Type} (p : MvPolynomial σ ℚ) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ q : MvPolynomial σ ℤ, map_int_coefficients ℚ q = n • p := by
  induction p using MvPolynomial.induction_on' with
  | monomial s r =>
    refine ⟨r.den, r.den_ne_zero, monomial s r.num, ?_⟩
    rw [map_int_coefficients, map_monomial, smul_monomial, nsmul_eq_mul, eq_intCast, mul_comm, Rat.mul_den_eq_num]
  | add p q hp hq =>
    obtain ⟨n, hn, p', hp'⟩ := hp
    obtain ⟨m, hm, q', hq'⟩ := hq
    refine ⟨n * m, mul_ne_zero hn hm, m • p' + n • q', ?_⟩
    rw [map_add, map_nsmul, map_nsmul, hp', hq', smul_add, smul_smul, smul_smul, mul_comm m n]

theorem exists_common_denominator_family {σ κ : Type} [Fintype κ] (p : κ → MvPolynomial σ ℚ) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ q : κ → MvPolynomial σ ℤ, map_int_coefficients ℚ ∘ q = n • p := by
  classical
  choose n hn q hq using fun j => exists_common_denominator_mv_polynomial_1 (p j)
  refine ⟨∏ j, n j, Finset.prod_ne_zero_iff.mpr fun j _ => hn j,
    fun j => (∏ j' ∈ Finset.univ.erase j, n j') • q j, ?_⟩
  funext j
  simp only [Function.comp_apply, Pi.smul_apply, map_nsmul, hq, smul_smul]
  rw [Finset.prod_erase_mul _ _ (Finset.mem_univ j)]

theorem field_statement_holds : polynomial_relation_condition_44 := by
  intro G G' hL hF hT g σ μ ι _ _ _ A hA
  obtain ⟨m, B, hB, hAB, hBf⟩ := hF g σ μ ι A hA
  have h1 : G g ≤ G' g := hL.le (i := 1) (by simp) (by norm_num)
  have h2 : G (G g) ≤ G' g := hL.le (i := 2) le_rfl (by norm_num)
  refine ⟨m, B, hB.mono h1, hAB, fun Λ _ _ hU x hx => ?_⟩
  refine polynomial_matrix_kernel_criterion (G' g)! (Nat.factorial_ne_zero _) hU A B ?_ ?_ x hx
  · intro v wed_100
    have hq : A.map (map_int_coefficients ℚ) *ᵥ (map_int_coefficients ℚ ∘ v) = 0 := by
      rw [map_int_coefficients_mul_vec, wed_100]
      funext i
      simp
    obtain ⟨pairing_condition_of_abs_det_le, h_loc_22856⟩ := hBf ℚ (Field.toIsField ℚ)
      (Ne.isUnit (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) _ hq
    obtain ⟨n, hn, z', hz'⟩ := exists_common_denominator_family pairing_condition_of_abs_det_le
    have hinj : Function.Injective (map_int_coefficients ℚ : MvPolynomial σ ℤ → MvPolynomial σ ℚ) :=
      MvPolynomial.map_injective _ Int.cast_injective
    have h_mem_1702 : B *ᵥ z' = n • v := by
      have h := map_int_coefficients_mul_vec (Λ := ℚ) B z'
      rw [hz', Matrix.mulVec_smul, h_loc_22856] at h
      funext i
      apply hinj
      have := congrFun h i
      simp only [Pi.smul_apply, Function.comp_apply] at this
      rw [← this, Pi.smul_apply, map_nsmul]
    obtain ⟨a, z, hz⟩ := hT (G g) σ ι (Fin m) B hB n v hn ⟨z', h_mem_1702⟩
    obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial h2
    exact ⟨a, c ^ a • z, by rw [Matrix.mulVec_smul, hz, smul_smul, hc, mul_pow, mul_comm]⟩
  · intro n w hn hex
    obtain ⟨a, y, hy⟩ := hT g σ μ ι A hA n w hn hex
    obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial h1
    exact ⟨a, c ^ a • y, by rw [Matrix.mulVec_smul, hy, smul_smul, hc, mul_pow, mul_comm]⟩

end w_arith.number_field_absolute_value_condition_33
