import P.ExistsAlgClosedValuationExtension_M98927
import P.ComapValuationLeIff_M85859
set_option maxSynthPendingDepth 3

set_option autoImplicit false

namespace ValuedFieldExtensions_6.ValuationExtension_4
open MvPolynomial IntermediateField E291425
noncomputable section
variable {k Ω K ι σ ν A : Type} [Field k] [Field Ω] [Field K] [Algebra k Ω] [Algebra k K] [Fintype ι] [Fintype σ] [Fintype ν]

def homogeneous_eval_sup_valuation_pow (y : ι → Ω) (H : σ → MvPolynomial ι k) (d : ℕ) : Prop := 0 < d ∧ (∀ s, (H s).IsHomogeneous d) ∧
  ∀ (L : Type) [Field L] [Algebra k L] (z : ι → L) (O : ValuationSubring L), Over k O → homogeneous_family_principle k y z →
    sup_coordinate_valuation O (fun s => aeval z (H s)) = sup_coordinate_valuation O z ^ d
def gram_form_eq_quadratic_of_sum {R : Type} [CommRing R] (e : ν → (A →₀ ℕ)) (c : ν → R) : MvPolynomial A R := ∑ i, monomial (e i) (c i)
def coefficient_relation (Ψ : IntermediateField k Ω) (y : ι → Ω) (m : ℕ) (C : MvPolynomial (Fin (m + 1) × ι) Ω) : Prop :=
  ∃ C₀ : MvPolynomial (Fin (m + 1) × ι) Ψ, polynomial_relation_at_tuple y m C₀ ∧ map (algebraMap Ψ Ω) C₀ = C

theorem base_change_of_compatible_maps {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (e : ν → (A →₀ ℕ)) (c : ν → R) :
    map f (gram_form_eq_quadratic_of_sum e c) = gram_form_eq_quadratic_of_sum e (f ∘ c) := by simp [gram_form_eq_quadratic_of_sum]
theorem coeff_supported_on_range {R : Type} [CommRing R] {e : ν → (A →₀ ℕ)} (he : e.Injective) (c : ν → R) :
    (∀ i, (gram_form_eq_quadratic_of_sum e c).coeff (e i) = c i) ∧ ∀ α, α ∉ Set.range e → (gram_form_eq_quadratic_of_sum e c).coeff α = 0 := by
  classical
  refine ⟨fun i => ?_, fun α hα => ?_⟩
  · simp only [gram_form_eq_quadratic_of_sum, coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [he.ne hj]
    · simp
  · simp only [gram_form_eq_quadratic_of_sum, coeff_sum, coeff_monomial]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [ite_eq_right_iff]
    exact fun h => absurd ⟨j, h⟩ hα
theorem polynomial_eq_sum_support_monomials {R : Type} [CommRing R] (P : MvPolynomial A R) (s : Finset (A →₀ ℕ)) (h : P.support ⊆ s) :
    gram_form_eq_quadratic_of_sum (fun α : s => (α : A →₀ ℕ)) (fun α => P.coeff α) = P := by
  classical
  rw [gram_form_eq_quadratic_of_sum, Finset.sum_coe_sort s (fun α => monomial α (P.coeff α))]
  conv_rhs => rw [P.as_sum]
  refine (Finset.sum_subset h fun α _ hα => ?_).symm
  rw [MvPolynomial.notMem_support_iff.mp hα, monomial_zero]
theorem valuation_polynomial_eq_sup_coeff (O : ValuationSubring Ω) {e : ν → (A →₀ ℕ)} (he : e.Injective) (c : ν → Ω) :
    isi_100 O (gram_form_eq_quadratic_of_sum e c) = sup_coordinate_valuation O c := by
  obtain ⟨h1, h0⟩ := coeff_supported_on_range he c
  apply le_antisymm
  · refine Finset.sup_le fun α hα => ?_
    by_cases hr : α ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hr
      rw [h1 i]
      exact Finset.le_sup (f := fun i => O.valuation (c i)) (Finset.mem_univ i)
    · exact absurd (h0 α hr) (MvPolynomial.mem_support_iff.mp hα)
  · refine Finset.sup_le fun i _ => ?_
    by_cases hc : c i = 0
    · simp [hc]
    · have hi : e i ∈ (gram_form_eq_quadratic_of_sum e c).support := by
        rw [MvPolynomial.mem_support_iff, h1 i]
        exact hc
      have := Finset.le_sup (f := fun α => O.valuation ((gram_form_eq_quadratic_of_sum e c).coeff α)) hi
      rw [h1 i] at this
      exact this
theorem aeval_eq_zero_iff_coefficients {τ : Type} (x : τ → Ω) (f : ι → MvPolynomial τ k) (P : MvPolynomial (A × ι) (MvPolynomial τ k)) :
    padic_matrix_polynomial_condition (fun i => aeval x (f i)) (map (aeval x : MvPolynomial τ k →ₐ[k] Ω).toRingHom P) ↔
      ∀ β, aeval x ((aeval (ad_kernel_stable f) P).coeff β) = 0 := by
  have hf : (fun i => aeval x (f i)) = (aeval x : MvPolynomial τ k →ₐ[k] Ω).toRingHom ∘ f := rfl
  rw [padic_matrix_polynomial_condition, hf, ← map_aeval_coordinates]
  constructor
  · intro h β
    simpa [coeff_map] using congrArg (fun Q => Q.coeff β) h
  · intro h
    ext β
    simpa [coeff_map] using h β

section prime_degree_bounds_map_cast_int_matrix
variable (Ψ : IntermediateField k Ω) {y : ι → Ω} {H : σ → MvPolynomial ι k} {d m : ℕ}
theorem homogeneous_family_aeval (hH : ∀ s, (H s).IsHomogeneous d) {z : ι → Ω} (h : homogeneous_family_principle Ψ y z) :
    homogeneous_family_principle Ψ (fun s => aeval y (H s)) fun s => aeval z (H s) := by
  intro m P hP h0
  have hcomp : ∀ w : ι → Ω, aeval w (bind₁ (fun s => map (algebraMap k Ψ) (H s)) P) =
      aeval (fun s => aeval w (H s)) P := by
    intro w
    rw [aeval_bind₁]
    exact congrArg (fun x => aeval x P) (funext fun s => aeval_map_algebraMap Ψ w (H s))
  rw [← hcomp] at h0 ⊢
  exact h (d * m) _ (hP.aeval _ fun s => (hH s).map _) h0
theorem homogeneous_relations_restrict_scalars {z : ι → Ω} (h : homogeneous_family_principle Ψ y z) : homogeneous_family_principle k y z := by
  intro n P hP hy
  have hz := h n (map (algebraMap k Ψ) P) (hP.map _) (by rw [aeval_map_algebraMap]; exact hy)
  rwa [aeval_map_algebraMap] at hz
theorem aeval_homogeneous_mul {R S τ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {P : MvPolynomial τ R} {n : ℕ} (hP : P.IsHomogeneous n) (c : S) (x : τ → S) :
    aeval (fun i => c * x i) P = c ^ n * aeval x P := by
  classical
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  simp only [map_sum, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ i ∈ α.support, α i = n := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hP (mem_support_iff.mp hα)
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation]
  ring

theorem homogeneous_relations_scaled_map {τ L : Type} [Field L] (F : Type) [Field F] [Algebra F Ω] [Algebra F L] [Algebra Ω L]
    [IsScalarTower F Ω L] (w : τ → Ω) (T : L) : homogeneous_family_principle F w fun i => T * algebraMap Ω L (w i) := by
  intro n P hP h0
  rw [aeval_homogeneous_mul hP, show (fun i => algebraMap Ω L (w i)) = algebraMap Ω L ∘ w from rfl,
    aeval_algebraMap_apply, h0, map_zero, mul_zero]

theorem exists_homogeneous_family_preimage [IsAlgClosed Ω] (hH : homogeneous_eval_sup_valuation_pow y H d) {z' : σ → Ω} (h : homogeneous_family_principle Ψ (fun s => aeval y (H s)) z') :
    ∃ z, homogeneous_family_principle Ψ y z ∧ z' = fun s => aeval z (H s) := by
  obtain ⟨L, _, _, _, _, _, t, ht⟩ := exists_extrema_of_bounded_zpow k Ω
  have : IsScalarTower Ψ Ω L := inferInstance
  have : IsScalarTower k Ψ L := inferInstance
  have hT : Transcendental Ω (t 0 ^ d) := (ht.transcendental 0).pow hH.1
  set w : ι → L := fun i => t 0 * algebraMap Ω L (y i) with h_arg_482
  have hw : (fun s => aeval w (H s)) = fun s => t 0 ^ d * algebraMap Ω L (aeval y (H s)) := by
    funext s
    rw [h_arg_482, aeval_homogeneous_mul (hH.2.1 s),
      show (fun i => algebraMap Ω L (y i)) = algebraMap Ω L ∘ y from rfl, aeval_algebraMap_apply]
  have local_valuation_transfer_of_variable_family : eval_eq_zero_of_mapped_theta_vanishing Ψ (fun s => aeval w (H s)) ≤ eval_eq_zero_of_mapped_theta_vanishing Ψ z' := by
    rw [hw]
    exact (homogeneous_relations_iff_generic_scaling hT (fun s => aeval y (H s)) z').1 h
  obtain ⟨O, hO, hx, ξ, hc, hxs, -⟩ := exists_alg_closed_valuation_extension local_valuation_transfer_of_variable_family
  have h_loc_852 : Over k O := fun c => by
    rw [IsScalarTower.algebraMap_apply k Ψ L]
    exact hO _
  have hb := hH.2.2 L w O h_loc_852 (homogeneous_relations_scaled_map k y (t 0))
  have h_loc_8144 : ∀ i, w i ∈ O := by
    have h1 : sup_coordinate_valuation O (fun s => aeval w (H s)) ≤ 1 :=
      Finset.sup_le fun s _ => (O.valuation_le_one_iff _).2 (hx s)
    rw [hb, pow_le_one_iff hH.1.ne'] at h1
    exact fun i => (O.valuation_le_one_iff _).1 ((Finset.le_sup (f := fun i => O.valuation (w i))
      (Finset.mem_univ i)).trans h1)
  refine ⟨fun i => ξ ⟨w i, h_loc_8144 i⟩, homogeneous_family_trans (homogeneous_relations_scaled_map Ψ y (t 0)) fun n P _ hP => ?_, funext fun s => ?_⟩
  · obtain ⟨h0, e⟩ := residue_polynomial_evaluation hO ξ hc h_loc_8144 P
    rw [← e, show (⟨aeval w P, h0⟩ : O) = 0 from Subtype.ext hP, map_zero]
  · obtain ⟨h0, e⟩ := residue_polynomial_evaluation hO ξ hc h_loc_8144 (MvPolynomial.map (algebraMap k Ψ) (H s))
    rw [← hxs s, ← aeval_map_algebraMap Ψ (fun i => ξ ⟨w i, h_loc_8144 i⟩) (H s), ← e]
    exact congrArg ξ (Subtype.ext (aeval_map_algebraMap Ψ w (H s)).symm)
theorem aeval_smul_of_homogeneous_8 {P : MvPolynomial ι k} (hP : P.IsHomogeneous d) (c : Ω) (z : ι → Ω) :
    aeval (c • z) P = c ^ d * aeval z P := by
  simp only [aeval_def, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ i, m i = d := by
    have := hP (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation]
  ring

theorem countable_closure_of_frame (hH : ∀ s, (H s).IsHomogeneous d) (hy : y ≠ 0) :
    exists_intermediate_field_with_indep_generators (fun s => aeval y (H s)) ⊆ exists_countable_algebraic_closure Ψ (exists_intermediate_field_with_indep_generators y) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
  simp only [Pi.zero_apply] at hj
  have hz : ∀ i, y i / y j ∈ exists_countable_algebraic_closure Ψ (exists_intermediate_field_with_indep_generators y) := fun i =>
    mem_algebraic_closure_iff_3.mpr (isAlgebraic_algebraMap (⟨y i / y j, subset_adjoin _ _ ⟨i, j, rfl⟩⟩ : adjoin Ψ (exists_intermediate_field_with_indep_generators y)))
  have com_102 : ∀ s, aeval y (H s) = y j ^ d * aeval (fun i => y i / y j) (H s) := by
    intro s
    have hyz : y = y j • fun i => y i / y j := by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
    rw [← aeval_smul_of_homogeneous_8 (hH s), ← hyz]
  have hmem : ∀ s, aeval (fun i => y i / y j) (H s) ∈ exists_countable_algebraic_closure Ψ (exists_intermediate_field_with_indep_generators y) := by
    intro s
    have : aeval (fun i => y i / y j) (H s) ∈ Algebra.adjoin k (Set.range fun i => y i / y j) := by
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨H s, rfl⟩
    exact Algebra.adjoin_le (S := ((exists_countable_algebraic_closure Ψ (exists_intermediate_field_with_indep_generators y)).restrictScalars k).toSubalgebra)
      (by rintro _ ⟨i, rfl⟩; exact hz i) this
  rintro _ ⟨s, t, rfl⟩
  show aeval y (H s) / aeval y (H t) ∈ _
  rw [com_102 s, com_102 t, mul_div_mul_left _ _ (pow_ne_zero _ hj)]
  exact div_mem (hmem s) (hmem t)

theorem countable_closure_of_polynomial_frame (hH : homogeneous_eval_sup_valuation_pow y H d) (h0 : (fun s => aeval y (H s)) ≠ 0) :
    exists_intermediate_field_with_indep_generators y ⊆ exists_countable_algebraic_closure Ψ (exists_intermediate_field_with_indep_generators fun s => aeval y (H s)) := by
  obtain ⟨s₀, hs₀⟩ := Function.ne_iff.mp h0
  simp only [Pi.zero_apply] at hs₀
  have hint : ∀ i, y i ^ d / aeval y (H s₀) ∈ exists_countable_algebraic_closure Ψ (exists_intermediate_field_with_indep_generators fun s => aeval y (H s)) := by
    intro i
    have hI : IsIntegral (adjoin Ψ (exists_intermediate_field_with_indep_generators fun s => aeval y (H s))).toSubalgebra (y i ^ d / aeval y (H s₀)) := by
      rw [D.is_integral_iff_polynomial_expansion]
      intro O hO
      have hk : Over k O := fun c =>
        hO _ (IntermediateField.algebraMap_mem _ (⟨algebraMap k Ω c, Ψ.algebraMap_mem c⟩ : Ψ))
      have wed_100 := hH.2.2 Ω y O hk fun _ _ _ h => h
      have hpos : 0 < O.valuation (aeval y (H s₀)) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hs₀)
      have hle : sup_coordinate_valuation O (fun s => aeval y (H s)) ≤ O.valuation (aeval y (H s₀)) := by
        refine Finset.sup_le fun t _ => ?_
        have h1 : aeval y (H t) / aeval y (H s₀) ∈ O := hO _ (subset_adjoin _ _ ⟨t, s₀, rfl⟩)
        have h2 := (O.valuation_le_one_iff _).mpr h1
        rwa [map_div₀, div_le_one₀ hpos] at h2
      have hi : O.valuation (y i) ^ d ≤ sup_coordinate_valuation O y ^ d :=
        pow_le_pow_left' (Finset.le_sup (f := fun i => O.valuation (y i)) (Finset.mem_univ i)) d
      refine (O.valuation_le_one_iff _).mp ?_
      rw [map_div₀, map_pow, div_le_one₀ hpos]
      exact hi.trans (wed_100 ▸ hle)
    exact mem_algebraic_closure_iff_3.mpr hI.isAlgebraic
  rintro _ ⟨i, j, rfl⟩
  by_cases hj : y j = 0
  · rw [hj, div_zero]
    exact zero_mem _
  have ten_101 : (y i / y j) ^ d ∈ exists_countable_algebraic_closure Ψ (exists_intermediate_field_with_indep_generators fun s => aeval y (H s)) := by
    have : (y i / y j) ^ d = (y i ^ d / aeval y (H s₀)) / (y j ^ d / aeval y (H s₀)) := by
      field_simp
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hj)]
    rw [this]
    exact div_mem (hint i) (hint j)
  exact mem_algebraic_closure_iff_3.mpr ((mem_algebraic_closure_iff_3.mp ten_101).of_pow hH.1)

theorem height_eq_ratio_height (hH : homogeneous_eval_sup_valuation_pow y H d) (hy : y ≠ 0) :
    (fun s => aeval y (H s)) ≠ 0 ∧ trdeg_of_independent_coordinate_polynomials Ψ (exists_intermediate_field_with_indep_generators fun s => aeval y (H s)) = trdeg_of_independent_coordinate_polynomials Ψ (exists_intermediate_field_with_indep_generators y) := by
  have h0 : (fun s => aeval y (H s)) ≠ 0 := by
    intro h
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
    have wed_100 := hH.2.2 Ω y ⊤ (fun c => ValuationSubring.mem_top _) fun _ _ _ h => h
    rw [h] at wed_100
    have house_zero_2 : sup_coordinate_valuation ⊤ (0 : σ → Ω) ≤ 0 := Finset.sup_le fun _ _ => by simp
    have hpos : 0 < sup_coordinate_valuation ⊤ y := lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hj))
      (Finset.le_sup (f := fun i => (⊤ : ValuationSubring Ω).valuation (y i)) (Finset.mem_univ j))
    exact pow_ne_zero d hpos.ne' (le_antisymm (wed_100 ▸ house_zero_2) zero_le)
  exact ⟨h0, le_antisymm (valuation_bound_mono_of_closure (countable_closure_of_frame Ψ hH.2.1 hy))
    (valuation_bound_mono_of_closure (countable_closure_of_polynomial_frame Ψ hH h0))⟩
theorem valuation_nested_eval_le [IsAlgClosed Ω] (hH : homogeneous_eval_sup_valuation_pow y H d) {R : MvPolynomial (Fin (m + 1) × σ) Ψ}
    (hR : polynomial_relation_at_tuple (fun s => aeval y (H s)) m R) (O : ValuationSubring Ω) (hO : Over k O) (u : Fin (m + 1) × σ → Ω)
    (hu : ∀ a, u a ∈ O) : O.valuation (aeval u R) < isi_100 O (map (algebraMap Ψ Ω) R) ↔
      ∃ z : ι → Ω, sup_coordinate_valuation O z = 1 ∧ homogeneous_family_principle Ψ y z ∧ ∀ a, O.valuation (∑ s, u (a, s) * aeval z (H s)) < 1 := by
  rw [valuation_test_iff_exists_normalized_point O hR u hu]
  constructor
  · rintro ⟨z', h_arg_9355, hz', hu'⟩
    obtain ⟨z, hz, rfl⟩ := exists_homogeneous_family_preimage Ψ hH hz'
    refine ⟨z, ?_, hz, hu'⟩
    have h := hH.2.2 Ω z O hO (homogeneous_relations_restrict_scalars Ψ hz)
    rw [h_arg_9355] at h
    exact (pow_eq_one_iff_of_nonneg zero_le hH.1.ne').1 h.symm
  · rintro ⟨z, coordinate_height_bound_one, hz, hu'⟩
    refine ⟨fun s => aeval z (H s), ?_, homogeneous_family_aeval Ψ hH.2.1 hz, hu'⟩
    rw [hH.2.2 Ω z O hO (homogeneous_relations_restrict_scalars Ψ hz), coordinate_height_bound_one, one_pow]
theorem aeval_mem_valuation_subring {τ : Type} {O : ValuationSubring Ω} (hO : Over k O) {u : τ → Ω} (hu : ∀ i, u i ∈ O)
    (Q : MvPolynomial τ k) : aeval u Q ∈ O := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using hO a
  | add p q hp hq => simpa using O.add_mem _ _ hp hq
  | mul_X p i hp => simpa using O.mul_mem _ _ hp (hu i)

theorem top_valuation_lt_gauss_iff_zero {τ : Type} {P : MvPolynomial τ Ω} (hP : P ≠ 0) (a : Ω) :
    (⊤ : ValuationSubring Ω).valuation a < isi_100 ⊤ P ↔ a = 0 := by
  have h1 : ∀ b : Ω, b ≠ 0 → (⊤ : ValuationSubring Ω).valuation b = 1 := fun b hb =>
    (ValuationSubring.valuation_eq_one_iff _ ⟨b, ValuationSubring.mem_top b⟩).mp
      (isUnit_iff_exists_inv.mpr ⟨⟨b⁻¹, ValuationSubring.mem_top _⟩, Subtype.ext (mul_inv_cancel₀ hb)⟩)
  have hn : isi_100 ⊤ P = 1 := by
    unfold isi_100
    rw [Finset.sup_congr rfl (fun α hα => h1 _ (mem_support_iff.mp hα))]
    exact Finset.sup_const (support_nonempty.mpr hP) 1
  rw [hn]
  constructor
  · intro h
    by_contra hb
    rw [h1 a hb] at h
    exact lt_irrefl _ h
  · rintro rfl
    simp

theorem power_series_map_of_derivations [IsAlgClosed Ω] {C : MvPolynomial ι Ψ} {R : MvPolynomial σ Ψ} {δ ρ e : ℕ} (hC : Irreducible C) (hR : R ≠ 0)
    (hδ : C.IsHomogeneous δ) (hρ : R.IsHomogeneous ρ) (θ : σ → MvPolynomial ι k) (hθ : ∀ s, (θ s).IsHomogeneous e)
    (h : ∀ O : ValuationSubring Ω, Over k O → ∀ u : ι → Ω, (∀ i, u i ∈ O) →
      (O.valuation (aeval (fun s => aeval u (θ s)) R) < isi_100 O (map (algebraMap Ψ Ω) R) ↔
        O.valuation (aeval u C) < isi_100 O (map (algebraMap Ψ Ω) C))) :
    ∃ (t : Ψ) (μ : ℕ), t ≠ 0 ∧ 0 < μ ∧ e * ρ = δ * μ ∧ ∀ O : ValuationSubring Ω, Over k O →
      isi_100 O (map (algebraMap Ψ Ω) R) = O.valuation (t : Ω) * isi_100 O (map (algebraMap Ψ Ω) C) ^ μ := by
  set P : MvPolynomial ι Ψ := aeval (fun s => map (algebraMap k Ψ) (θ s)) R with h_loc_20177
  have exi_115 : ∀ u : ι → Ω, aeval u P = aeval (fun s => aeval u (θ s)) R := by
    intro u
    rw [h_loc_20177, ← AlgHom.comp_apply, comp_aeval]
    exact congrArg (fun f => aeval f R) (funext fun s => by simp [aeval_map_algebraMap])
  have hinj : Function.Injective (map (σ := ι) (algebraMap Ψ Ω)) := map_injective _ (algebraMap Ψ Ω).injective
  have hlo_118 : map (algebraMap Ψ Ω) R ≠ 0 := fun h0 =>
    hR (map_injective _ (algebraMap Ψ Ω).injective (h0.trans (map_zero _).symm))
  have analytic_geometry : C ≠ 0 := hC.ne_zero
  have h_ne_zero_802 : map (algebraMap Ψ Ω) C ≠ 0 := fun h0 => analytic_geometry (hinj (h0.trans (map_zero _).symm))
  have hz : ∀ u : ι → Ω, aeval u P = 0 ↔ aeval u C = 0 := by
    intro u
    have := h ⊤ (fun c => ValuationSubring.mem_top _) u (fun i => ValuationSubring.mem_top _)
    rwa [top_valuation_lt_gauss_iff_zero hlo_118, top_valuation_lt_gauss_iff_zero h_ne_zero_802, ← exi_115] at this
  obtain ⟨t, μ, ht, hμ, h_loc_11712⟩ := eq_smul_pow_of_same_zero_locus (L := Ω) hC hz
  refine ⟨t, μ, ht, hμ, ?_, ?_⟩
  · have h1 : P.IsHomogeneous (e * ρ) := hρ.aeval _ (fun s => (hθ s).map _)
    have h2 : P.IsHomogeneous (δ * μ) := by
      rw [h_loc_11712, smul_eq_C_mul]
      simpa using (hδ.pow μ).C_mul t
    have hP0 : P ≠ 0 := by
      rw [h_loc_11712]
      exact smul_ne_zero ht (pow_ne_zero _ analytic_geometry)
    exact h1.inj_right h2 hP0
  · intro O hO
    obtain ⟨u, hu, hu'⟩ := exists_eval_attaining_gauss_norm O (map (algebraMap Ψ Ω) C)
    rw [eval_map, ← aeval_def] at hu'
    have hle := valuation_eval_le_coefficient_bound O (map (algebraMap Ψ Ω) R) (fun s => aeval_mem_valuation_subring hO hu (θ s))
    rw [eval_map, ← aeval_def] at hle
    have has_independent_restrictions := not_lt.mp (mt (h O hO u hu).mp (by rw [hu']; exact lt_irrefl _))
    rw [le_antisymm has_independent_restrictions hle, ← exi_115, h_loc_11712, ← hu']
    simp [Algebra.smul_def]

theorem monomial_extension_valuation_condition [DecidableEq ι] (hH : homogeneous_eval_sup_valuation_pow y H d) : homogeneous_eval_sup_valuation_pow y (Sum.elim (fun f : Fin d → ι => ∏ j, X (f j)) H) d := by
  obtain ⟨hd, hhom, wed_100⟩ := hH
  refine ⟨hd, ?_, ?_⟩
  · rintro (f | s)
    · simpa using IsHomogeneous.prod Finset.univ (fun j => (X (f j) : MvPolynomial ι k)) (fun _ => 1)
        fun j _ => isHomogeneous_X k (f j)
    · exact hhom s
  · intro L _ _ z O hO hz
    have h := wed_100 L z O hO hz
    apply le_antisymm
    · apply Finset.sup_le
      rintro (f | s) -
      · simp only [Sum.elim_inl, map_prod, aeval_X]
        calc ∏ j, O.valuation (z (f j)) ≤ sup_coordinate_valuation O z ^ (Finset.univ : Finset (Fin d)).card :=
              Finset.prod_le_pow_card _ _ _ fun j _ =>
                Finset.le_sup (f := fun i => O.valuation (z i)) (Finset.mem_univ (f j))
          _ = sup_coordinate_valuation O z ^ d := by simp
      · rw [← h]
        exact Finset.le_sup (f := fun s => O.valuation (aeval z (H s))) (Finset.mem_univ s)
    · rw [← h]
      apply Finset.sup_le
      intro s _
      exact Finset.le_sup (f := fun t => O.valuation (aeval z (Sum.elim (fun f : Fin d → ι => ∏ j, X (f j)) H t)))
        (Finset.mem_univ (Sum.inr s))
theorem sum_products_eq_pow_sum {R : Type} [CommSemiring R] (d : ℕ) (u z : ι → R) :
    ∑ f : Fin d → ι, (∏ j, u (f j)) * ∏ j, z (f j) = (∑ i, u i * z i) ^ d := by
  rw [← Fin.prod_const d, Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

theorem coefficient_relation_substitution [CharZero k] [IsAlgClosed Ω] (hH : homogeneous_eval_sup_valuation_pow y H d) (hm : trdeg_of_independent_coordinate_polynomials Ψ (exists_intermediate_field_with_indep_generators y) = m) {C : MvPolynomial (Fin (m + 1) × ι) Ω}
    {C' : MvPolynomial (Fin (m + 1) × σ) Ω} (hC : coefficient_relation Ψ y m C) (hC' : coefficient_relation Ψ (fun s => aeval y (H s)) m C')
    (hδ : C'.totalDegree = C.totalDegree) : ∃ (α : ℕ) (g : Ω), 0 < α ∧ g ∈ Ψ ∧ g ≠ 0 ∧
      ∀ O : ValuationSubring Ω, Over k O → isi_100 O C' ^ α = isi_100 O C ^ (α * d) * O.valuation g := by
  obtain ⟨C₀, hC₀, rfl⟩ := hC
  obtain ⟨h_arg_13824, h_arg_6391, rfl⟩ := hC'
  have : CharZero Ψ := charZero_of_injective_algebraMap (algebraMap k Ψ).injective
  have : Infinite Ψ := Infinite.of_injective (Nat.cast : ℕ → Ψ) Nat.cast_injective
  classical
  have hB := monomial_extension_valuation_condition hH
  obtain ⟨hy', trace_bound_of_entry_bounds⟩ := height_eq_ratio_height Ψ hB (ne_zero_of_polynomial_condition hC₀)
  obtain ⟨R, hR, -⟩ := ValuationExtension_4.exists_frame_height_bound (Ψ := Ψ) hy' (trace_bound_of_entry_bounds.trans hm)
  obtain ⟨δ, prime_bound_le, h_le_7604⟩ := exists_pos_homogeneous_degree hC₀
  obtain ⟨δ', -, h_loc_7669⟩ := exists_pos_homogeneous_degree h_arg_6391
  obtain ⟨ρ, -, hρ⟩ := exists_pos_homogeneous_degree hR
  have hlo_118 : R ≠ 0 := hR.1.ne_zero
  obtain ⟨t₁, μ₁, ht₁, -, hμ₁, h₁⟩ := power_series_map_of_derivations Ψ (e := d) hC₀.1 hlo_118 h_le_7604 hρ
    (fun p : Fin (m + 1) × ((Fin d → ι) ⊕ σ) =>
      Sum.elim (fun f : Fin d → ι => ∏ j, (X (p.1, f j) : MvPolynomial (Fin (m + 1) × ι) k)) (fun _ => 0) p.2)
    (by
      rintro ⟨a, f | s⟩
      · simpa using IsHomogeneous.prod Finset.univ (fun j => (X (a, f j) : MvPolynomial (Fin (m + 1) × ι) k))
          (fun _ => 1) fun j _ => isHomogeneous_X k (a, f j)
      · exact isHomogeneous_zero _ _ _)
    (by
      intro O hO u hu
      rw [valuation_nested_eval_le Ψ hB hR O hO _ ?_, valuation_test_iff_exists_normalized_point O hC₀ u hu]
      · refine exists_congr fun z => and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun a => ?_
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, map_prod, aeval_X, map_zero, zero_mul,
          Finset.sum_const_zero, add_zero]
        rw [sum_products_eq_pow_sum d (fun i => u (a, i)) z, map_pow, pow_lt_one_iff hH.1.ne']
      · rintro ⟨a, f | s⟩
        · simpa [map_prod] using prod_mem fun j _ => hu (a, f j)
        · simp)
  obtain ⟨t₂, μ₂, ht₂, h_arg_7938, hμ₂, h₂⟩ := power_series_map_of_derivations Ψ (e := 1) h_arg_6391.1 hlo_118 h_loc_7669 hρ
    (fun p : Fin (m + 1) × ((Fin d → ι) ⊕ σ) =>
      Sum.elim (fun _ => 0) (fun s => (X (p.1, s) : MvPolynomial (Fin (m + 1) × σ) k)) p.2)
    (by
      rintro ⟨a, f | s⟩
      · exact isHomogeneous_zero _ _ _
      · exact isHomogeneous_X k (a, s))
    (by
      intro O hO u hu
      rw [valuation_nested_eval_le Ψ hB hR O hO _ ?_, valuation_nested_eval_le Ψ hH h_arg_6391 O hO u hu]
      · refine exists_congr fun z => and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun a => ?_
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, aeval_X, map_zero, zero_mul,
          Finset.sum_const_zero, zero_add]
      · rintro ⟨a, f | s⟩
        · simp
        · simpa using hu (a, s))
  have eva_108 : ∀ {τ : Type} [Fintype τ] {P : MvPolynomial τ Ψ}, P ≠ 0 → map (algebraMap Ψ Ω) P ≠ 0 :=
    fun hP h => hP (map_injective _ (algebraMap Ψ Ω).injective (by simpa using h))
  have h_loc_4262 : δ' = δ := by
    rw [← (h_loc_7669.map (algebraMap Ψ Ω)).totalDegree (eva_108 h_arg_6391.1.ne_zero), hδ,
      (h_le_7604.map (algebraMap Ψ Ω)).totalDegree (eva_108 hC₀.1.ne_zero)]
  subst h_loc_4262
  have hμ : μ₁ = d * μ₂ := by
    rw [one_mul] at hμ₂
    apply Nat.eq_of_mul_eq_mul_left prime_bound_le
    rw [← hμ₁, hμ₂]
    ring
  refine ⟨μ₂, ((t₁ / t₂ : Ψ) : Ω), h_arg_7938, SetLike.coe_mem _, by simp [ht₁, ht₂], fun O hO => ?_⟩
  have e := (h₁ O hO).symm.trans (h₂ O hO)
  have wed_100 : O.valuation (t₂ : Ω) ≠ 0 := by simp [ht₂]
  rw [IntermediateField.coe_div, map_div₀, ← mul_div_assoc, eq_div_iff wed_100, mul_comm _ (O.valuation _), ← e, hμ, mul_comm d μ₂]
  exact mul_comm _ _

variable {Ψ} {C : MvPolynomial (Fin (m + 1) × ι) Ω}
theorem coefficient_relation.map (h : coefficient_relation Ψ y m C) (φ : Ω ≃ₐ[k] Ω) (hφ : ∀ a, φ a ∈ Ψ ↔ a ∈ Ψ) :
    coefficient_relation Ψ (φ ∘ y) m (MvPolynomial.map (φ : Ω →+* Ω) C) := by
  obtain ⟨C₀, hC₀, rfl⟩ := h
  let e : Ψ ≃+* Ψ :=
    { toFun := fun a => ⟨φ a, (hφ a).2 a.2⟩
      invFun := fun a => ⟨φ.symm a, (hφ (φ.symm a)).1 (by simp)⟩
      left_inv := fun a => Subtype.ext (by simp)
      right_inv := fun a => Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp) }
  refine ⟨MvPolynomial.map e.toRingHom C₀, polynomial_condition_map_embedding e (φ : Ω →+* Ω) (fun a => rfl) hC₀, ?_⟩
  rw [MvPolynomial.map_map, MvPolynomial.map_map]
  congr 1
variable [Infinite k]
theorem divides_of_padic_vanishing (hy : y ≠ 0) (hm : trdeg_of_independent_coordinate_polynomials Ψ (exists_intermediate_field_with_indep_generators y) = m) : ∃ C α, coefficient_relation Ψ y m C ∧ C.coeff α = 1 ∧
    ∀ P : MvPolynomial (Fin (m + 1) × ι) Ω, (∀ β, P.coeff β ∈ Ψ) → padic_matrix_polynomial_condition y P → C ∣ P := by
  have : Infinite Ψ := Infinite.of_injective (algebraMap k Ψ) (algebraMap k Ψ).injective
  obtain ⟨C₀, hC₀, hdvd⟩ := ValuedFieldExtensions_6.ValuationExtension_4.exists_frame_height_bound (Ψ := Ψ) hy hm
  have eva_108 : C₀ ≠ 0 := hC₀.1.ne_zero
  obtain ⟨α, hα⟩ := MvPolynomial.ne_zero_iff.mp eva_108
  refine ⟨map (algebraMap Ψ Ω) ((C₀.coeff α)⁻¹ • C₀), α, ⟨_, polynomial_condition_smul hC₀ (inv_ne_zero hα), rfl⟩, ?_, ?_⟩
  · rw [coeff_map, coeff_smul, smul_eq_mul, inv_mul_cancel₀ hα, map_one]
  · intro P hP wed_100
    obtain ⟨P₀, rfl⟩ := exists_common_number_field Ψ hP
    refine map_dvd _ ?_
    have h1 : C₀ ∣ P₀ := (hdvd P₀).mp wed_100
    refine dvd_trans ⟨C (C₀.coeff α), ?_⟩ h1
    rw [smul_eq_C_mul, mul_comm, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hα, C_1, one_mul]
theorem exists_relation_of_exact_height (hy : y ≠ 0) (hC : Irreducible C) (hc : ∀ α, C.coeff α ∈ Ψ) (wed_100 : padic_matrix_polynomial_condition y C)
    (hm : (m : Cardinal) ≤ trdeg_of_independent_coordinate_polynomials Ψ (exists_intermediate_field_with_indep_generators y)) : coefficient_relation Ψ y m C ∧ trdeg_of_independent_coordinate_polynomials Ψ (exists_intermediate_field_with_indep_generators y) = m := by
  have : Infinite Ψ := Infinite.of_injective (algebraMap k Ψ) (algebraMap k Ψ).injective
  obtain ⟨C₀, rfl⟩ := exists_common_number_field Ψ hc
  obtain ⟨h₁, h₂⟩ := frame_valuation_bound_eq hy (irreducible_of_map_irreducible _ hC) wed_100 hm
  exact ⟨⟨C₀, h₁, rfl⟩, h₂⟩
theorem coefficient_relation.normalized_polynomial_eq_iff {y' : ι → Ω} {C' : MvPolynomial (Fin (m + 1) × ι) Ω} (h : coefficient_relation Ψ y m C) (h' : coefficient_relation Ψ y' m C') {α}
    (h1 : C.coeff α = 1) (h_loc_21736 : C'.coeff α = 1) : C' = C ↔ homogeneous_family_principle Ψ y y' ∧ homogeneous_family_principle Ψ y' y := by
  obtain ⟨C₀, hC₀, rfl⟩ := h
  obtain ⟨C₀', h_le_6637, rfl⟩ := h'
  have : Infinite Ψ := Infinite.of_injective (algebraMap k Ψ) (algebraMap k Ψ).injective
  have hinj : Function.Injective (MvPolynomial.map (σ := Fin (m + 1) × ι) (algebraMap Ψ Ω)) :=
    MvPolynomial.map_injective _ (algebraMap Ψ Ω).injective
  rw [← proportional_iff_mutual_homogeneous_relations hC₀ h_le_6637, hinj.eq_iff]
  refine ⟨fun e => ⟨1, by rw [e, one_smul]⟩, fun ⟨c, hc⟩ => ?_⟩
  rw [coeff_map] at h1 h_loc_21736
  have e1 : C₀.coeff α = 1 := (algebraMap Ψ Ω).injective (by rw [h1, map_one])
  have h_loc_19995 : C₀'.coeff α = 1 := (algebraMap Ψ Ω).injective (by rw [h_loc_21736, map_one])
  have hc1 : c = 1 := by
    have := congrArg (fun P => P.coeff α) hc
    simp only [coeff_smul, smul_eq_mul, e1, h_loc_19995, mul_one] at this
    exact this.symm
  rw [hc, hc1, one_smul]
theorem ratio_field_height_le (h0 : C ≠ 0) (hc : ∀ α, C.coeff α ∈ Ψ) (wed_100 : padic_matrix_polynomial_condition y C) : trdeg_of_independent_coordinate_polynomials Ψ (exists_intermediate_field_with_indep_generators y) ≤ m := by
  obtain ⟨C₀, rfl⟩ := exists_common_number_field Ψ hc
  by_contra hlt
  have : Infinite Ψ := Infinite.of_injective (algebraMap k Ψ) (algebraMap k Ψ).injective
  have hcard : (Fintype.card (Fin (m + 1)) : Cardinal) ≤ trdeg_of_independent_coordinate_polynomials Ψ (exists_intermediate_field_with_indep_generators y) := by
    rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    exact Cardinal.add_one_le_of_lt (not_le.mp hlt)
  exact h0 (by rw [eq_zero_of_valuation_independence hcard wed_100, map_zero])
theorem normalized_coeff_is_algebraic {h_loc_7724 : IntermediateField k Ω} (hle : Ψ ≤ h_loc_7724) (h : coefficient_relation h_loc_7724 y m C) (hm : trdeg_of_independent_coordinate_polynomials Ψ (exists_intermediate_field_with_indep_generators y) = m)
    (hm' : trdeg_of_independent_coordinate_polynomials h_loc_7724 (exists_intermediate_field_with_indep_generators y) = m) {α} (h1 : C.coeff α = 1) (β) : IsAlgebraic Ψ (C.coeff β) := by
  have : Infinite Ψ := Infinite.of_injective (algebraMap k Ψ) (algebraMap k Ψ).injective
  have : Infinite h_loc_7724 := Infinite.of_injective (algebraMap k h_loc_7724) (algebraMap k h_loc_7724).injective
  obtain ⟨C₀, hC₀, rfl⟩ := h
  have hy : y ≠ 0 := ValuedFieldExtensions_6.ValuationExtension_4.ne_zero_of_polynomial_condition hC₀
  obtain ⟨E₀, h_loc_16118, h_loc_16352⟩ := ValuedFieldExtensions_6.ValuationExtension_4.exists_frame_height_bound (Ψ := h_loc_7724) hy hm'
  obtain ⟨D₀, h_loc_8654, h_arg_12411⟩ := ValuedFieldExtensions_6.ValuationExtension_4.exists_frame_height_bound (Ψ := Ψ) hy hm
  obtain ⟨c, hc⟩ := (ValuedFieldExtensions_6.ValuationExtension_4.proportional_iff_mutual_homogeneous_relations h_loc_16118 hC₀).2 ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hC₀.1.ne_zero (by simpa using hc)
  have is_unit_of_matrix_base_change : map (algebraMap h_loc_7724 Ω) (map (IntermediateField.inclusion hle).toRingHom D₀) =
      map (algebraMap Ψ Ω) D₀ := by
    rw [MvPolynomial.map_map]
    rfl
  have h_le_1681 : E₀ ∣ map (IntermediateField.inclusion hle).toRingHom D₀ :=
    (h_loc_16352 _).1 (is_unit_of_matrix_base_change ▸ (h_arg_12411 D₀).2 dvd_rfl)
  have hCE : C₀ ∣ E₀ := ⟨MvPolynomial.C c⁻¹, by
    rw [hc, smul_eq_C_mul, mul_comm (MvPolynomial.C c), mul_assoc, ← map_mul, mul_inv_cancel₀ hc0, map_one,
      mul_one]⟩
  have height_ratio_le : map (algebraMap h_loc_7724 Ω) C₀ ∣ map (algebraMap Ψ Ω) D₀ :=
    is_unit_of_matrix_base_change ▸ map_dvd (MvPolynomial.map (algebraMap h_loc_7724 Ω)) (hCE.trans h_le_1681)
  obtain ⟨t, ht, halg⟩ := ValuedFieldExtensions_6.ValuationExtension_4.exists_algebraic_coefficients_after_scaling h_loc_8654.1.ne_zero height_ratio_le
  have h_loc_24763 : IsAlgebraic Ψ t := by simpa [h1] using halg α
  have := (h_loc_24763.inv).mul (halg β)
  rwa [← mul_assoc, inv_mul_cancel₀ ht, one_mul] at this
end prime_degree_bounds_map_cast_int_matrix

theorem sup_coordinate_valuation_pow {L : Type} [Field L] (O : ValuationSubring L) (y : ν → L) {n : ℕ} (hn : 0 < n) :
    sup_coordinate_valuation O (fun i => y i ^ n) = sup_coordinate_valuation O y ^ n := by
  unfold sup_coordinate_valuation
  have hmono : Monotone (fun x : O.ValueGroup => x ^ n) := fun a b h => pow_le_pow_left' h n
  rw [Finset.apply_sup_eq_sup_comp_of_linearOrder (fun x : O.ValueGroup => x ^ n) hmono
    (by rw [(bot_unique (zero_le (a := (⊥ : O.ValueGroup)))).symm]; exact zero_pow hn.ne')]
  exact Finset.sup_congr rfl fun i _ => map_pow _ _ _

omit [Fintype ν] in
theorem map_mem_adjoin_of_generators (φ : Ω →ₐ[k] Ω) (c : ν → Ω) (hφ : ∀ i, φ (c i) ∈ adjoin k (Set.range c)) {x : Ω}
    (hx : x ∈ adjoin k (Set.range c)) : φ x ∈ adjoin k (Set.range c) := by
  have hle : (adjoin k (Set.range c)).map φ ≤ adjoin k (Set.range c) := by
    rw [adjoin_map, adjoin_le_iff]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact hφ i
  exact hle ⟨x, hx, rfl⟩

omit [Fintype ν] in
theorem adjoin_lifted_generators_eq_top_1 (c : ν → Ω) :
    adjoin k (Set.range fun i => (⟨c i, subset_adjoin k _ ⟨i, rfl⟩⟩ : adjoin k (Set.range c))) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  have hx : (x : Ω) ∈ (adjoin k (Set.range fun i => (⟨c i, subset_adjoin k _ ⟨i, rfl⟩⟩ :
      adjoin k (Set.range c)))).map (adjoin k (Set.range c)).val := by
    rw [adjoin_map, ← Set.range_comp]
    exact x.2
  obtain ⟨y, hy, hyx⟩ := hx
  rwa [← Subtype.ext hyx]

theorem adjoin_generator_monomial_span (c : ν → Ω) (h1 : ∃ i, c i = 1) {α : ℕ} (hα : 0 < α) :
    FiniteDimensional (adjoin k (exists_intermediate_field_with_indep_generators fun i =>
      (⟨c i, subset_adjoin k _ ⟨i, rfl⟩⟩ : adjoin k (Set.range c)) ^ α)) (adjoin k (Set.range c)) := by
  obtain ⟨i₀, hi₀⟩ := h1
  set h_loc_22668 : ν → adjoin k (Set.range c) := fun i => ⟨c i, subset_adjoin k _ ⟨i, rfl⟩⟩ with h_loc_15075
  set E := adjoin k (exists_intermediate_field_with_indep_generators fun i => h_loc_22668 i ^ α)
  have bounded_field_representation_one : h_loc_22668 i₀ = 1 := Subtype.ext hi₀
  have hint : ∀ x ∈ Set.range h_loc_22668, IsIntegral E x := by
    rintro _ ⟨j, rfl⟩
    have h_loc_12020 : h_loc_22668 j ^ α ∈ E := subset_adjoin k _ ⟨j, i₀, by simp [bounded_field_representation_one]⟩
    refine ⟨Polynomial.X ^ α - Polynomial.C ⟨_, h_loc_12020⟩, Polynomial.monic_X_pow_sub_C _ hα.ne', ?_⟩
    simp
  have : Finite (Set.range h_loc_22668) := Set.finite_range h_loc_22668
  have hfin : FiniteDimensional E (IntermediateField.adjoin E (Set.range h_loc_22668)) :=
    IntermediateField.finiteDimensional_adjoin hint
  have htop : IntermediateField.adjoin E (Set.range h_loc_22668) = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    have hx : x ∈ adjoin k (Set.range h_loc_22668) := by
      rw [h_loc_15075, adjoin_lifted_generators_eq_top_1 c]
      trivial
    have hle : adjoin k (Set.range h_loc_22668) ≤ (IntermediateField.adjoin E (Set.range h_loc_22668)).restrictScalars k :=
      adjoin_le_iff.2 (subset_adjoin E (Set.range h_loc_22668))
    exact hle hx
  rw [htop] at hfin
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

omit [Fintype ν] in
theorem exists_valuation_extension_over_base (c : ν → Ω) (O : ValuationSubring (adjoin k (Set.range c))) (hO : Over k O) :
    ∃ O' : ValuationSubring Ω, Over k O' ∧ O'.comap (algebraMap (adjoin k (Set.range c)) Ω) = O := by
  obtain ⟨O', h_loc_12522, -⟩ := exists_valuation_extension_of_independent (L := Ω) O (Empty.elim : Empty → Ω) algebraicIndependent_empty_type
  refine ⟨O', fun a => ?_, h_loc_12522⟩
  have ha : algebraMap k (adjoin k (Set.range c)) a ∈ O'.comap (algebraMap (adjoin k (Set.range c)) Ω) := by
    rw [h_loc_12522]
    exact hO a
  rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply] at ha
  exact ha

theorem adjoin_polynomial_growth_bound [IsAlgClosed k] [CharZero k] (φ : Ω →ₐ[k] Ω) (c : ν → Ω) (h1 : ∃ i, c i = 1)
    (hφ : ∀ i, φ (c i) ∈ adjoin k (Set.range c)) {g : Ω} (hg : g ∈ adjoin k (Set.range c)) (h0 : g ≠ 0) {α d : ℕ} (hα : 0 < α)
    (hd : 2 ≤ d) (h : ∀ O : ValuationSubring Ω, Over k O → sup_coordinate_valuation O (φ ∘ c) ^ α = sup_coordinate_valuation O c ^ (α * d) * O.valuation g) :
    ∃ (T : DerivationEmbeddingInvariance k) (q : T.ι → Ω) (r : ℕ) (t : Ω), T.d = d ∧ theta_point_condition T q ∧ (∀ i, q i ∈ adjoin k (Set.range c)) ∧
      adjoin k (exists_intermediate_field_with_indep_generators q) = adjoin k (Set.range c) ∧ t ≠ 0 ∧ φ ∘ q = t • T.cont_diff_at_complex_linear_apply q ∧
      (∀ i j, c i * c j ^ r ∈ Submodule.span k (Set.range q)) ∧
      ∀ O : ValuationSubring Ω, Over k O → sup_coordinate_valuation O q = sup_coordinate_valuation O c ^ (r + 1) := by
  set Φ := adjoin k (Set.range c) with hΦ
  obtain ⟨i₀, hi₀⟩ := h1
  let φ' : Φ →ₐ[k] Φ :=
    { toFun := fun x => ⟨φ (x : Ω), map_mem_adjoin_of_generators φ c hφ x.2⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun x y => Subtype.ext (map_mul φ (x : Ω) y)
      map_zero' := Subtype.ext (map_zero φ)
      map_add' := fun x y => Subtype.ext (map_add φ (x : Ω) y)
      commutes' := fun a => Subtype.ext (φ.commutes a) }
  let h_loc_22668 : ν → Φ := fun i => ⟨c i, subset_adjoin k _ ⟨i, rfl⟩⟩
  let a : ν → Φ := fun i => h_loc_22668 i ^ α
  have bounded_field_representation_one : h_loc_22668 i₀ = 1 := Subtype.ext hi₀
  have ha : a ≠ 0 := fun h' => by
    have := congrFun h' i₀
    simp [a, bounded_field_representation_one] at this
  have : FiniteDimensional (adjoin k (exists_intermediate_field_with_indep_generators a)) Φ := adjoin_generator_monomial_span c ⟨i₀, hi₀⟩ hα
  let h_loc_15490 : Φ := ⟨g, hg⟩
  have h_ne_zero_1270 : h_loc_15490 ≠ 0 := fun h' => h0 (congrArg Subtype.val h')
  have hca : algebraMap Φ Ω ∘ a = fun i => c i ^ α := rfl
  have mem_adjoint_orbit_approximation_1 : ∀ O : ValuationSubring Φ, Over k O → sup_coordinate_valuation O (φ' ∘ a) = sup_coordinate_valuation O a ^ d * O.valuation h_loc_15490 := by
    intro O hO
    obtain ⟨O', h_loc_12522, rfl⟩ := exists_valuation_extension_over_base c O hO
    have e1 : algebraMap Φ Ω ∘ (φ' ∘ a) = fun i => (φ ∘ c) i ^ α := by
      funext i
      exact map_pow φ (c i) α
    have key := (sup_coordinate_valuation_comap_iff (algebraMap Φ Ω) O' a (φ' ∘ a) d 1 h_loc_15490).2 (by
      rw [e1, hca, sup_coordinate_valuation_pow O' (φ ∘ c) hα, sup_coordinate_valuation_pow O' c hα, pow_one, h O' h_loc_12522, ← pow_mul]
      rfl)
    rwa [pow_one] at key
  obtain ⟨T, q', r₀, h_loc_10579, hr₀, htop, hgen, h_mem_332, hlo_136⟩ := frame_valuation_criterion φ' a ha h_loc_15490 h_ne_zero_1270 d hd mem_adjoint_orbit_approximation_1
  have hr : α * r₀ - 1 + 1 = α * r₀ := Nat.sub_add_cancel (Nat.mul_pos hα hr₀)
  have hcoe : ∀ P : MvPolynomial T.ι k, ((aeval q' P : Φ) : Ω) = aeval (fun i => (q' i : Ω)) P := fun P => by
    simp
  refine ⟨T, fun i => (q' i : Ω), α * r₀ - 1, g ^ r₀, h_loc_10579, ?_, fun i => (q' i).2, ?_, pow_ne_zero _ h0, ?_, ?_, ?_⟩
  · intro m P hP
    rw [hgen m P hP, ← hcoe]
    exact ⟨fun h' => by simp [h'], fun h' => Subtype.ext h'⟩
  · have log_height_rat_cast_le_1 : exists_intermediate_field_with_indep_generators (fun i => (q' i : Ω)) = Φ.val '' exists_intermediate_field_with_indep_generators q' := by
      ext x
      constructor
      · rintro ⟨i, j, rfl⟩
        exact ⟨q' i / q' j, ⟨i, j, rfl⟩, by simp⟩
      · rintro ⟨_, ⟨i, j, rfl⟩, rfl⟩
        exact ⟨i, j, by simp⟩
    rw [log_height_rat_cast_le_1, ← adjoin_map, htop]
    ext x
    exact ⟨fun ⟨y, _, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x, hx⟩, trivial, rfl⟩⟩
  · funext i
    have := congrArg (fun f => ((f i : Φ) : Ω)) h_mem_332
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, BigradedVariableIdeal.cont_diff_at_complex_linear_apply]
    rw [← hcoe]
    exact this
  · intro i j
    have hs : h_loc_22668 i * h_loc_22668 j ^ (α * r₀ - 1) ∈ Submodule.span k (Set.range q') := by
      rw [hlo_136]
      intro O hO
      have hle : ∀ l, O.valuation (h_loc_22668 l) ≤ sup_coordinate_valuation O h_loc_22668 := fun l =>
        Finset.le_sup (f := fun l => O.valuation (h_loc_22668 l)) (Finset.mem_univ l)
      calc O.valuation (h_loc_22668 i * h_loc_22668 j ^ (α * r₀ - 1))
          = O.valuation (h_loc_22668 i) * O.valuation (h_loc_22668 j) ^ (α * r₀ - 1) := by rw [map_mul, map_pow]
        _ ≤ sup_coordinate_valuation O h_loc_22668 * sup_coordinate_valuation O h_loc_22668 ^ (α * r₀ - 1) := mul_le_mul' (hle i) (pow_le_pow_left' (hle j) _)
        _ = sup_coordinate_valuation O a ^ r₀ := by
          rw [← pow_succ', hr, sup_coordinate_valuation_pow O h_loc_22668 hα, pow_mul]
    have := Submodule.mem_map_of_mem (f := (Φ.val : Φ →ₐ[k] Ω).toLinearMap) hs
    rw [Submodule.map_span, ← Set.range_comp] at this
    exact this
  · intro O hO
    have h_loc_11990 : Over k (O.comap (algebraMap Φ Ω)) := fun x => by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
      exact hO x
    have wed_100 := sup_coordinate_valuation_eq_pow (k := k) (fun s => hlo_136 s) _ h_loc_11990
    have key := (sup_coordinate_valuation_comap_iff (algebraMap Φ Ω) O a q' r₀ 1 1).1 (by rw [wed_100, pow_one, map_one, mul_one])
    rw [pow_one, map_one, map_one, mul_one, hca, sup_coordinate_valuation_pow O c hα, ← pow_mul, ← hr] at key
    exact key
theorem aeval_linear_form_scale {M : Type} [CommRing M] [Algebra k M] (a : σ → k) (z : σ → M) (s : M) :
    aeval (fun t => z t * s) (∑ t, C (a t) * X t : MvPolynomial σ k) =
      aeval z (∑ t, C (a t) * X t : MvPolynomial σ k) * s := by
  simp [Finset.sum_mul, mul_assoc]

theorem linear_form_ratio_mem_frame_adjoin (a : σ → k) (z : σ → K) (l : σ) :
    aeval z (∑ t, C (a t) * X t : MvPolynomial σ k) / z l ∈ adjoin k (exists_intermediate_field_with_indep_generators z) := by
  simp only [map_sum, map_mul, aeval_C, aeval_X, Finset.sum_div]
  refine sum_mem fun t _ => ?_
  rw [mul_div_assoc]
  exact mul_mem (IntermediateField.algebraMap_mem _ _) (subset_adjoin _ _ ⟨t, l, rfl⟩)

theorem linear_form_mul_left {R : Type} [CommRing R] (e : ν → (A →₀ ℕ)) (a : R) (b : ν → R) :
    gram_form_eq_quadratic_of_sum e (fun i => a * b i) = C a * gram_form_eq_quadratic_of_sum e b := by
  simp [gram_form_eq_quadratic_of_sum, Finset.mul_sum, C_mul_monomial]

theorem padic_condition_const_mul {M : Type} [Field M] {z : ι → M} {P : MvPolynomial (A × ι) M} (h : padic_matrix_polynomial_condition z P) (a : M) :
    padic_matrix_polynomial_condition z (C a * P) := by
  unfold padic_matrix_polynomial_condition at *
  rw [map_mul, h, mul_zero]

theorem valuation_le_of_comap_le {F : Type} [Field F] (f : Ω →+* F) (O : ValuationSubring F) {a b : Ω}
    (h : (O.comap f).valuation a ≤ (O.comap f).valuation b) : O.valuation (f a) ≤ O.valuation (f b) := by
  rcases eq_or_ne b 0 with rfl | hb
  · have : a = 0 := by simpa using h
    simp [this]
  · have hab : (O.comap f).valuation (a / b) ≤ 1 := by
      rw [map_div₀]
      exact div_le_one_of_le₀ h zero_le
    rw [ValuationSubring.valuation_le_one_iff, ValuationSubring.mem_comap, map_div₀,
      ← ValuationSubring.valuation_le_one_iff, map_div₀] at hab
    have hb' : O.valuation (f b) ≠ 0 := by simpa using hb
    exact (div_le_one₀ (zero_lt_iff.2 hb')).1 hab

theorem monomial_span_criterion [Infinite k] {m r : ℕ} {y : ι → Ω} {q : σ → Ω} {c : ν → Ω} {e : ν → (Fin (m + 1) × ι →₀ ℕ)}
    (he : e.Injective) (wed_100 : padic_matrix_polynomial_condition y (gram_form_eq_quadratic_of_sum e c)) (hs : ∀ i j, c i * c j ^ r ∈ Submodule.span k (Set.range q))
    (hq : ∀ O : ValuationSubring Ω, Over k O → sup_coordinate_valuation O q = sup_coordinate_valuation O c ^ (r + 1)) {y' : ι → K} {q' : σ → K}
    (h : joint_relation_ideal_1 k y q ≤ eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim y' q')) (h0 : q' ≠ 0) : trdeg_of_independent_coordinate_polynomials (adjoin k (exists_intermediate_field_with_indep_generators q')) (exists_intermediate_field_with_indep_generators y') ≤ m := by
  classical
  choose a ha using fun i j => (Submodule.mem_span_range_iff_exists_fun k).1 (hs i j)
  set L : ν → ν → MvPolynomial σ k := fun i j => ∑ t, C (a i j t) * X t with hL
  set F := FractionRing (MvPolynomial (Fin 2) Ω)
  set T₀ : F := algebraMap (MvPolynomial (Fin 2) Ω) F (X 0)
  set T₁ : F := algebraMap (MvPolynomial (Fin 2) Ω) F (X 1)
  set x₀ : ι ⊕ σ → MvPolynomial (Fin 2) Ω := Sum.elim (fun i => C (y i) * X 0) (fun t => C (q t) * X 1)
  set x : ι ⊕ σ → F := fun p => algebraMap (MvPolynomial (Fin 2) Ω) F (x₀ p) with hx
  have hxl : ∀ i, x (Sum.inl i) = algebraMap Ω F (y i) * T₀ := fun i => by
    simp [x, x₀, T₀, IsScalarTower.algebraMap_apply Ω (MvPolynomial (Fin 2) Ω) F]
  have hxr : ∀ t, x (Sum.inr t) = algebraMap Ω F (q t) * T₁ := fun t => by
    simp [x, x₀, T₁, IsScalarTower.algebraMap_apply Ω (MvPolynomial (Fin 2) Ω) F]
  have hxL : ∀ i j, aeval x (rename Sum.inr (L i j)) = algebraMap Ω F (c i * c j ^ r) * T₁ := fun i j => by
    rw [aeval_rename, show x ∘ Sum.inr = fun t => algebraMap Ω F (q t) * T₁ from funext hxr,
      aeval_linear_form_scale, ← ha i j]
    simp [Algebra.smul_def, IsScalarTower.algebraMap_apply k Ω F]
  have hle : eval_eq_zero_of_mapped_theta_vanishing k x ≤ eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim y' q') := by
    refine le_trans (fun P hP => ?_) h
    simp only [eval_eq_zero_of_mapped_theta_vanishing, joint_relation_ideal_1, RingHom.mem_ker] at hP ⊢
    have : aeval x P = algebraMap (MvPolynomial (Fin 2) Ω) F (aeval x₀ P) := by
      rw [hx, ← aeval_algebraMap_apply]; rfl
    rw [this] at hP
    exact (IsFractionRing.injective (MvPolynomial (Fin 2) Ω) F) (by simpa using hP)
  have hprime : (eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim y' q')).IsPrime := by unfold eval_eq_zero_of_mapped_theta_vanishing; exact RingHom.ker_isPrime _
  obtain ⟨O, h_loc_852, h_loc_6777, h_mem_533⟩ := ValuedFieldExtensions_6.D.exists_maximal_ideal_of_valuation x hprime hle
  obtain ⟨l, hl⟩ := Function.ne_iff.1 h0
  have h_ne_zero_17 : O.valuation (x (Sum.inr l)) = 1 := by
    refine le_antisymm ((O.valuation_le_one_iff _).2 (h_loc_6777 _)) (not_lt.1 fun hlt => hl ?_)
    have := (h_mem_533 (X (Sum.inr l))).2 (by simpa using hlt)
    simpa [eval_eq_zero_of_mapped_theta_vanishing] using this
  have h_loc_8304 : q l ≠ 0 := by
    rintro tan_101
    rw [hxr, tan_101, map_zero, zero_mul, map_zero] at h_ne_zero_17
    exact zero_ne_one h_ne_zero_17
  set O' := O.comap (algebraMap Ω F)
  have h_loc_12522 : Over k O' := fun b => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact h_loc_852 b
  have hqc := hq O' h_loc_12522
  have hlq : O'.valuation (q l) ≤ sup_coordinate_valuation O' c ^ (r + 1) :=
    hqc ▸ Finset.le_sup (f := fun t => O'.valuation (q t)) (Finset.mem_univ l)
  obtain ⟨j, -, hj⟩ : ∃ j ∈ Finset.univ, sup_coordinate_valuation O' c = O'.valuation (c j) := by
    refine Finset.exists_mem_eq_sup _ ?_ _
    rcases Finset.univ.eq_empty_or_nonempty (α := ν) with lie_bracket_eq_zero_of_ne | lie_bracket_eq_zero_of_ne
    · have : sup_coordinate_valuation O' c = 0 := by simp [sup_coordinate_valuation, lie_bracket_eq_zero_of_ne]; rfl
      rw [this, zero_pow (Nat.succ_ne_zero r)] at hlq
      exact absurd (le_antisymm hlq  zero_le) (by simpa using h_loc_8304)
    · exact lie_bracket_eq_zero_of_ne
  rw [hj, ← map_pow] at hlq
  have hcmp := valuation_le_of_comap_le (algebraMap Ω F) O hlq
  have h_ne_zero_666 : aeval q' (L j j) ≠ 0 := by
    have hmem : aeval x (rename Sum.inr (L j j)) ∈ O := by
      simp only [hL, map_sum, map_mul, rename_C, rename_X, aeval_C, aeval_X]
      exact sum_mem fun t _ => mul_mem (h_loc_852 _) (h_loc_6777 _)
    have has_independent_restrictions : 1 ≤ O.valuation (aeval x (rename Sum.inr (L j j))) := by
      rw [hxL, ← pow_succ', map_mul, ← h_ne_zero_17, hxr, map_mul]
      exact mul_le_mul_left hcmp (O.valuation T₁)
    have hnot := fun hlt => (not_lt.2 has_independent_restrictions) ((h_mem_533 _).1 hlt)
    intro h_loc_23187
    apply hnot
    simp [eval_eq_zero_of_mapped_theta_vanishing, aeval_rename, h_loc_23187]
  have h_loc_12629 : padic_matrix_polynomial_condition (fun i => aeval x ((X (Sum.inl i) : MvPolynomial (ι ⊕ σ) k)))
      (map (aeval x).toRingHom (gram_form_eq_quadratic_of_sum e fun i => rename Sum.inr (L i j))) := by
    have h1 : padic_matrix_polynomial_condition (fun i => algebraMap Ω F (y i) * T₀) (map (algebraMap Ω F) (gram_form_eq_quadratic_of_sum e c)) := by
      have := padic_condition_smul_iff ((padic_polynomial_map_iff (algebraMap Ω F) y (gram_form_eq_quadratic_of_sum e c)).2 wed_100) T₀
      convert this using 1
      funext i
      simp [mul_comm]
    have h2 : map (aeval x).toRingHom (gram_form_eq_quadratic_of_sum e fun i => rename Sum.inr (L i j)) =
        C (algebraMap Ω F (c j ^ r) * T₁) * map (algebraMap Ω F) (gram_form_eq_quadratic_of_sum e c) := by
      rw [base_change_of_compatible_maps, base_change_of_compatible_maps, ← linear_form_mul_left]
      congr 1
      funext i
      change aeval x (rename Sum.inr (L i j)) = _ * algebraMap Ω F (c i)
      rw [hxL, map_mul]
      ring
    rw [h2]
    simpa [hxl] using padic_condition_const_mul h1 (algebraMap Ω F (c j ^ r) * T₁)
  have h_loc_2970 := padic_condition_specialize hle (fun i => (X (Sum.inl i) : MvPolynomial (ι ⊕ σ) k)) _ h_loc_12629
  have hy : (fun i => aeval (Sum.elim y' q') (X (Sum.inl i) : MvPolynomial (ι ⊕ σ) k)) = y' := by
    funext i
    simp
  have hP : map (aeval (Sum.elim y' q')).toRingHom (gram_form_eq_quadratic_of_sum e fun i => rename Sum.inr (L i j)) =
      gram_form_eq_quadratic_of_sum e (fun i => aeval q' (L i j)) := by
    rw [base_change_of_compatible_maps]
    congr 1
    funext i
    change aeval _ (rename _ _) = _
    rw [aeval_rename, Sum.elim_comp_inr]
  rw [hy, hP] at h_loc_2970
  have hv' : padic_matrix_polynomial_condition y' (gram_form_eq_quadratic_of_sum e (fun i => (q' l)⁻¹ * aeval q' (L i j))) := by
    rw [linear_form_mul_left]
    exact padic_condition_const_mul h_loc_2970 _
  have hC : gram_form_eq_quadratic_of_sum e (fun i => (q' l)⁻¹ * aeval q' (L i j)) ≠ 0 := by
    intro h_loc_23187
    have := congrArg (fun P : MvPolynomial (Fin (m + 1) × ι) K => P.coeff (e j)) h_loc_23187
    simp only [(coeff_supported_on_range he _).1, AddMonoidAlgebra.coeff_zero] at this
    exact mul_ne_zero (inv_ne_zero hl) h_ne_zero_666 this
  have hc : ∀ α, (gram_form_eq_quadratic_of_sum e (fun i => (q' l)⁻¹ * aeval q' (L i j))).coeff α ∈ adjoin k (exists_intermediate_field_with_indep_generators q') := by
    intro α
    by_cases hα : α ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hα
      rw [(coeff_supported_on_range he _).1, inv_mul_eq_div]
      exact linear_form_ratio_mem_frame_adjoin (a i j) q' l
    · rw [(coeff_supported_on_range he _).2 α hα]
      exact zero_mem _
  exact ratio_field_height_le (Ψ := adjoin k (exists_intermediate_field_with_indep_generators q')) (y := y')
    (C := gram_form_eq_quadratic_of_sum e (fun i => (q' l)⁻¹ * aeval q' (L i j))) hC hc hv'

theorem exists_large_fiber_of_finite_cover {F : Type} [Finite F] {s : Set ℕ} (hs : ¬ operator_compatibility s) (p : ℕ → F → Prop) (h : ∀ u ∈ s, ∃ v, p u v) :
    ∃ v, ¬ operator_compatibility {u | u ∈ s ∧ p u v} := by
  classical
  by_contra hc
  push Not at hc
  have key : ∀ t : Finset F, operator_compatibility {u | u ∈ s ∧ ∃ v ∈ t, p u v} := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      refine operator_compatibility.operator_compatibility_of_finite (Set.finite_empty.subset ?_)
      rintro u ⟨-, v, wed_100, -⟩
      simp at wed_100
    | insert a t _ ih =>
      refine (operator_compatibility.homogeneous_ideal_linear_specialization (hc a) ih).mono ?_
      rintro u ⟨hu, v, wed_100, hp⟩
      rcases Finset.mem_insert.1 wed_100 with rfl | wed_100
      · exact Or.inl ⟨hu, hp⟩
      · exact Or.inr ⟨hu, v, wed_100, hp⟩
  have := Fintype.ofFinite F
  refine hs ((key Finset.univ).mono ?_)
  intro u hu
  obtain ⟨v, wed_100⟩ := h u hu
  exact ⟨hu, v, Finset.mem_univ v, wed_100⟩
theorem rename_mem_eval_ker {L τ υ : Type} [Field L] [Algebra k L] (w : υ → L) (f : τ → υ)
    (g : MvPolynomial τ k) : rename f g ∈ eval_eq_zero_of_mapped_theta_vanishing k w ↔ g ∈ eval_eq_zero_of_mapped_theta_vanishing k (w ∘ f) := by
  simp only [eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker, aeval_rename]

theorem exists_incompatible_operator (x : ℕ → σ → Ω) {s : Set ℕ} (hs : ¬ operator_compatibility s) (N : ℕ → Set ℕ) (hN : ∀ b, operator_compatibility (N b)) :
    ∃ (b : ℕ) (s' : Set ℕ) (K : Type) (_ : Field K) (_ : Algebra k K) (_ : IsAlgClosed K) (z z' : σ → K), 0 < b ∧ ¬ operator_compatibility s' ∧
      eval_eq_zero_of_mapped_theta_vanishing k z = eval_eq_zero_of_mapped_theta_vanishing k z' ∧
      (∀ u ∈ s', u ∈ s ∧ u + b ∈ s ∧ u ∉ N b ∧ eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim z z') ≤ eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim (x (u + b)) (x u))) ∧
      ∀ g ∉ eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim z z'), operator_compatibility {u | u ∈ s' ∧ g ∈ eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim (x (u + b)) (x u))} := by
  classical
  obtain ⟨Y, -, h_le_6454, h_le_5311⟩ := exists_prime_of_incompatible (fun u => eval_eq_zero_of_mapped_theta_vanishing k (x u)) (fun _ => RingHom.ker_isPrime _) s hs
  obtain ⟨b, hb, hb1⟩ := exists_positive_recurrence_sequence h_le_6454
  have hs₃ : ¬ operator_compatibility ({n | n ∈ {u | u ∈ s ∧ Y ≤ eval_eq_zero_of_mapped_theta_vanishing k (x u)} ∧ n + b ∈ {u | u ∈ s ∧ Y ≤ eval_eq_zero_of_mapped_theta_vanishing k (x u)}} \ N b) :=
    fun h => hb1 ((h.homogeneous_ideal_linear_specialization (hN b)).mono fun n hn => by
      by_cases h' : n ∈ N b
      · exact Or.inr h'
      · exact Or.inl ⟨hn, h'⟩)
  obtain ⟨Z, h_mem_666, map_zeta_ratio, hZ2⟩ := exists_prime_of_incompatible (fun u => eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim (x (u + b)) (x u)))
    (fun _ => RingHom.ker_isPrime _) _ hs₃
  obtain ⟨L, _, _, _, w, hw⟩ := D.exi_109 h_mem_666
  have key : ∀ (f : σ → σ ⊕ σ) (c : ℕ), (∀ u, Sum.elim (x (u + b)) (x u) ∘ f = x (u + c)) →
      (∀ u, u ∈ {n | n ∈ s ∧ Y ≤ eval_eq_zero_of_mapped_theta_vanishing k (x n)} ∧ u + b ∈ {n | n ∈ s ∧ Y ≤ eval_eq_zero_of_mapped_theta_vanishing k (x n)} →
        u + c ∈ s ∧ Y ≤ eval_eq_zero_of_mapped_theta_vanishing k (x (u + c))) → eval_eq_zero_of_mapped_theta_vanishing k (w ∘ f) = Y := by
    intro f c hf hc
    ext g
    rw [← rename_mem_eval_ker, hw]
    constructor
    · intro hg
      by_contra h_loc_2516
      refine map_zeta_ratio (((operator_compatibility_shift _ c).2 (h_le_5311 g h_loc_2516)).mono fun u hu => ?_)
      obtain ⟨h1, h2⟩ := hc u hu.1.1
      refine ⟨h1, h2, ?_⟩
      have := (rename_mem_eval_ker (Sum.elim (x (u + b)) (x u)) f g).1 (hu.2 hg)
      rwa [hf u] at this
    · intro hg
      by_contra h_lt_599
      refine map_zeta_ratio ((hZ2 _ h_lt_599).mono fun u hu => ⟨hu.1, hu.2, ?_⟩)
      rw [rename_mem_eval_ker, hf u]
      exact (hc u hu.1.1).2 hg
  have hl : eval_eq_zero_of_mapped_theta_vanishing k (w ∘ Sum.inl) = Y :=
    key Sum.inl b (fun u => Sum.elim_comp_inl _ _) fun u hu => hu.2
  have hr : eval_eq_zero_of_mapped_theta_vanishing k (w ∘ Sum.inr) = Y :=
    key Sum.inr 0 (fun u => Sum.elim_comp_inr _ _) fun u hu => hu.1
  have hwe : Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) = w := Sum.elim_comp_inl_inr w
  refine ⟨b, _, L, inferInstance, inferInstance, inferInstance, w ∘ Sum.inl, w ∘ Sum.inr, hb, map_zeta_ratio,
    hl.trans hr.symm, fun u hu => ⟨hu.1.1.1.1, hu.1.1.2.1, hu.1.2, by rw [hwe, hw]; exact hu.2⟩, fun g hg => ?_⟩
  rw [hwe, hw] at hg
  exact (hZ2 g hg).mono fun u hu => ⟨hu.1.1, hu.1.2, hu.2⟩
open scoped IntermediateField.algebraAdjoinAdjoin in
theorem relative_rank_le_card (s : Set Ω) : trdeg_of_independent_coordinate_polynomials k s ≤ Cardinal.mk s := by
  let t : Set (adjoin k s) := (↑) ⁻¹' s
  have htop : adjoin k t = ⊤ := by
    apply lift_injective
    rw [lift_adjoin, lift_top, Set.image_preimage_eq_of_subset]
    intro a ha
    exact ⟨⟨a, subset_adjoin k s ha⟩, rfl⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin k t) (adjoin k s) := by
    refine ⟨fun a => ?_⟩
    have ha : a ∈ adjoin k t := htop ▸ IntermediateField.mem_top
    exact (Algebra.IsAlgebraic.isAlgebraic (R := Algebra.adjoin k t)
      (⟨a, ha⟩ : adjoin k t)).algebraMap
  exact (Algebra.IsAlgebraic.trdeg_le_cardinalMk k t).trans
    (Cardinal.mk_preimage_of_injective _ _ Subtype.val_injective)
theorem cardinal_le_valuation_bound_of_subset {s t : Set Ω} (ht : AlgebraicIndepOn k id t) (polynomial_criterion_of_level_bounds : t ⊆ s) :
    Cardinal.mk t ≤ trdeg_of_independent_coordinate_polynomials k s := by
  let v : t → adjoin k s := fun a => ⟨a, subset_adjoin k s (polynomial_criterion_of_level_bounds a.2)⟩
  have wed_100 : AlgebraicIndependent k v := AlgebraicIndependent.of_comp (adjoin k s).val ht
  exact wed_100.cardinalMk_le_trdeg
theorem is_algebraic_adjoin_adjoin_iff (T U : Set Ω) (a : Ω) :
    IsAlgebraic (adjoin (adjoin k T) U) a ↔ IsAlgebraic (adjoin k (T ∪ U)) a := by
  rw [← adjoin_adjoin_left]
  rfl
omit [Fintype σ] in
theorem aeval_range_restrict_eq_rename {L : Type} [Field L] [Algebra k L] (z : σ → L) {S : Set σ}
    (Q : Polynomial (MvPolynomial S k)) (i : σ) :
    Polynomial.aeval (z i) (Q.map (aeval fun s : S => z s).rangeRestrict.toRingHom) =
      aeval z ((Q.map (rename (R := k) ((↑) : S → σ)).toRingHom).eval (X i)) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval_map]
  change _ = (aeval z).toRingHom _
  rw [Polynomial.hom_eval₂]
  congr 1
  · exact RingHom.ext fun a => by simp [aeval_rename, Function.comp_def]
  · simp
omit [Fintype σ] in
theorem specialization_algebraicity_criterion (x : σ → K) (S : Set σ) (i : σ)
    (h : IsAlgebraic (Algebra.adjoin k (x '' S)) (x i)) :
    ∃ G : MvPolynomial σ k, aeval x G ≠ 0 ∧ ∀ x' : σ → Ω, eval_eq_zero_of_mapped_theta_vanishing k x ≤ eval_eq_zero_of_mapped_theta_vanishing k x' → aeval x' G ≠ 0 →
      IsAlgebraic (Algebra.adjoin k (x' '' S)) (x' i) := by
  rw [Set.image_eq_range, Algebra.adjoin_range_eq_range_aeval] at h
  obtain ⟨p, hp0, hp⟩ := h
  obtain ⟨Q, rfl⟩ := Polynomial.map_surjective (aeval fun s : S => x s).rangeRestrict.toRingHom
    (aeval fun s : S => x s).rangeRestrict_surjective p
  have hn : Polynomial.coeff (Q.map (aeval fun s : S => x s).rangeRestrict.toRingHom)
      (Q.map (aeval fun s : S => x s).rangeRestrict.toRingHom).natDegree ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr hp0
  rw [Polynomial.coeff_map] at hn
  refine ⟨rename (↑) (Q.coeff (Q.map (aeval fun s : S => x s).rangeRestrict.toRingHom).natDegree),
    ?_, fun x' hle hG => ?_⟩
  · rw [aeval_rename]
    intro h0
    exact hn (Subtype.ext (by simpa [Function.comp_def] using h0))
  · rw [Set.image_eq_range, Algebra.adjoin_range_eq_range_aeval]
    refine ⟨Q.map (aeval fun s : S => x' s).rangeRestrict.toRingHom, fun h0 => hG ?_, ?_⟩
    · rw [aeval_rename]
      have := congrArg (fun q => Subtype.val (Polynomial.coeff q
        (Q.map (aeval fun s : S => x s).rangeRestrict.toRingHom).natDegree)) h0
      simpa [Function.comp_def] using this
    · have hmem := hp
      rw [aeval_range_restrict_eq_rename, ← RingHom.mem_ker] at hmem
      rw [aeval_range_restrict_eq_rename, ← RingHom.mem_ker]
      exact hle hmem
theorem dimension_le_of_specialization_1 (x : σ → K) (I I' : Set σ) : ∃ g ∉ eval_eq_zero_of_mapped_theta_vanishing k x, ∀ x' : σ → Ω, eval_eq_zero_of_mapped_theta_vanishing k x ≤ eval_eq_zero_of_mapped_theta_vanishing k x' → g ∉ eval_eq_zero_of_mapped_theta_vanishing k x' →
    trdeg_of_independent_coordinate_polynomials (adjoin k (x' '' I')) (x' '' I) ≤ trdeg_of_independent_coordinate_polynomials (adjoin k (x '' I')) (x '' I) := by
  classical
  obtain ⟨B, hB⟩ := (AlgebraicIndependent.matroid (adjoin k (x '' I')) K).exists_isBasis (x '' I)
    (Set.subset_univ _)
  obtain ⟨hind, hsub, halg⟩ := AlgebraicIndependent.matroid_isBasis_iff.mp hB
  have hpre : ∀ b : B, ∃ j, j ∈ I ∧ x j = b := fun b => hsub b.2
  choose f hfI hfx using hpre
  have hxJ : x '' Set.range f = B := by
    rw [← Set.range_comp]
    ext b
    constructor
    · rintro ⟨c, rfl⟩
      simp only [Function.comp_apply, hfx, Subtype.coe_prop]
    · intro hb
      exact ⟨⟨b, hb⟩, hfx _⟩
  have h_loc_231 : ∀ i ∈ I, IsAlgebraic (Algebra.adjoin k (x '' (I' ∪ Set.range f))) (x i) := by
    intro i hi
    have h1 := IntermediateField.isAlgebraic_adjoin_iff.mpr (halg (x i) (Set.mem_image_of_mem x hi))
    rw [is_algebraic_adjoin_adjoin_iff, ← hxJ, ← Set.image_union] at h1
    exact IntermediateField.isAlgebraic_adjoin_iff.mp h1
  have hG : ∀ i, ∃ G : MvPolynomial σ k, aeval x G ≠ 0 ∧ ∀ x' : σ → Ω, eval_eq_zero_of_mapped_theta_vanishing k x ≤ eval_eq_zero_of_mapped_theta_vanishing k x' →
      aeval x' G ≠ 0 → i ∈ I →
        IsAlgebraic (Algebra.adjoin k (x' '' (I' ∪ Set.range f))) (x' i) := by
    intro i
    by_cases hi : i ∈ I
    · obtain ⟨G, hne_106, continuous_matrix_eq⟩ := specialization_algebraicity_criterion (Ω := Ω) x _ i (h_loc_231 i hi)
      exact ⟨G, hne_106, fun x' hle hx' _ => continuous_matrix_eq x' hle hx'⟩
    · exact ⟨1, by simp, fun _ _ _ h => absurd h hi⟩
  choose G hne_106 continuous_matrix_eq using hG
  refine ⟨∏ i, G i, ?_, fun x' hle hg => ?_⟩
  · rw [eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hne_106 i
  rw [eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker, map_prod] at hg
  have hg' : ∀ i, aeval x' (G i) ≠ 0 := fun i h0 => hg (Finset.prod_eq_zero (Finset.mem_univ i) h0)
  have h_loc_9826 : x' '' I ⊆ exists_countable_algebraic_closure (adjoin k (x' '' I')) (x' '' Set.range f) := by
    rintro _ ⟨i, hi, rfl⟩
    have h1 := IntermediateField.isAlgebraic_adjoin_iff.mpr
      (continuous_matrix_eq i x' hle (hg' i) hi)
    rw [Set.image_union, ← is_algebraic_adjoin_adjoin_iff] at h1
    exact mem_algebraic_closure_iff_3.mpr h1
  calc trdeg_of_independent_coordinate_polynomials (adjoin k (x' '' I')) (x' '' I) ≤ trdeg_of_independent_coordinate_polynomials (adjoin k (x' '' I')) (x' '' Set.range f) :=
        valuation_bound_mono_of_closure h_loc_9826
    _ ≤ Cardinal.mk (x' '' Set.range f) := relative_rank_le_card _
    _ ≤ Cardinal.mk (Set.range f) := Cardinal.mk_image_le
    _ ≤ Cardinal.mk B := Cardinal.mk_range_le
    _ ≤ trdeg_of_independent_coordinate_polynomials (adjoin k (x '' I')) (x '' I) := cardinal_le_valuation_bound_of_subset hind hsub
theorem is_unit_iff_total_degree_zero {L : Type} [Field L] {p : MvPolynomial A L} (hp : p ≠ 0) :
    IsUnit p ↔ p.totalDegree = 0 := by
  constructor
  · rintro ⟨v, rfl⟩
    have h := totalDegree_mul_of_isDomain v.ne_zero v⁻¹.ne_zero
    rw [Units.mul_inv, totalDegree_one] at h
    omega
  · intro hz
    rw [totalDegree_eq_zero_iff_eq_C] at hz
    have hc : p.coeff 0 ≠ 0 := fun h => hp (by rw [hz, h, C_0])
    rw [hz]
    exact hc.isUnit.map C

theorem exists_normalized_integral_polynomial (O : ValuationSubring K) {F : MvPolynomial A K} (hF : F ≠ 0) :
    ∃ (a : K) (P : MvPolynomial A O) (α : A →₀ ℕ), a ≠ 0 ∧ map (algebraMap O K) P = C a * F ∧ P.coeff α = 1 := by
  classical
  obtain ⟨α, hα, hmax⟩ := F.support.exists_max_image (fun β => O.valuation (F.coeff β))
    (Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hF))
  have h_ne_zero_725 : F.coeff α ≠ 0 := mem_support_iff.mp hα
  have wed_100 : O.valuation (F.coeff α) ≠ 0 := by simpa using h_ne_zero_725
  have hint : ∀ β, (F.coeff α)⁻¹ * F.coeff β ∈ O := by
    intro β
    apply O.mem_of_valuation_le_one
    by_cases hβ : β ∈ F.support
    · rw [map_mul, map_inv₀, inv_mul_le_iff₀ (zero_lt_iff.mpr wed_100), mul_one]
      exact hmax β hβ
    · rw [notMem_support_iff.mp hβ, mul_zero, map_zero]
      exact zero_le
  obtain ⟨P, hP⟩ : C (F.coeff α)⁻¹ * F ∈ Set.range (map (algebraMap O K)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro x hx
    obtain ⟨β, -, rfl⟩ := mem_coeffs_iff.mp hx
    rw [coeff_C_mul]
    exact ⟨⟨_, hint β⟩, rfl⟩
  refine ⟨(F.coeff α)⁻¹, P, α, inv_ne_zero h_ne_zero_725, hP, ?_⟩
  have h := congrArg (fun p => p.coeff α) hP
  simp only [coeff_map, coeff_C_mul, inv_mul_cancel₀ h_ne_zero_725] at h
  exact Subtype.ext h

theorem nonvanishing_coordinate_specialization {O : ValuationSubring K} (ξ : O →+* Ω) (hξ : ∀ a : O, ξ a = 0 ↔ O.valuation a < 1)
    {e : ν → (A →₀ ℕ)} (he : e.Injective) {c : ν → K} (hc : ∀ i, c i ∈ O) {c' : ν → Ω}
    (hcc : ∀ i, ξ ⟨c i, hc i⟩ = c' i) (h0 : gram_form_eq_quadratic_of_sum e c' ≠ 0) {F G : MvPolynomial A K} (hFG : gram_form_eq_quadratic_of_sum e c = F * G) :
    ∃ F' G' : MvPolynomial A Ω, F'.totalDegree ≤ F.totalDegree ∧ G'.totalDegree ≤ G.totalDegree ∧
      Associated (F' * G') (gram_form_eq_quadratic_of_sum e c') := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, c' i ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact h0 (by simp [gram_form_eq_quadratic_of_sum, h])
  have hci : O.valuation (c i) = 1 := by
    refine le_antisymm ((O.valuation_le_one_iff _).mpr (hc i)) (not_lt.mp fun hlt => hi ?_)
    rw [← hcc i]
    exact (hξ _).mpr hlt
  have eq_zero_of_rat_mul_integral : gram_form_eq_quadratic_of_sum e c ≠ 0 := by
    intro h
    have h1 : c i = 0 := by
      rw [← (coeff_supported_on_range he c).1 i, h]
      simp
    rw [h1, map_zero] at hci
    exact zero_ne_one hci
  have hF : F ≠ 0 := by
    rintro rfl
    exact eq_zero_of_rat_mul_integral (by rw [hFG, zero_mul])
  have hG : G ≠ 0 := by
    rintro rfl
    exact eq_zero_of_rat_mul_integral (by rw [hFG, mul_zero])
  obtain ⟨a, P, α, -, hP, hPα⟩ := exists_normalized_integral_polynomial O hF
  obtain ⟨b, Q, β, -, hQ, h_loc_9206⟩ := exists_normalized_integral_polynomial O hG
  have hinj : Function.Injective (algebraMap O K) := fun x y h => Subtype.ext h
  have hW : map (algebraMap O K) (gram_form_eq_quadratic_of_sum e fun j => (⟨c j, hc j⟩ : O)) = gram_form_eq_quadratic_of_sum e c := by
    rw [base_change_of_compatible_maps]
    rfl
  have hPQ : map (algebraMap O K) (P * Q) = C (a * b) * gram_form_eq_quadratic_of_sum e c := by
    rw [map_mul, hP, hQ, hFG, map_mul]
    ring
  have hab : a * b ∈ O := by
    have h1 := congrArg (fun p => p.coeff (e i)) hPQ
    simp only [coeff_map, coeff_C_mul, (coeff_supported_on_range he c).1 i] at h1
    apply O.mem_of_valuation_le_one
    have h2 := (O.valuation_le_one_iff _).mpr ((P * Q).coeff (e i)).prop
    rw [show (((P * Q).coeff (e i) : O) : K) = a * b * c i from h1, map_mul, hci, mul_one] at h2
    exact h2
  have hPQ' : P * Q = C (⟨a * b, hab⟩ : O) * gram_form_eq_quadratic_of_sum e fun j => (⟨c j, hc j⟩ : O) := by
    apply map_injective _ hinj
    rw [hPQ, (map (algebraMap O K)).map_mul, map_C, hW]
    rfl
  have exists_weighted_homogeneous_monic_relation : ∀ (R : MvPolynomial A O) (S : MvPolynomial A K), map (algebraMap O K) R = S →
      ∀ (a : K) (T : MvPolynomial A K), S = C a * T → (map ξ R).totalDegree ≤ T.totalDegree := by
    rintro R S rfl a T hT
    calc (map ξ R).totalDegree ≤ R.totalDegree := Finset.sup_mono (support_map_subset ξ R)
      _ = (map (algebraMap O K) R).totalDegree := by simp only [totalDegree, support_map_of_injective _ hinj]
      _ ≤ T.totalDegree := by
        rw [hT]
        exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add])
  have eva_108 : ∀ (R : MvPolynomial A O) (γ : A →₀ ℕ), R.coeff γ = 1 → map ξ R ≠ 0 := by
    intro R γ hR h
    have h1 := congrArg (fun p => p.coeff γ) h
    simp [coeff_map, hR] at h1
  have is_unit_of_matrix_base_change : map ξ P * map ξ Q = C (ξ ⟨a * b, hab⟩) * gram_form_eq_quadratic_of_sum e c' := by
    rw [← map_mul, hPQ', map_mul, map_C, base_change_of_compatible_maps]
    congr 2
    funext j
    exact hcc j
  have hu : ξ ⟨a * b, hab⟩ ≠ 0 := by
    intro hu
    apply mul_ne_zero (eva_108 P α hPα) (eva_108 Q β h_loc_9206)
    rw [is_unit_of_matrix_base_change, hu, C_0, zero_mul]
  refine ⟨map ξ P, map ξ Q, exists_weighted_homogeneous_monic_relation P _ hP a F rfl, exists_weighted_homogeneous_monic_relation Q _ hQ b G rfl, ?_⟩
  rw [is_unit_of_matrix_base_change]
  exact associated_unit_mul_left _ _ (hu.isUnit.map C)

theorem irreducible_of_degree_specialization [IsAlgClosed Ω] {e : ν → (A →₀ ℕ)} (he : e.Injective) {c : ν → K} {c' : ν → Ω} (h : eval_eq_zero_of_mapped_theta_vanishing k c ≤ eval_eq_zero_of_mapped_theta_vanishing k c')
    (hd : (gram_form_eq_quadratic_of_sum e c).totalDegree ≤ (gram_form_eq_quadratic_of_sum e c').totalDegree) (hi : Irreducible (gram_form_eq_quadratic_of_sum e c')) : Irreducible (gram_form_eq_quadratic_of_sum e c) := by
  obtain ⟨O, -, hx, ξ, -, h_loc_14106, hξ⟩ := exists_alg_closed_valuation_extension h
  have key : ∀ {F G : MvPolynomial A K}, gram_form_eq_quadratic_of_sum e c = F * G →
      ∃ F' G' : MvPolynomial A Ω, F'.totalDegree ≤ F.totalDegree ∧ G'.totalDegree ≤ G.totalDegree ∧
        Irreducible (F' * G') ∧ (gram_form_eq_quadratic_of_sum e c').totalDegree ≤ F'.totalDegree + G'.totalDegree := by
    intro F G hFG
    obtain ⟨F', G', hF', hG', ⟨w, hw⟩⟩ := nonvanishing_coordinate_specialization ξ hξ he hx h_loc_14106 hi.ne_zero hFG
    refine ⟨F', G', hF', hG', (Associated.irreducible_iff ⟨w, hw⟩).mpr hi, ?_⟩
    rw [← hw]
    calc (F' * G' * w).totalDegree ≤ (F' * G').totalDegree + (w : MvPolynomial A Ω).totalDegree := totalDegree_mul _ _
      _ = (F' * G').totalDegree := by
        rw [(is_unit_iff_total_degree_zero w.ne_zero).mp w.isUnit, add_zero]
      _ ≤ F'.totalDegree + G'.totalDegree := totalDegree_mul _ _
  have hpos : (gram_form_eq_quadratic_of_sum e c').totalDegree ≠ 0 := fun hz =>
    hi.not_isUnit ((is_unit_iff_total_degree_zero hi.ne_zero).mpr hz)
  have hle : (gram_form_eq_quadratic_of_sum e c').totalDegree ≤ (gram_form_eq_quadratic_of_sum e c).totalDegree := by
    obtain ⟨F', G', hF', hG', -, h'⟩ := key (mul_one (gram_form_eq_quadratic_of_sum e c)).symm
    rw [totalDegree_one] at hG'
    omega
  have eq_zero_of_rat_mul_integral : gram_form_eq_quadratic_of_sum e c ≠ 0 := fun h0 => hpos (by rw [h0, totalDegree_zero] at hle; omega)
  refine ⟨fun hu => hpos (by rw [(is_unit_iff_total_degree_zero eq_zero_of_rat_mul_integral).mp hu] at hle; omega), ?_⟩
  intro F G hFG
  have hF : F ≠ 0 := fun h0 => eq_zero_of_rat_mul_integral (by rw [hFG, h0, zero_mul])
  have hG : G ≠ 0 := fun h0 => eq_zero_of_rat_mul_integral (by rw [hFG, h0, mul_zero])
  have hsum : (gram_form_eq_quadratic_of_sum e c).totalDegree = F.totalDegree + G.totalDegree := by
    rw [hFG, totalDegree_mul_of_isDomain hF hG]
  obtain ⟨F', G', hF', hG', hirr, h'⟩ := key hFG
  have h_ne_zero_224 : F' ≠ 0 := fun h0 => hirr.ne_zero (by rw [h0, zero_mul])
  have h_ne_zero_454 : G' ≠ 0 := fun h0 => hirr.ne_zero (by rw [h0, mul_zero])
  rcases hirr.isUnit_or_isUnit rfl with hu | hu
  · rw [(is_unit_iff_total_degree_zero h_ne_zero_224).mp hu] at h'
    exact Or.inl ((is_unit_iff_total_degree_zero hF).mpr (by omega))
  · rw [(is_unit_iff_total_degree_zero h_ne_zero_454).mp hu] at h'
    exact Or.inr ((is_unit_iff_total_degree_zero hG).mpr (by omega))
theorem exists_denominator_mem_algebra_adjoin {S : Set Ω} {x : Ω} (hx : x ∈ adjoin k S) :
    ∃ b ∈ Algebra.adjoin k S, b ≠ 0 ∧ b * x ∈ Algebra.adjoin k S := by
  obtain ⟨r, hr, b, hb, rfl⟩ := mem_adjoin_iff_div.1 hx
  by_cases h0 : b = 0
  · exact ⟨1, Subalgebra.one_mem _, one_ne_zero, by simp [h0]⟩
  · exact ⟨b, hb, h0, by rwa [mul_div_cancel₀ _ h0]⟩
theorem exists_common_aeval_denominator_1 {c : ν → Ω} {q : σ → Ω} (h : ∀ s, q s ∈ adjoin k (Set.range c)) :
    ∃ (P : σ → MvPolynomial ν k) (t : Ω), t ≠ 0 ∧ t • q = fun s => aeval c (P s) := by
  classical
  choose b hb analytic_polynomial_condition_of_special_linear hbq using fun s => exists_denominator_mem_algebra_adjoin (h s)
  have hmem : ∀ s, (∏ i, b i) * q s ∈ (aeval (R := k) c).range := by
    intro s
    rw [← Algebra.adjoin_range_eq_range_aeval, ← Finset.mul_prod_erase Finset.univ b (Finset.mem_univ s),
      mul_comm (b s), mul_assoc]
    exact Subalgebra.mul_mem _ (Subalgebra.prod_mem _ fun i _ => hb i) (hbq s)
  choose P hP using fun s => (AlgHom.mem_range (φ := aeval (R := k) c)).1 (hmem s)
  exact ⟨P, ∏ i, b i, Finset.prod_ne_zero_iff.2 fun i _ => analytic_polynomial_condition_of_special_linear i, funext fun s => (hP s).symm⟩
theorem lift_relation_from_minors {R J : Type} [CommRing R] [IsDomain R] [Fintype J] [DecidableEq J]
    {r : ℕ} (v : J → Fin (r + 1) → R) (j₀ : J) (degree_budget : v j₀ 0 ≠ 0) (l' : {j // j ≠ j₀} → R)
    (hl' : l' ≠ 0) (hrel : ∀ i : Fin r, ∑ j, l' j * (v j₀ 0 * v j i.succ - v j 0 * v j₀ i.succ) = 0) :
    (fun j => if h : j = j₀ then -∑ j', l' j' * v j' 0 else v j₀ 0 * l' ⟨j, h⟩) ≠ 0 ∧
      ∀ i, ∑ j, (if h : j = j₀ then -∑ j', l' j' * v j' 0 else v j₀ 0 * l' ⟨j, h⟩) * v j i = 0 := by
  refine ⟨fun h => hl' (funext fun j => ?_), fun i => ?_⟩
  · have hj := congrFun h j
    simp only [dite_eq_right j.2, Pi.zero_apply] at hj
    exact (mul_eq_zero.mp hj).resolve_left degree_budget
  · rw [Fintype.sum_eq_add_sum_subtype_ne _ j₀, dite_eq_left rfl]
    have hs : ∀ s, ∑ j : {j // j ≠ j₀},
        (if h : (j : J) = j₀ then -∑ j', l' j' * v j' 0 else v j₀ 0 * l' ⟨j, h⟩) * v j s =
          v j₀ 0 * ∑ j, l' j * v j s := fun s => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [dite_eq_right j.2]; ring
    rw [hs]
    refine Fin.cases ?_ (fun i => ?_) i
    · ring
    · have hi := hrel i
      have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∑ j, l' j * (v j₀ 0 * v j i.succ - v j 0 * v j₀ i.succ) =
          v j₀ 0 * ∑ j, l' j * v j i.succ - (∑ j, l' j * v j 0) * v j₀ i.succ := by
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [parabolic_lie_automorphism_exp_of_nilpotent_ad] at hi
      linear_combination hi

theorem exists_bounded_degree_kernel_vector (r e : ℕ) : ∃ B, ∀ (E τ J : Type) [Field E] [Fintype J] (v : J → Fin r → MvPolynomial τ E),
    r < Fintype.card J → (∀ j i, (v j i).totalDegree ≤ e) →
      ∃ l : J → MvPolynomial τ E, l ≠ 0 ∧ (∀ j, (l j).totalDegree ≤ B) ∧ ∀ i, ∑ j, l j * v j i = 0  := by
  induction r generalizing e with
  | zero =>
    refine ⟨0, fun E τ J _ _ v blo_104 _ => ?_⟩
    classical
    obtain ⟨j₀⟩ : Nonempty J := Fintype.card_pos_iff.mp blo_104
    refine ⟨fun j => if j = j₀ then 1 else 0, fun h => by simpa using congrFun h j₀,
      fun j => ?_, fun i => i.elim0⟩
    simp only
    split_ifs <;> simp
  | succ r ih =>
    obtain ⟨B, hB⟩ := ih (2 * e)
    refine ⟨B + e, fun E τ J _ _ v blo_104 wed_100 => ?_⟩
    classical
    by_cases h0 : ∀ j, v j 0 = 0
    · obtain ⟨l, hl, exists_weighted_homogeneous_monic_relation, hrel⟩ := hB E τ J (fun j i => v j i.succ) (by omega)
        (fun j i => (wed_100 j i.succ).trans (by omega))
      refine ⟨l, hl, fun j => (exists_weighted_homogeneous_monic_relation j).trans (by omega), fun i => Fin.cases ?_ (fun i => hrel i) i⟩
      simp [h0]
    · push Not at h0
      obtain ⟨j₀, degree_budget⟩ := h0
      have hcard : r < Fintype.card {j // j ≠ j₀} := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
        omega
      obtain ⟨l', hl', exists_weighted_homogeneous_monic_relation, hrel⟩ := hB E τ {j // j ≠ j₀}
        (fun j i => v j₀ 0 * v j i.succ - v j 0 * v j₀ i.succ) hcard fun j i => by
          refine (totalDegree_sub _ _).trans (max_le ?_ ?_) <;>
          · refine (totalDegree_mul _ _).trans ?_
            have := wed_100 j₀ 0
            have := wed_100 j₀ i.succ
            have := wed_100 j 0
            have := wed_100 j i.succ
            omega
      obtain ⟨eva_108, hsum⟩ := lift_relation_from_minors v j₀ degree_budget l' hl' hrel
      refine ⟨_, eva_108, fun j => ?_, hsum⟩
      split_ifs with h
      · rw [totalDegree_neg]
        refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
        refine (totalDegree_mul _ _).trans ?_
        have := exists_weighted_homogeneous_monic_relation j
        have := wed_100 j 0
        omega
      · refine (totalDegree_mul _ _).trans ?_
        have := exists_weighted_homogeneous_monic_relation ⟨j, h⟩
        have := wed_100 j₀ 0
        omega
theorem exists_separating_linear_forms_of_rank_le {E L : Type} [Field E] [Field L] [Algebra E L] {r : ℕ}
    (V : Submodule E L) (hV : Module.rank E V ≤ r) :
    ∃ θ : Fin r → (L →ₗ[E] E), ∀ x ∈ V, (∀ i, θ i x = 0) → x = 0 := by
  have hfin : Module.Finite E V :=
    Module.rank_lt_aleph0_iff.1 (hV.trans_lt (Cardinal.natCast_lt_aleph0))
  have hn : Module.finrank E V ≤ r := Module.finrank_le_of_rank_le hV
  let b := Module.finBasis E V
  let φ : V →ₗ[E] (Fin r → E) := LinearMap.pi fun i =>
    if h : (i : ℕ) < Module.finrank E V then b.coord ⟨i, h⟩ else 0
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend φ
  refine ⟨fun i => LinearMap.proj i ∘ₗ ψ, fun x hx h0 => ?_⟩
  have hφ : ∀ i, φ ⟨x, hx⟩ i = 0 := fun i => by
    have := congrArg (fun f => f ⟨x, hx⟩ i) hψ
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.subtype_apply] at this
    rw [← this]
    exact h0 i
  have h_loc_10914 : b.repr ⟨x, hx⟩ = 0 := by
    ext j
    have := hφ (Fin.castLE hn j)
    simp only [φ, LinearMap.pi_apply, Fin.val_castLE, j.isLt, dite_true, Module.Basis.coord_apply] at this
    simpa using this
  have : (⟨x, hx⟩ : V) = 0 := b.repr.injective (by rw [h_loc_10914, map_zero])
  simpa using congrArg Subtype.val this

theorem exists_polynomial_apply_linear_map_coeff {E L τ : Type} [Field E] [Field L] [Algebra E L]
    (θ : L →ₗ[E] E) (g : MvPolynomial τ L) :
    ∃ p : MvPolynomial τ E, ∀ α, p.coeff α = θ (g.coeff α) := by
  classical
  refine ⟨∑ α ∈ g.support, monomial α (θ (g.coeff α)), fun α => ?_⟩
  rw [coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.1 h, map_zero]

theorem linear_map_coeff_map_mul {E L τ : Type} [Field E] [Field L] [Algebra E L]
    (θ : L →ₗ[E] E) (P : MvPolynomial τ E) {g : MvPolynomial τ L} {p : MvPolynomial τ E}
    (hp : ∀ α, p.coeff α = θ (g.coeff α)) (γ : τ →₀ ℕ) :
    θ ((map (algebraMap E L) P * g).coeff γ) = (P * p).coeff γ := by
  classical
  rw [coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coeff_map, hp, ← Algebra.smul_def, map_smul, smul_eq_mul]

theorem coeff_map_mul_mem_submodule {E L τ : Type} [Field E] [Field L] [Algebra E L]
    {V : Submodule E L} (P : MvPolynomial τ E) {g : MvPolynomial τ L} (hg : ∀ α, g.coeff α ∈ V)
    (γ : τ →₀ ℕ) : (map (algebraMap E L) P * g).coeff γ ∈ V := by
  classical
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun x _ => ?_
  rw [coeff_map, ← Algebra.smul_def]
  exact V.smul_mem _ (hg _)

theorem bounded_relation_of_coefficient_rank (r e : ℕ) : ∃ B, ∀ (E L τ J : Type) [Field E] [Field L] [Algebra E L] [Fintype J] (V : Submodule E L)
    (g : J → MvPolynomial τ L), Module.rank E V ≤ r → r < Fintype.card J → (∀ j, (g j).totalDegree ≤ e) →
      (∀ j α, (g j).coeff α ∈ V) → ∃ l : J → MvPolynomial τ E, l ≠ 0 ∧ (∀ j, (l j).totalDegree ≤ B) ∧
        ∑ j, map (algebraMap E L) (l j) * g j = 0 := by
  obtain ⟨B, hB⟩ := exists_bounded_degree_kernel_vector r e
  refine ⟨B, fun E L τ J _ _ _ _ V g hV blo_104 hg hgV => ?_⟩
  obtain ⟨θ, hθ⟩ := exists_separating_linear_forms_of_rank_le V hV
  choose p hp using fun j i => exists_polynomial_apply_linear_map_coeff (θ i) (g j)
  have exists_weighted_homogeneous_monic_relation : ∀ j i, (p j i).totalDegree ≤ e := fun j i => by
    refine Finset.sup_le fun α hα => (le_totalDegree ?_).trans (hg j)
    rw [mem_support_iff, hp] at hα
    rw [mem_support_iff]
    intro h
    exact hα (by rw [h, map_zero])
  obtain ⟨l, hlo_200, hle_127, hl⟩ := hB E τ J p blo_104 exists_weighted_homogeneous_monic_relation
  refine ⟨l, hlo_200, hle_127, ?_⟩
  refine MvPolynomial.ext _ _ fun γ => ?_
  rw [show (0 : MvPolynomial τ L).coeff γ = 0 by simp]
  refine hθ _ ?_ fun i => ?_
  · rw [coeff_sum]
    exact Submodule.sum_mem _ fun j _ => coeff_map_mul_mem_submodule (l j) (hgV j) γ
  · have := congrArg (fun q => q.coeff γ) (hl i)
    simp only [coeff_sum] at this
    rw [show (0 : MvPolynomial τ E).coeff γ = 0 by simp] at this
    rw [coeff_sum, map_sum]
    simp_rw [linear_map_coeff_map_mul (θ i) _ (hp _ i)]
    exact this
theorem exists_box_of_factorial_bound_ne (β m : ℕ) : ∃ f, (β * ((m + 1) * f) + m).choose m < (f + 1) ^ (m + 1) := by
  refine ⟨(β * (m + 1) + m + 1) ^ m, ?_⟩
  have hf : 1 ≤ (β * (m + 1) + m + 1) ^ m := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hle : β * ((m + 1) * (β * (m + 1) + m + 1) ^ m) + m ≤
      (β * (m + 1) + m + 1) * (β * (m + 1) + m + 1) ^ m := by
    nlinarith
  calc (β * ((m + 1) * (β * (m + 1) + m + 1) ^ m) + m).choose m
      ≤ (β * ((m + 1) * (β * (m + 1) + m + 1) ^ m) + m) ^ m := Nat.choose_le_pow _ _
    _ ≤ ((β * (m + 1) + m + 1) * (β * (m + 1) + m + 1) ^ m) ^ m := Nat.pow_le_pow_left hle _
    _ = ((β * (m + 1) + m + 1) ^ m) ^ (m + 1) := by
      rw [← pow_succ', ← pow_mul, ← pow_mul, Nat.mul_comm m (m + 1)]
    _ < ((β * (m + 1) + m + 1) ^ m + 1) ^ (m + 1) :=
      Nat.pow_lt_pow_left (Nat.lt_succ_self _) (Nat.succ_ne_zero _)
theorem homogeneous_coeff_mul {τ υ R : Type} [CommRing R]
    {G H : MvPolynomial τ (MvPolynomial υ R)} {d d' : ℕ} (hG : ∀ α, (G.coeff α).IsHomogeneous d)
    (hH : ∀ α, (H.coeff α).IsHomogeneous d') (α : τ →₀ ℕ) : ((G * H).coeff α).IsHomogeneous (d + d') := by
  classical
  rw [coeff_mul]
  exact IsHomogeneous.sum _ _ _ fun x _ => (hG _).mul (hH _)

theorem homogeneous_coeff_prod {τ υ R κ : Type} [CommRing R] (s : Finset κ)
    (F : κ → MvPolynomial τ (MvPolynomial υ R)) {d : ℕ} (hF : ∀ b ∈ s, ∀ α, ((F b).coeff α).IsHomogeneous d)
    (α : τ →₀ ℕ) : ((∏ b ∈ s, F b).coeff α).IsHomogeneous (s.card * d) := by
  classical
  induction s using Finset.induction_on generalizing α with
  | empty =>
    rw [Finset.prod_empty, Finset.card_empty, zero_mul, coeff_one]
    split_ifs
    · exact isHomogeneous_one _ _
    · exact isHomogeneous_zero _ _ _
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.card_insert_of_notMem hb, add_mul, one_mul, add_comm]
    exact homogeneous_coeff_mul (hF b (Finset.mem_insert_self b s))
      (ih fun b' h => hF b' (Finset.mem_insert_of_mem h)) α

theorem homogeneous_coeff_pow {τ υ R : Type} [CommRing R] {G : MvPolynomial τ (MvPolynomial υ R)}
    {d : ℕ} (hG : ∀ α, (G.coeff α).IsHomogeneous d) (n : ℕ) (α : τ →₀ ℕ) :
    ((G ^ n).coeff α).IsHomogeneous (n * d) := by
  rw [← Finset.card_range n, ← Finset.prod_const]
  exact homogeneous_coeff_prod _ _ (fun _ _ => hG) α

theorem rename_sum_nonzero {R ι : Type} [CommRing R] [DecidableEq ι] {m f : ℕ} (j : ι)
    {q : (Fin (m + 1) → Fin (f + 1)) → MvPolynomial (Fin (m + 1) × {i // i ≠ j}) R} (hq : q ≠ 0) :
    ∑ γ, rename (fun p : Fin (m + 1) × {i // i ≠ j} => (p.1, (p.2 : ι))) (q γ) *
      ∏ a, X (a, j) ^ (γ a : ℕ) ≠ 0 := by
  classical
  obtain ⟨γ₀, h_loc_18427⟩ := Function.ne_iff.mp hq
  let g : Fin (m + 1) × ι → MvPolynomial (Fin (m + 1)) (MvPolynomial (Fin (m + 1) × {i // i ≠ j}) R) :=
    fun p => if h : p.2 = j then X p.1 else C (X (p.1, ⟨p.2, h⟩))
  have hC : ∀ r : MvPolynomial (Fin (m + 1) × {i // i ≠ j}) R,
      aeval (fun t => (C (X t) : MvPolynomial (Fin (m + 1)) (MvPolynomial (Fin (m + 1) × {i // i ≠ j}) R))) r =
        C r := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C r => simp [MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
    | add p q hp hq => simp [hp, hq]
    | mul_X p n hp => simp [hp]
  have hg : g ∘ (fun p : Fin (m + 1) × {i // i ≠ j} => (p.1, (p.2 : ι))) = fun t => C (X t) := by
    funext t
    simp [g, t.2.2]
  let s : (Fin (m + 1) → Fin (f + 1)) → Fin (m + 1) →₀ ℕ := fun γ => Finsupp.equivFunOnFinite.symm fun a => (γ a : ℕ)
  have hs : Function.Injective s := by
    intro γ γ' h
    funext a
    exact Fin.val_injective (by simpa [s] using DFunLike.congr_fun h a)
  have hφ : ∀ γ, aeval g (rename (fun p : Fin (m + 1) × {i // i ≠ j} => (p.1, (p.2 : ι))) (q γ) *
      ∏ a, X (a, j) ^ (γ a : ℕ)) = monomial (s γ) (q γ) := by
    intro γ
    rw [map_mul, aeval_rename, hg, hC, map_prod, monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [g, s]
  intro h
  apply h_loc_18427
  have := congrArg (fun P => (aeval g P).coeff (s γ₀)) h
  simp only [map_sum, hφ, coeff_sum, coeff_monomial, hs.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
  simpa using this

theorem exists_polynomial_of_rank_bound [Infinite k] (β m : ℕ) : ∃ B, ∀ (E : IntermediateField k Ω) (w : ι → Ω), w ≠ 0 →
    (∀ e, Module.rank E (Submodule.span E {a | ∃ P : MvPolynomial ι k, P.IsHomogeneous e ∧ a = aeval w P}) ≤
      ((β * e + m).choose m : ℕ)) → ∃ P : MvPolynomial (Fin (m + 1) × ι) Ω, P ≠ 0 ∧ P.totalDegree ≤ B ∧
        (∀ α, P.coeff α ∈ E) ∧ padic_matrix_polynomial_condition w P := by
  classical
  obtain ⟨f, hf⟩ := exists_box_of_factorial_bound_ne β m
  obtain ⟨B, hB⟩ := bounded_relation_of_coefficient_rank ((β * ((m + 1) * f) + m).choose m) ((m + 1) * f)
  refine ⟨B + (m + 1) * f, fun E w hw hV => ?_⟩
  have : Infinite Ω := Infinite.of_injective _ (algebraMap k Ω).injective
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
  let emb : Fin (m + 1) × {i // i ≠ j} → Fin (m + 1) × ι := fun p => (p.1, (p.2 : ι))
  let L : Fin (m + 1) → MvPolynomial (Fin (m + 1) × {i // i ≠ j}) (MvPolynomial ι k) :=
    fun a => -∑ i : {i // i ≠ j}, C (X (i : ι)) * X (a, i)
  let G : (Fin (m + 1) → Fin (f + 1)) → MvPolynomial (Fin (m + 1) × {i // i ≠ j}) (MvPolynomial ι k) :=
    fun γ => ∏ a, L a ^ (γ a : ℕ) * C (X j) ^ (f - γ a)
  have h_loc_13903 : ∀ a, (L a).totalDegree ≤ 1 := by
    intro a
    rw [totalDegree_neg]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => (totalDegree_mul _ _).trans ?_)
    rw [totalDegree_X, totalDegree_C]
  have h_loc_25219 : ∀ a α, ((L a).coeff α).IsHomogeneous 1 := by
    intro a α
    simp only [L, coeff_neg, coeff_sum]
    refine (IsHomogeneous.sum _ _ _ fun i _ => ?_).neg
    rw [coeff_C_mul, coeff_X]
    split_ifs
    · rw [mul_one]
      exact isHomogeneous_X _ _
    · rw [mul_zero]
      exact isHomogeneous_zero _ _ _
  have h_le_3895 : ∀ α, ((C (X j) : MvPolynomial (Fin (m + 1) × {i // i ≠ j}) (MvPolynomial ι k)).coeff α).IsHomogeneous 1 := by
    intro α
    rw [coeff_C]
    split_ifs
    · exact isHomogeneous_X _ _
    · exact isHomogeneous_zero _ _ _
  have h_loc_19712 : ∀ γ, (G γ).totalDegree ≤ (m + 1) * f := by
    intro γ
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ a, (L a ^ (γ a : ℕ) * C (X j) ^ (f - γ a)).totalDegree ≤ ∑ _a : Fin (m + 1), f := by
          refine Finset.sum_le_sum fun a _ => (totalDegree_mul _ _).trans ?_
          rw [← C_pow, totalDegree_C, add_zero]
          exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ (h_loc_13903 a)).trans (by rw [mul_one]; exact Fin.is_le _))
      _ = (m + 1) * f := by simp
  have h_loc_23757 : ∀ γ α, ((G γ).coeff α).IsHomogeneous ((m + 1) * f) := by
    intro γ α
    have h := homogeneous_coeff_prod Finset.univ
      (fun a => L a ^ (γ a : ℕ) * C (X j) ^ (f - γ a)) (d := f) (fun a _ β => by
        have h := homogeneous_coeff_mul (homogeneous_coeff_pow (h_loc_25219 a) (γ a))
          (homogeneous_coeff_pow h_le_3895 (f - γ a)) β
        rwa [mul_one, mul_one, Nat.add_sub_cancel' (Fin.is_le _)] at h) α
    simpa using h
  have hcard : (β * ((m + 1) * f) + m).choose m < Fintype.card (Fin (m + 1) → Fin (f + 1)) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact hf
  have hgd : ∀ γ, (map (aeval w).toRingHom (G γ)).totalDegree ≤ (m + 1) * f :=
    fun γ => (Finset.sup_mono (support_map_subset _ _)).trans (h_loc_19712 γ)
  have mem_bot_of_is_algebraic : ∀ γ α, (map (aeval w).toRingHom (G γ)).coeff α ∈
      Submodule.span E {a | ∃ P : MvPolynomial ι k, P.IsHomogeneous ((m + 1) * f) ∧ a = aeval w P} := by
    intro γ α
    rw [coeff_map]
    exact Submodule.subset_span ⟨_, h_loc_23757 γ α, rfl⟩
  obtain ⟨l, hlo_200, hle_127, hl⟩ := hB E Ω (Fin (m + 1) × {i // i ≠ j}) (Fin (m + 1) → Fin (f + 1)) _
    (fun γ => map (aeval w).toRingHom (G γ)) (hV _) hcard hgd mem_bot_of_is_algebraic
  let Q : MvPolynomial (Fin (m + 1) × ι) E := ∑ γ, rename emb (l γ) * ∏ a, X (a, j) ^ (γ a : ℕ)
  refine ⟨map (algebraMap E Ω) Q, ?_, ?_, fun α => ?_, polynomial_condition_of_vanishing fun u hu => ?_⟩
  · exact fun h => rename_sum_nonzero j hlo_200
      ((map_injective _ (algebraMap E Ω).injective) (h.trans (map_zero _).symm))
  · refine (Finset.sup_mono (support_map_subset _ _)).trans ((totalDegree_finsetSum _ _).trans
      (Finset.sup_le fun γ _ => (totalDegree_mul _ _).trans (add_le_add ((totalDegree_rename_le _ _).trans (hle_127 γ))
        ((totalDegree_finsetProd _ _).trans ?_))))
    simpa [totalDegree_X_pow] using Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => Fin.is_le (γ a)
  · rw [coeff_map]
    exact (Q.coeff α).2
  · have wed_100 : ∀ a, -∑ i : {i // i ≠ j}, w i * u (a, i) = u (a, j) * w j := by
      intro a
      have h := hu a
      rw [Fintype.sum_eq_add_sum_subtype_ne _ j] at h
      simp_rw [mul_comm (w _)]
      linear_combination -h
    have e1 : eval u (map (algebraMap E Ω) Q) =
        ∑ γ, eval (u ∘ emb) (map (algebraMap E Ω) (l γ)) * ∏ a, u (a, j) ^ (γ a : ℕ) := by
      simp [Q, map_rename, eval_rename]
    have e2 : ∀ γ, eval (u ∘ emb) (map (aeval w).toRingHom (G γ)) =
        (∏ a, u (a, j) ^ (γ a : ℕ)) * w j ^ ((m + 1) * f) := by
      intro γ
      simp only [G, L, emb, map_prod, map_mul, map_pow, map_neg, map_sum, map_C, map_X, eval_X, eval_C,
        Function.comp_apply]
      simp_rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, wed_100]
      rw [Finset.prod_congr rfl fun a _ => show (u (a, j) * w j) ^ (γ a : ℕ) * w j ^ (f - γ a) =
          u (a, j) ^ (γ a : ℕ) * w j ^ f by
        rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' (Fin.is_le _)],
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm f]
    rw [← mul_left_inj' (pow_ne_zero ((m + 1) * f) hj), zero_mul, e1, Finset.sum_mul, ← map_zero (eval (u ∘ emb)),
      ← hl, map_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [map_mul, e2, mul_assoc]

end
end ValuedFieldExtensions_6.ValuationExtension_4
