import P.ExistsUniformModelThreshold_M90124

open MvPolynomial Finsupp
noncomputable section
namespace w_arith.MultivariatePolynomialCoefficients

section Box

variable {φ B : Type} [Fintype φ] [CommRing B] (a : φ → ℕ)

private def exponent_of_bounded_index (i : (v : φ) → Fin (a v)) : φ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v => (i v : ℕ)

private lemma bounded_exponent_apply (i : (v : φ) → Fin (a v)) (v : φ) : exponent_of_bounded_index a i v = i v := by
  simp [exponent_of_bounded_index]

private lemma bounded_exponent_injective : Function.Injective (exponent_of_bounded_index a) := fun i j h =>
  funext fun v => Fin.ext <| by rw [← bounded_exponent_apply a i v, ← bounded_exponent_apply a j v, h]

private lemma coeff_sum_bounded_monomials [DecidableEq φ] (c : ((v : φ) → Fin (a v)) → B)
    (j : (v : φ) → Fin (a v)) :
    (∑ i, monomial (exponent_of_bounded_index a i) (c i)).coeff (exponent_of_bounded_index a j) = c j := by
  rw [coeff_sum]
  simp only [coeff_monomial, (bounded_exponent_injective a).eq_iff]
  simp

private lemma coeff_eq_zero_outside_box [DecidableEq φ] (c : ((v : φ) → Fin (a v)) → B) {m : φ →₀ ℕ}
    (hm : ¬ ∀ v, m v < a v) : (∑ i, monomial (exponent_of_bounded_index a i) (c i)).coeff m = 0 := by
  rw [coeff_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [coeff_monomial, ite_eq_right_iff]
  rintro rfl
  exact absurd (fun v => by rw [bounded_exponent_apply]; exact (i v).isLt) hm

private lemma sum_bounded_monomials_eq_self [DecidableEq φ] {R : MvPolynomial φ B}
    (hR : ∀ β ∈ R.support, ∀ v, β v < a v) :
    ∑ i, monomial (exponent_of_bounded_index a i) (R.coeff (exponent_of_bounded_index a i)) = R := by
  ext m
  by_cases hm : ∀ v, m v < a v
  · have : m = exponent_of_bounded_index a fun v => ⟨m v, hm v⟩ := by ext v; rw [bounded_exponent_apply]
    rw [this, coeff_sum_bounded_monomials]
  · rw [coeff_eq_zero_outside_box a _ hm]
    exact (MvPolynomial.notMem_support_iff.mp fun h => hm (hR m h)).symm

variable (G : φ → MvPolynomial φ B)

private def valuation_membership_polynomial_degree_condition : Prop :=
  ∀ F : MvPolynomial φ B, ∃! R : MvPolynomial φ B,
    (∀ β ∈ R.support, ∀ v, β v < a v) ∧ F - R ∈ Ideal.span (Set.range G)

private lemma quotient_linear_combination_eq [DecidableEq φ] (c : ((v : φ) → Fin (a v)) → B) :
    Fintype.linearCombination B
        (fun i => Ideal.Quotient.mk (Ideal.span (Set.range G)) (monomial (exponent_of_bounded_index a i) (1 : B))) c =
      Ideal.Quotient.mk _ (∑ i, monomial (exponent_of_bounded_index a i) (c i)) := by
  rw [Fintype.linearCombination_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, ← Ideal.Quotient.mk_algebraMap, ← map_mul, algebraMap_eq, C_mul_monomial,
      mul_one]

private def quotient_basis_equiv [DecidableEq φ] (hG : valuation_membership_polynomial_degree_condition a G) :
    (((v : φ) → Fin (a v)) → B) ≃ₗ[B] MvPolynomial φ B ⧸ Ideal.span (Set.range G) :=
  LinearEquiv.ofBijective
    (Fintype.linearCombination B fun i => Ideal.Quotient.mk _ (monomial (exponent_of_bounded_index a i) (1 : B))) <| by
    refine ⟨(injective_iff_map_eq_zero _).mpr fun c hc => ?_, fun y => ?_⟩
    · rw [quotient_linear_combination_eq, Ideal.Quotient.eq_zero_iff_mem] at hc
      have height_bound_scaled_monomial : ∀ β ∈ (∑ i, monomial (exponent_of_bounded_index a i) (c i)).support, ∀ v, β v < a v := fun β hβ => by
        by_contra h
        exact (MvPolynomial.mem_support_iff.mp hβ) (coeff_eq_zero_outside_box a c h)
      have hP : ∑ i, monomial (exponent_of_bounded_index a i) (c i) = 0 :=
        (hG _).unique ⟨height_bound_scaled_monomial, by rw [sub_self]; exact zero_mem _⟩
            ⟨fun β hβ => by simp at hβ, by rwa [sub_zero]⟩
      funext i
      rw [← coeff_sum_bounded_monomials a c i, hP, Pi.zero_apply]
      rfl
    · obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨R, ⟨hR, hne_107⟩, -⟩ := hG F
      exact ⟨fun i => R.coeff (exponent_of_bounded_index a i), by
        rw [quotient_linear_combination_eq, sum_bounded_monomials_eq_self a hR]; exact (Ideal.Quotient.eq.mpr hne_107).symm⟩

private lemma quotient_expansion_eq_mk_sum [DecidableEq φ] (hG : valuation_membership_polynomial_degree_condition a G)
    (c : ((v : φ) → Fin (a v)) → B) :
    quotient_basis_equiv a G hG c = Ideal.Quotient.mk _ (∑ i, monomial (exponent_of_bounded_index a i) (c i)) :=
  quotient_linear_combination_eq a G c

private def quotient_monomial_basis [DecidableEq φ] (hG : valuation_membership_polynomial_degree_condition a G) :
    Module.Basis ((v : φ) → Fin (a v)) B (MvPolynomial φ B ⧸ Ideal.span (Set.range G)) :=
  Module.Basis.ofEquivFun (quotient_basis_equiv a G hG).symm

private lemma quotient_basis_apply_eq_monomial [DecidableEq φ] (hG : valuation_membership_polynomial_degree_condition a G)
    (i : (v : φ) → Fin (a v)) :
    quotient_monomial_basis a G hG i = Ideal.Quotient.mk _ (monomial (exponent_of_bounded_index a i) (1 : B)) := by
  simp only [quotient_monomial_basis, Module.Basis.coe_ofEquivFun, LinearEquiv.symm_symm]
  rw [quotient_expansion_eq_mk_sum]
  congr 1
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, map_zero]) (by simp),
      Pi.single_eq_same]

private lemma quotient_basis_repr_monomial [DecidableEq φ] (hG : valuation_membership_polynomial_degree_condition a G) {F R : MvPolynomial φ B}
    (hR : ∀ β ∈ R.support, ∀ v, β v < a v) (hne_107 : F - R ∈ Ideal.span (Set.range G))
    (i : (v : φ) → Fin (a v)) :
    (quotient_monomial_basis a G hG).repr (Ideal.Quotient.mk (Ideal.span (Set.range G)) F) i =
        R.coeff (exponent_of_bounded_index a i) := by
  have : Ideal.Quotient.mk (Ideal.span (Set.range G)) F =
      quotient_basis_equiv a G hG (fun i : (v : φ) → Fin (a v) => R.coeff (exponent_of_bounded_index a i)) := by
    rw [quotient_expansion_eq_mk_sum, sum_bounded_monomials_eq_self a hR]
    exact Ideal.Quotient.eq.mpr hne_107
  rw [quotient_monomial_basis, Module.Basis.ofEquivFun_repr_apply, this, LinearEquiv.symm_apply_apply]

end Box

section Weight

variable {σ K : Type} [Field K] (w : σ → ℕ)

private def polynomial_coefficient_bounds (c y : ℕ) (P : Polynomial (MvPolynomial σ K)) : Prop :=
  ∀ i, ∀ m ∈ (P.coeff i).support, weight w m + c ≤ y

private lemma polynomial_coefficient_bounds.exists_bounded_local_ideal_expansion (c y : ℕ) :
    polynomial_coefficient_bounds w c y (0 : Polynomial (MvPolynomial σ K)) := by
  intro i m hm
  simp at hm

private lemma polynomial_coefficient_bounds.tendsto_of_flat_valuation_transfer : polynomial_coefficient_bounds w 0 0 (1 : Polynomial (MvPolynomial σ K)) := by
  intro i m hm
  rw [Polynomial.coeff_one] at hm
  split_ifs at hm <;> simp_all

variable {w}

private lemma polynomial_coefficient_bounds.add {c y : ℕ} {P Q : Polynomial (MvPolynomial σ K)}
    (hP : polynomial_coefficient_bounds w c y P)
    (hQ : polynomial_coefficient_bounds w c y Q) : polynomial_coefficient_bounds w c y (P + Q) := by
  classical
  intro i m hm
  rw [Polynomial.coeff_add] at hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  exacts [hP i m h, hQ i m h]

private lemma polynomial_coefficient_bounds.mul {c₁ c₂ y₁ y₂ : ℕ} {P Q : Polynomial (MvPolynomial σ K)}
    (hP : polynomial_coefficient_bounds w c₁ y₁ P) (hQ : polynomial_coefficient_bounds w c₂ y₂ Q) :
        polynomial_coefficient_bounds w (c₁ + c₂) (y₁ + y₂) (P * Q) := by
  classical
  intro i m hm
  rw [Polynomial.coeff_mul] at hm
  obtain ⟨x, -, hx⟩ := Finset.mem_biUnion.mp (support_sum hm)
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hx)
  have h₁ := hP x.1 m₁ hm₁
  have h₂ := hQ x.2 m₂ hm₂
  rw [map_add]
  omega

private lemma polynomial_coefficient_bounds.unit_scaling_preserves_height_and_degree {c y : ℕ} {P : Polynomial (MvPolynomial σ K)} (s : ℤˣ)
    (hP : polynomial_coefficient_bounds w c y P) : polynomial_coefficient_bounds w c y (s • P) := by
  intro i m hm
  rw [Units.smul_def, Polynomial.coeff_smul] at hm
  exact hP i m (MvPolynomial.support_smul hm)

private lemma polynomial_coefficient_bounds.pol_100 {ι : Type} (s : Finset ι) {c y : ℕ}
    {P : ι → Polynomial (MvPolynomial σ K)}
    (h : ∀ j ∈ s, polynomial_coefficient_bounds w c y (P j)) : polynomial_coefficient_bounds w c y (∑ j ∈ s, P j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact polynomial_coefficient_bounds.exists_bounded_local_ideal_expansion w c y
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

private lemma polynomial_coefficient_bounds.witt_filtration_finset_prod {ι : Type} (s : Finset ι) {c y : ι → ℕ}
    {P : ι → Polynomial (MvPolynomial σ K)}
    (h : ∀ j ∈ s, polynomial_coefficient_bounds w (c j) (y j) (P j)) :
    polynomial_coefficient_bounds w (∑ j ∈ s, c j) (∑ j ∈ s, y j) (∏ j ∈ s, P j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using polynomial_coefficient_bounds.tendsto_of_flat_valuation_transfer w
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self j s)).mul (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

end Weight

section Shift

variable {σ φ K : Type} [Field K]

private lemma coeff_parameter_lift (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K))
    (Q : MvPolynomial σ K)
    (β : φ →₀ ℕ) : (exists_uniform_model_threshold τ Q).coeff β = Polynomial.C ((τ Q).coeff β) * Polynomial.X := by
  rw [exists_uniform_model_threshold, coeff_C_mul, coeff_map, mul_comm]

private lemma mem_coeff_support_of_nested_support {τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K)}
    {Q : MvPolynomial σ K} {β : φ →₀ ℕ} {i : ℕ} {m : σ →₀ ℕ}
    (hm : m ∈ (((exists_uniform_model_threshold τ Q).coeff β).coeff i).support) : m ∈ ((τ Q).coeff β).support := by
  rw [coeff_parameter_lift, Polynomial.coeff_C_mul_X] at hm
  split_ifs at hm
  · exact hm
  · simp at hm

end Shift

theorem polynomial_lifting_statement : polynomial_vanishing_of_elimination_and_factors_1 := by
  intro hU hW hD hM σ φ K _ _ _ _ w f τ U a γ g δ J hF hδ blo_104
  classical
  obtain ⟨f₀, hf₀, h, M, hh, hlc, h_loc_5485, h_mem_905⟩ := hM σ φ K w f τ U a γ g hF
  let G : φ → MvPolynomial φ (Polynomial (MvPolynomial σ K)) := fun v => X v ^ a v + exists_uniform_model_threshold τ (h v)
  have hwt : ∀ Q ∈ U, ∀ β i, ∀ m ∈ (((exists_uniform_model_threshold τ Q).coeff β).coeff i).support,
      weight w m + weight (w ∘ f) β ≤ γ :=
    fun Q hQ β i m hm => hF.shift.total Q γ (hF.weight_subgroup Q hQ) β m (mem_coeff_support_of_nested_support hm)
  have h_loc_8005 : polynomial_family_weight_condition (w ∘ f) a g G := by
    refine ⟨(Nat.zero_le γ).trans_lt hF.lt, fun v => ⟨hF.box v, fun β hβ => ?_⟩⟩
    have eva_108 : (exists_uniform_model_threshold τ (h v)).coeff β ≠ 0 := by
      simpa only [G, add_sub_cancel_left, MvPolynomial.mem_support_iff] using hβ
    obtain ⟨i, hi⟩ : ∃ i, ((exists_uniform_model_threshold τ (h v)).coeff β).coeff i ≠ 0 := by
      by_contra hc
      exact eva_108 (Polynomial.ext fun n => by rw [not_exists_not.mp hc n, Polynomial.coeff_zero])
    obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hi
    have := hwt _ (hh v) β i m (MvPolynomial.mem_support_iff.mpr hm)
    exact (le_add_self.trans this).trans_lt hF.lt
  have h_loc_2234 : ∀ v, nested_weight_condition w (w ∘ f) (G v) g := by
    intro v β i m hm
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Polynomial.coeff_add] at hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hX | hX
    · rw [coeff_X_pow] at hX
      split_ifs at hX with hβ
      · subst hβ
        rw [Polynomial.coeff_one] at hX
        split_ifs at hX
        · rw [MvPolynomial.support_one, Finset.mem_singleton] at hX
          rw [hX, map_zero, zero_add, weight_single, smul_eq_mul, Function.comp_apply, hF.box v]
        · simp at hX
      · simp at hX
    · exact (hwt _ (hh v) β i m hX).trans hF.lt.le
  have hG : valuation_membership_polynomial_degree_condition a G := hU φ _ (w ∘ f) a g G h_loc_8005
  let g₀ := exists_uniform_model_threshold τ f₀
  have h_loc_4252 : ∀ i : (v : φ) → Fin (a v), nested_weight_condition w (w ∘ f) (g₀ * monomial (exponent_of_bounded_index a i) 1)
      (γ + weight (w ∘ f) (exponent_of_bounded_index a i)) := by
    intro i β j m hm
    rw [coeff_mul_monomial'] at hm
    split_ifs at hm with hle
    · rw [mul_one] at hm
      have h₁ := hwt f₀ hf₀ _ j m hm
      have h₂ : weight (w ∘ f) β = weight (w ∘ f) (β - exponent_of_bounded_index a i) + weight (w ∘ f)
          (exponent_of_bounded_index a i) := by
        rw [← map_add, tsub_add_cancel_of_le hle]
      omega
    · simp at hm
  choose R h_arg_12448 h_mem_1190 h_loc_17074 using fun i : (v : φ) → Fin (a v) =>
    hW σ φ K w (w ∘ f) a g _ G (g₀ * monomial (exponent_of_bounded_index a i) 1) h_loc_8005 h_loc_2234 (h_loc_4252 i)
  let N := Algebra.norm (Polynomial (MvPolynomial σ K))
      (Ideal.Quotient.mk (Ideal.span (Set.range G)) g₀)
  have hentry : ∀ i' i, Algebra.leftMulMatrix (quotient_monomial_basis a G hG) (Ideal.Quotient.mk _ g₀) i' i =
      (R i).coeff (exponent_of_bounded_index a i') := by
    intro i' i
    rw [Algebra.leftMulMatrix_eq_repr_mul, quotient_basis_apply_eq_monomial, ← map_mul,
        quotient_basis_repr_monomial a G hG (h_arg_12448 i) (h_mem_1190 i)]
  have dif_105 : N = ∑ π : Equiv.Perm ((v : φ) → Fin (a v)),
      Equiv.Perm.sign π • ∏ i, (R i).coeff (exponent_of_bounded_index a (π i)) := by
    simp only [N, Algebra.norm_eq_matrix_det (quotient_monomial_basis a G hG), Matrix.det_apply, hentry]
  obtain ⟨q, z, hz, h_loc_15807⟩ := Ideal.mem_span_insert.mp h_mem_905
  have ten_101 : M ^ Fintype.card ((v : φ) → Fin (a v)) =
      Algebra.norm (Polynomial (MvPolynomial σ K))
          (Ideal.Quotient.mk (Ideal.span (Set.range G)) q) * N := by
    rw [← Algebra.norm_algebraMap_of_basis (quotient_monomial_basis a G hG), ← map_mul]
    congr 1
    rw [IsScalarTower.algebraMap_apply _ (MvPolynomial φ (Polynomial (MvPolynomial σ K))) _,
      Ideal.Quotient.algebraMap_eq, MvPolynomial.algebraMap_eq, h_loc_15807, map_add, map_mul,
      Ideal.Quotient.eq_zero_iff_mem.mpr hz, add_zero]
  have h_loc_6361 : M.leadingCoeff ^ Fintype.card ((v : φ) → Fin (a v)) =
      (Algebra.norm (Polynomial (MvPolynomial σ K))
          (Ideal.Quotient.mk (Ideal.span (Set.range G)) q)).leadingCoeff *
        N.leadingCoeff := by
    rw [← Polynomial.leadingCoeff_pow, ten_101, Polynomial.leadingCoeff_mul]
  have eva_108 : M.leadingCoeff ^ Fintype.card ((v : φ) → Fin (a v)) ≠ 0 := pow_ne_zero _ hlc
  have hlo_118 : N.leadingCoeff ≠ 0 := fun h0 => eva_108 (by rw [h_loc_6361, h0, mul_zero])
  have hRS : N.leadingCoeff ∈ supported K (Set.range f)ᶜ :=
    hD σ K _ _ _ eva_108 (Subalgebra.pow_mem _ h_loc_5485 _) (Dvd.intro_left _ h_loc_6361.symm)
  let J' : Ideal (Polynomial (MvPolynomial σ K)) := J.map Polynomial.C
  let I : Ideal (MvPolynomial φ (Polynomial (MvPolynomial σ K))) :=
    { carrier := {F | ∀ β, weight (w ∘ f) β ≤ δ → F.coeff β ∈ J'}
      add_mem' := fun hF hG β hβ => by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact
                                         J'.add_mem (hF β hβ) (hG β hβ)
      zero_mem' := fun β _ => by simp
      smul_mem' := fun c F hF β hβ => by
        rw [smul_eq_mul, coeff_mul]
        refine J'.sum_mem fun x hx => J'.mul_mem_left _ (hF _ ?_)
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        calc weight (w ∘ f) x.2 ≤ weight (w ∘ f) x.1 + weight (w ∘ f) x.2 := Nat.le_add_left _ _
          _ = weight (w ∘ f) β := by rw [← map_add, hx]
          _ ≤ δ := hβ }
  have h_mem_64 : ∀ Q ∈ U, exists_uniform_model_threshold τ Q ∈ I := fun Q hQ β hβ => by
    rw [coeff_parameter_lift]
    exact J'.mul_mem_right _ (Ideal.mem_map_of_mem _ (blo_104 Q hQ β hβ))
  have h_mem_1697 : ∀ v, G v ∈ I := fun v β hβ => by
    have eva_108 : Finsupp.single v (a v) ≠ β := by
      rintro rfl
      rw [weight_single, smul_eq_mul, Function.comp_apply, hF.box v] at hβ
      omega
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X_pow]
    simp only [eva_108, ite_false, zero_add]
    exact h_mem_64 _ (hh v) β hβ
  have hlo_136 : Ideal.span (Set.range G) ≤ I := Ideal.span_le.mpr (by rintro _ ⟨v, rfl⟩; exact h_mem_1697 v)
  have hei_109 : ∀ i' i, weight (w ∘ f) (exponent_of_bounded_index a i') ≤ δ → (R i).coeff (exponent_of_bounded_index a i') ∈ J' := by
    intro i' i hi'
    have h₁ : g₀ * monomial (exponent_of_bounded_index a i) 1 ∈ I := I.mul_mem_right _ (h_mem_64 f₀ hf₀)
    have h₂ := I.sub_mem h₁ (hlo_136 (h_mem_1190 i))
    rw [sub_sub_cancel] at h₂
    exact h₂ _ hi'
  let L := Finset.univ.filter fun i : (v : φ) → Fin (a v) => weight (w ∘ f) (exponent_of_bounded_index a i) ≤ δ
  have h_loc_8441 : N ∈ J' ^ L.card := by
    rw [dif_105]
    refine Ideal.sum_mem _ fun π _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    refine Ideal.mul_mem_left _ _ ?_
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ fun i =>
        weight (w ∘ f) (exponent_of_bounded_index a (π i)) ≤ δ]
    refine Ideal.mul_mem_right _ _ ?_
    have hc : (Finset.univ.filter fun i => weight (w ∘ f) (exponent_of_bounded_index a (π i)) ≤ δ).card = L.card :=
      Finset.card_bij (fun i _ => π i) (by simp [L]) (fun _ _ _ _ h => π.injective h)
        (fun j hj => ⟨π.symm j, by simpa [L] using hj, by simp⟩)
    rw [← hc, ← Finset.prod_const]
    exact Ideal.prod_mem_prod fun i hi => hei_109 _ _ (Finset.mem_filter.mp hi).2
  have h_loc_20370 : N.leadingCoeff ∈ J ^ L.card := by
    have : N ∈ (J ^ L.card).map Polynomial.C := by rw [Ideal.map_pow]; exact h_loc_8441
    exact Ideal.mem_map_C_iff.mp this _
  have hρ : {β : φ →₀ ℕ | weight (w ∘ f) β ≤ δ}.ncard = L.card := by
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ (bounded_exponent_injective a)]
    congr 1
    ext β
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.coe_filter, Finset.mem_univ, true_and, L]
    constructor
    · intro hβ
      have hlt : ∀ v, β v < a v := fun v => by
        have h₁ : β v * w (f v) ≤ weight (w ∘ f) β := by
          have := Finset.single_le_sum (f := fun v => β v • (w ∘ f) v) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ v)
          simpa [weight_eq_sum] using this
        have h₂ := hF.box v
        by_contra hc
        have := Nat.mul_le_mul_right (w (f v)) (not_lt.mp hc)
        linarith
      refine ⟨fun v => ⟨β v, hlt v⟩, ?_, ?_⟩
      · have : (exponent_of_bounded_index a fun v => ⟨β v, hlt v⟩) = β := by ext v; rw [bounded_exponent_apply]
        rwa [this]
      · ext v; rw [bounded_exponent_apply]
    · rintro ⟨i, hi, rfl⟩
      exact hi
  have h_le_1960 : polynomial_coefficient_bounds w (∑ i, weight (w ∘ f) (exponent_of_bounded_index a i))
      (Fintype.card ((v : φ) → Fin (a v)) * γ + ∑ i, weight (w ∘ f) (exponent_of_bounded_index a i)) N := by
    rw [dif_105]
    refine polynomial_coefficient_bounds.pol_100 _ fun π _ => polynomial_coefficient_bounds.unit_scaling_preserves_height_and_degree _ ?_
    have := polynomial_coefficient_bounds.witt_filtration_finset_prod Finset.univ (c := fun i => weight (w ∘ f) (exponent_of_bounded_index a (π i)))
      (y := fun i => γ + weight (w ∘ f) (exponent_of_bounded_index a i)) fun i _ => fun j m hm => h_loc_17074 i _ j m hm
    rwa [Equiv.sum_comp π (fun i => weight (w ∘ f) (exponent_of_bounded_index a i)), Finset.sum_add_distrib,
        Finset.sum_const,
      Finset.card_univ, smul_eq_mul] at this
  have hcard : Fintype.card ((v : φ) → Fin (a v)) = ∏ v, a v := by simp [Fintype.card_pi]
  refine ⟨N.leadingCoeff, hlo_118, hRS, by rw [hρ]; exact h_loc_20370, fun m hm => ?_⟩
  have := Nat.le_of_add_le_add_right (h_le_1960 N.natDegree m hm)
  rwa [hcard, mul_comm] at this

end w_arith.MultivariatePolynomialCoefficients
