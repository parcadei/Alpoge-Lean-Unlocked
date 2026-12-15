import P.SubspaceDegree_M87475

noncomputable section

namespace w_arith.Brody_1

open MvPolynomial NumberField Module Height V V.EffectiveForm_1 HeightTransfer_1 Hyperbolic_1 PolynomialLinearAlgebra_1.Cone PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition

namespace dedekind_weierstrass

variable {K : Type} [Field K] [CharZero K] {n : ℕ}

abbrev exists_chart_for_parameter_fiber (τ : Fin n → K) (l : Fin n) : Fin n → K := Function.update τ l (τ l)⁻¹

def exists_adjoin_lift {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] [Algebra R₁ K] [Algebra R₂ K]
    (S₁ : Subalgebra R₁ K) (S₂ : Subalgebra R₂ K) (h : ∀ x ∈ S₁, x ∈ S₂) : S₁ →+* S₂ where
  toFun y := ⟨y.1, h _ y.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

omit [CharZero K] in
theorem is_integral_of_subalgebra_inclusion {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] [Algebra R₁ K] [Algebra R₂ K]
    (S₁ : Subalgebra R₁ K) (S₂ : Subalgebra R₂ K) (h : ∀ x ∈ S₁, x ∈ S₂) {x : K}
    (hx : IsIntegral S₁ x) : IsIntegral S₂ x := by
  let _ : Algebra S₁ S₂ := (exists_adjoin_lift S₁ S₂ h).toAlgebra
  have _ : IsScalarTower S₁ S₂ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact hx.tower_top

omit [CharZero K] in
theorem is_algebraic_of_subalgebra_inclusion {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] [Algebra R₁ K] [Algebra R₂ K]
    (S₁ : Subalgebra R₁ K) (S₂ : Subalgebra R₂ K) (h : ∀ x ∈ S₁, x ∈ S₂) {x : K}
    (hx : IsAlgebraic S₁ x) : IsAlgebraic S₂ x := by
  let _ : Algebra S₁ S₂ := (exists_adjoin_lift S₁ S₂ h).toAlgebra
  have _ : IsScalarTower S₁ S₂ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  refine hx.extendScalars ?_
  intro a b hab
  exact Subtype.ext (congrArg Subtype.val hab :)

theorem transcendence_basis_chart {τ : Fin n → K} (hτ : IsTranscendenceBasis ℚ τ) (l : Fin n) :
    IsTranscendenceBasis ℚ (exists_chart_for_parameter_fiber τ l) := by
  classical
  have eva_108 : τ l ≠ 0 := hτ.1.ne_zero l
  let v : Option (Fin n) → K := fun o => o.elim (τ l)⁻¹ τ
  let f : Fin n ≃ ({none}ᶜ : Set (Option (Fin n))) :=
    { toFun := fun j => ⟨some j, by simp⟩
      invFun := fun x => x.1.get (Option.isSome_iff_ne_none.mpr x.2)
      left_inv := fun j => rfl
      right_inv := fun x => Subtype.ext (by simp) }
  have h1 : IsTranscendenceBasis ℚ (fun x : ({none}ᶜ : Set (Option (Fin n))) => v x) := by
    have := hτ.comp_equiv f.symm
    convert this using 1
    funext x
    obtain ⟨x, hx⟩ := x
    cases x with
    | none => exact absurd rfl hx
    | some j => rfl
  have h2 : IsAlgebraic (Algebra.adjoin ℚ (v '' {some l}ᶜ)) (v (some l)) := by
    have hm : (τ l)⁻¹ ∈ Algebra.adjoin ℚ (v '' {some l}ᶜ) :=
      Algebra.subset_adjoin ⟨none, by simp, rfl⟩
    refine ⟨Polynomial.C ⟨_, hm⟩ * Polynomial.X - 1, ?_, ?_⟩
    · intro h0
      have := congrArg (Polynomial.coeff · 0) h0
      simp at this
    · simp [v, eva_108]
  have h3 := IsTranscendenceBasis.of_isAlgebraic_adjoin_image_compl none (some l) v h1 h2
  let g : Fin n ≃ ({some l}ᶜ : Set (Option (Fin n))) :=
    { toFun := fun j => if h : j = l then ⟨none, by simp⟩ else ⟨some j, by simpa using h⟩
      invFun := fun x => x.1.elim l id
      left_inv := fun j => by by_cases h : j = l <;> simp [h]
      right_inv := fun x => by
        obtain ⟨x, hx⟩ := x
        cases x with
        | none => simp
        | some j =>
          have : j ≠ l := fun h => hx (by simp [h])
          simp [this] }
  have := h3.comp_equiv g
  convert this using 1
  funext j
  by_cases h : j = l
  · subst h
    show exists_chart_for_parameter_fiber τ j j = v (g j).1
    have hg : (g j).1 = none := by simp [g]
    rw [hg]; simp [v, exists_chart_for_parameter_fiber]
  · show exists_chart_for_parameter_fiber τ l j = v (g j).1
    have hg : (g j).1 = some j := by simp [g, h]
    rw [hg]; simp [v, exists_chart_for_parameter_fiber, h]

theorem mem_adjoin_bot_iff {s : Set K} {x : K} :
    x ∈ Algebra.adjoin (⊥ : IntermediateField ℚ K) s ↔ x ∈ Algebra.adjoin ℚ s := by
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin hx
    | algebraMap r =>
      obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 r.2
      have h : algebraMap (⊥ : IntermediateField ℚ K) K r = algebraMap ℚ K q := hq.symm
      rw [h]
      exact Subalgebra.algebraMap_mem _ q
    | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
    | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin hx
    | algebraMap r =>
      rw [IsScalarTower.algebraMap_apply ℚ (⊥ : IntermediateField ℚ K) K r]
      exact Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
    | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy

theorem transcendence_basis_bot {τ : Fin n → K} (hτ : IsTranscendenceBasis ℚ τ) (l : Fin n) :
    IsTranscendenceBasis (⊥ : IntermediateField ℚ K) (exists_chart_for_parameter_fiber τ l) := by
  have h := transcendence_basis_chart hτ l
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic] at h ⊢
  refine ⟨h.1.extendScalars _, ⟨fun x => ?_⟩⟩
  exact is_algebraic_of_subalgebra_inclusion _ _ (fun y hy => mem_adjoin_bot_iff.2 hy) (h.2.isAlgebraic x)

theorem top_fg_over_bot_of_adjoin_eq_top (h : (⊤ : IntermediateField ℚ K).FG) :
    (⊤ : IntermediateField (⊥ : IntermediateField ℚ K) K).FG := by
  obtain ⟨S, hS⟩ := h
  refine ⟨S, eq_top_iff.2 fun x _ => ?_⟩
  have hx : x ∈ IntermediateField.adjoin ℚ (S : Set K) := by
    rw [hS]; exact IntermediateField.mem_top
  set T := IntermediateField.adjoin (⊥ : IntermediateField ℚ K) (S : Set K)
  have hle : IntermediateField.adjoin ℚ (S : Set K) ≤ T.restrictScalars ℚ := by
    rw [IntermediateField.adjoin_le_iff]
    intro y hy
    exact (IntermediateField.mem_restrictScalars (K := ℚ)).2
      (IntermediateField.subset_adjoin _ _ hy)
  exact (IntermediateField.mem_restrictScalars (K := ℚ)).1 (hle hx)

theorem residue_algebraic_independent_iff {R : Type*} [CommSemiring R] (p : MvPolynomial (Fin n) R) (l : Fin n) :
    ¬ X l ∣ p ↔ ∃ m ∈ p.support, m l = 0 := by
  classical
  rw [X_dvd_iff_modMonomial_eq_zero]
  constructor
  · intro h
    by_contra hc
    simp only [not_exists, not_and] at hc
    apply h
    ext m
    by_cases hm : (Finsupp.single l 1) ≤ m
    · rw [coeff_modMonomial_of_le _ hm]; simp
    · rw [coeff_modMonomial_of_not_le _ hm]
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
      have hml : m l = 0 := by
        rw [Finsupp.single_le_iff] at hm
        omega
      by_contra eva_108
      exact hc m (mem_support_iff.2 eva_108) hml
  · rintro ⟨m, hm, hml⟩ h0
    have hm' : ¬ (Finsupp.single l 1) ≤ m := by
      rw [Finsupp.single_le_iff]
      omega
    have := congrArg (fun p => p.coeff m) h0
    simp only [coeff_modMonomial_of_not_le _ hm'] at this
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at this
    exact (mem_support_iff.1 hm) this

omit [CharZero K] in
theorem val_100 {v : Valuation K (WithZero (Multiplicative ℤ))} {x : K} (hx : x ≠ 0)
    (h1 : v x ≤ 1) (h2 : v x⁻¹ ≤ 1) : v x = 1 := by
  refine le_antisymm h1 ?_
  have h0 : (0 : WithZero (Multiplicative ℤ)) < v x := by
    rw [zero_lt_iff]
    exact (Valuation.ne_zero_iff v).2 hx
  rw [map_inv₀] at h2
  exact (inv_le_one₀ h0).1 h2

def Num_100 (τ : Fin n → K) (l : Fin n) (O : ValuationSubring K) : Prop :=
  dominant_after_coordinate_inversion τ l O ∧ ∀ Q : MvPolynomial (Fin n) ℚ, (∃ m ∈ Q.support, m l = 0) →
    O.valuation (aeval (exists_chart_for_parameter_fiber τ l) Q) = 1

theorem coordinate_pow_mem_of_homogeneous_system (hp : FieldExtensionData.valuation_unit_ratio_representation) (Y : Mie_100 n) (l : Fin n) (ρ : Y.K)
    (hρ : ¬ IsIntegral (ring (exists_chart_for_parameter_fiber Y.τ l)) ρ) :
    ∃ O : ValuationSubring Y.K, ρ ∉ O ∧ (Num_100 Y.τ l O ∨
      ((∀ x, IsIntegral (ring Y.τ) x → x ∈ O) ∧ (Y.τ l)⁻¹ ∈ O)) := by
  classical
  set z := exists_chart_for_parameter_fiber Y.τ l with hz
  have hb := transcendence_basis_bot Y.basis l
  have hind : Function.Injective (MvPolynomial.aeval (R := (⊥ : IntermediateField ℚ Y.K)) z) :=
    hb.1
  obtain ⟨q, v, R, B, e, hq, h_lt_581, h_le_85, hR, hB, -, h_loc_12674, -⟩ := hp Y.K ⊥ (top_fg_over_bot_of_adjoin_eq_top Y.fg) n z hb ρ
    (fun h => hρ (is_integral_of_subalgebra_inclusion _ _ (fun y hy => mem_adjoin_bot_iff.1 hy) h))
  have h_loc_16840 : ∀ x ∈ R, v x ≤ 1 := fun x hx => h_loc_12674 x ((hB x).2 (by
      have := isIntegral_algebraMap (R := R) (A := Y.K) (x := ⟨x, hx⟩)
      simpa using this))
  have tangent_size_one_of_height_axioms : ¬ q ∣ 1 := fun h => hq.not_isUnit (isUnit_of_dvd_one h)
  have exists_mvpolynomial_of_bivariate : ∀ a, aeval z a ∈ R := fun a => (hR _).2 ⟨a, 1, tangent_size_one_of_height_axioms, by simp⟩
  have eva_108 : ∀ b, ¬ q ∣ b → aeval z b ≠ 0 := by
    intro b hb' h0
    apply hb'
    have : b = 0 := hind (by rw [h0, map_zero])
    rw [this]
    exact dvd_zero q
  have height_ratio_le : ∀ b, ¬ q ∣ b → (aeval z b)⁻¹ ∈ R := by
    intro b hb'
    refine (hR _).2 ⟨1, b, hb', ?_⟩
    simp [eva_108 b hb']
  let O := v.valuationSubring
  have hO : ∀ x, x ∈ O ↔ v x ≤ 1 := fun x => Valuation.mem_valuationSubring_iff v x
  have h_loc_22068 : ρ ∉ O := by rw [hO]; exact not_le.2 h_lt_581
  refine ⟨O, h_loc_22068, ?_⟩
  by_cases hX : q ∣ X l
  · left
    have h_loc_24711 : Associated q (X l) := hq.irreducible.associated_of_dvd X_prime.irreducible hX
    have hunit : ∀ Q' : MvPolynomial (Fin n) (⊥ : IntermediateField ℚ Y.K), ¬ X l ∣ Q' →
        v (aeval z Q') = 1 := by
      intro Q' hQ'
      have hnq : ¬ q ∣ Q' := fun h => hQ' (h_loc_24711.dvd_iff_dvd_left.1 h)
      exact val_100 (eva_108 Q' hnq) (h_loc_16840 _ (exists_mvpolynomial_of_bivariate Q')) (h_loc_16840 _ (height_ratio_le Q' hnq))
    obtain ⟨u, hu⟩ := h_loc_24711
    have h_ne_zero_17 : v (z l) < 1 := by
      have h1 : aeval z (X l : MvPolynomial (Fin n) (⊥ : IntermediateField ℚ Y.K)) =
          aeval z q * aeval z u.1 := by
        rw [← hu, map_mul]
      have h2 : z l = aeval z (X l : MvPolynomial (Fin n) (⊥ : IntermediateField ℚ Y.K)) := by
        simp
      rw [h2, h1, map_mul]
      exact mul_lt_one_of_lt_of_le h_le_85 (h_loc_16840 _ (exists_mvpolynomial_of_bivariate _))
    have hequiv := Valuation.isEquiv_valuation_valuationSubring v
    refine ⟨fun h => ⟨⟨fun r => ?_, fun j => ?_⟩, ?_, ?_⟩, ?_⟩
    · rw [hO]
      have h3 : ((r : ℚ) : Y.K) = aeval z (C (algebraMap ℚ (⊥ : IntermediateField ℚ Y.K) r)) := by
        simp
      rw [h3]
      exact h_loc_16840 _ (exists_mvpolynomial_of_bivariate _)
    · rw [hO]
      have h3 : z j = aeval z (X j : MvPolynomial (Fin n) (⊥ : IntermediateField ℚ Y.K)) := by
        simp
      change v (z j) ≤ 1
      rw [h3]
      exact h_loc_16840 _ (exists_mvpolynomial_of_bivariate _)
    · exact hequiv.lt_one_iff_lt_one.1 h_ne_zero_17
    · intro c _ hc
      obtain ⟨m, hm, hml⟩ := (residue_algebraic_independent_iff c l).1 hc
      have hme_109 : ¬ X l ∣ map (algebraMap ℤ (⊥ : IntermediateField ℚ Y.K)) c := by
        rw [residue_algebraic_independent_iff]
        refine ⟨m, ?_, hml⟩
        rw [MvPolynomial.mem_support_iff, coeff_map]
        intro h0
        exact (MvPolynomial.mem_support_iff.1 hm)
          ((algebraMap ℤ (⊥ : IntermediateField ℚ Y.K)).injective_int
          (h0.trans (map_zero _).symm))
      have h4 := hunit _ hme_109
      rw [aeval_map_algebraMap] at h4
      exact hequiv.eq_one_iff_eq_one.1 h4
    · rintro Q ⟨m, hm, hml⟩
      have hme_109 : ¬ X l ∣ map (algebraMap ℚ (⊥ : IntermediateField ℚ Y.K)) Q := by
        rw [residue_algebraic_independent_iff]
        refine ⟨m, ?_, hml⟩
        rw [MvPolynomial.mem_support_iff, coeff_map]
        intro h0
        exact (MvPolynomial.mem_support_iff.1 hm)
          ((algebraMap ℚ (⊥ : IntermediateField ℚ Y.K)).injective
          (h0.trans (map_zero _).symm))
      have h4 := hunit _ hme_109
      rw [aeval_map_algebraMap] at h4
      exact hequiv.eq_one_iff_eq_one.1 h4
  · right
    have h_loc_16258 : Y.τ l ∈ R := by
      have h3 : Y.τ l = (aeval z (X l : MvPolynomial (Fin n) (⊥ : IntermediateField ℚ Y.K)))⁻¹ := by
        simp [z, exists_chart_for_parameter_fiber]
      rw [h3]
      exact height_ratio_le _ hX
    have hle : ring Y.τ ≤ R := Algebra.adjoin_le (by
      rintro _ ⟨j, rfl⟩
      by_cases hj : j = l
      · subst hj; exact h_loc_16258
      · have h3 : Y.τ j = aeval z (X j : MvPolynomial (Fin n) (⊥ : IntermediateField ℚ Y.K)) := by
          simp [z, exists_chart_for_parameter_fiber, hj]
        rw [h3]
        exact exists_mvpolynomial_of_bivariate _)
    refine ⟨fun x hx => ?_, ?_⟩
    · rw [hO]
      exact h_loc_12674 x ((hB x).2 (is_integral_of_subalgebra_inclusion _ _ (fun y hy => hle hy) hx))
    · rw [hO]
      have h3 : (Y.τ l)⁻¹ = aeval z (X l : MvPolynomial (Fin n) (⊥ : IntermediateField ℚ Y.K)) := by
        simp [z, exists_chart_for_parameter_fiber]
      rw [h3]
      exact h_loc_16840 _ (exists_mvpolynomial_of_bivariate _)

def aeval_map_subring (l : Fin n) (D : ℕ) (P : MvPolynomial (Fin n) ℚ) : MvPolynomial (Fin n) ℚ :=
  ∑ m ∈ P.support, monomial (Finsupp.update m l (D - m l)) (P.coeff m)

theorem aeval_chart_mul_pow (x : Fin n → K) (l : Fin n) (hx : x l ≠ 0) (P : MvPolynomial (Fin n) ℚ) (D : ℕ)
    (hD : P.degreeOf l ≤ D) : aeval (exists_chart_for_parameter_fiber x l) (aeval_map_subring l D P) * x l ^ D = aeval x P := by
  classical
  conv_rhs => rw [P.as_sum]
  simp only [aeval_map_subring, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hml : m l ≤ D := (degreeOf_le_iff.1 hD) m hm
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ (by simp),
    Finsupp.prod_fintype _ _ (by simp), Fintype.prod_eq_mul_prod_compl l,
    Fintype.prod_eq_mul_prod_compl l (fun i => x i ^ m i)]
  have h_mem_588 : ∏ i ∈ {l}ᶜ, exists_chart_for_parameter_fiber x l i ^ (Finsupp.update m l (D - m l)) i =
      ∏ i ∈ {l}ᶜ, x i ^ m i := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have intermediate_valuation_condition_holds_2 : i ≠ l := by simpa using hi
    simp [exists_chart_for_parameter_fiber, Finsupp.update_apply, intermediate_valuation_condition_holds_2]
  rw [h_mem_588]
  have ten_101 : x l ^ D = x l ^ (D - m l) * x l ^ m l := by rw [← pow_add, Nat.sub_add_cancel hml]
  have hl : exists_chart_for_parameter_fiber x l l ^ (Finsupp.update m l (D - m l)) l = ((x l)⁻¹) ^ (D - m l) := by
    simp [exists_chart_for_parameter_fiber]
  rw [hl, ten_101, inv_pow]
  have eva_108 : x l ^ (D - m l) ≠ 0 := pow_ne_zero _ hx
  field_simp

theorem exists_support_exponent_zero (l : Fin n) (P : MvPolynomial (Fin n) ℚ) (hP : P ≠ 0) :
    ∃ m ∈ (aeval_map_subring l (P.degreeOf l) P).support, m l = 0 := by
  classical
  have eva_108 : P.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]
    exact hP
  obtain ⟨m0, hm0, hsup⟩ := Finset.exists_mem_eq_sup P.support eva_108 (fun m => m l)
  have hD : P.degreeOf l = m0 l := by rw [degreeOf_eq_sup]; exact hsup
  refine ⟨Finsupp.update m0 l 0, ?_, by simp⟩
  rw [MvPolynomial.mem_support_iff, aeval_map_subring, coeff_sum, Finset.sum_eq_single m0]
  · simp only [coeff_monomial, hD, Nat.sub_self]
    simpa using MvPolynomial.mem_support_iff.1 hm0
  · intro m hm hne'
    rw [coeff_monomial]
    split_ifs with heq
    swap
    · rfl
    exfalso
    apply hne'
    have hml : m l ≤ P.degreeOf l := (degreeOf_le_iff.1 le_rfl) m hm
    have h1 := congrArg (fun f => f l) heq
    simp [Finsupp.update_apply] at h1
    ext i
    by_cases hi : i = l
    · subst hi; omega
    · have h2 := congrArg (fun f => f i) heq
      simpa [Finsupp.update_apply, hi] using h2
  · intro h
    exact absurd hm0 h

theorem is_integral_of_mem_subalgebra (S : Subalgebra ℚ K) {x : K} (hx : x ∈ S) : IsIntegral S x := by
  have := isIntegral_algebraMap (R := S) (A := K) (x := ⟨x, hx⟩)
  simpa using this

omit [CharZero K] in
theorem mem_valuation_subring_of_is_integral {R₁ : Type*} [CommRing R₁] [Algebra R₁ K] (S₁ : Subalgebra R₁ K)
    (O : ValuationSubring K) (h : ∀ x ∈ S₁, x ∈ O) {x : K} (hx : IsIntegral S₁ x) : x ∈ O := by
  let f : S₁ →+* O :=
    { toFun := fun y => ⟨y.1, h _ y.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let _ : Algebra S₁ O := f.toAlgebra
  have _ : IsScalarTower S₁ O K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (hx.tower_top (A := O))
  rw [← hy]
  exact y.2

theorem chart_ring_subset_valuation_subring {τ : Fin n → K} {l : Fin n} {O : ValuationSubring K} (hO : dominant_after_coordinate_inversion τ l O) :
    ∀ x ∈ ring (exists_chart_for_parameter_fiber τ l), x ∈ O := by
  have hC := (hO 0).1
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact hC.2 j
  | algebraMap r => simpa using hC.1 r
  | add x y _ _ hx hy => exact O.add_mem _ _ hx hy
  | mul x y _ _ hx hy => exact O.mul_mem _ _ hx hy

theorem basis_coordinate_not_integral_on_chart {τ : Fin n → K} (hτ : IsTranscendenceBasis ℚ τ) (l : Fin n) :
    ¬ IsIntegral (ring (exists_chart_for_parameter_fiber τ l)) (τ l) := by
  intro h
  set z := exists_chart_for_parameter_fiber τ l with h_arg_1171
  have h_loc_16258 : τ l ≠ 0 := hτ.1.ne_zero l
  obtain ⟨p, projection_intertwines_matrix, hp0⟩ := h
  let _ : Invertible (τ l) := invertibleOfNonzero h_loc_16258
  have h1 := Polynomial.eval₂_reverse_mul_pow (algebraMap (ring z) K) (τ l) p
  rw [hp0, invOf_eq_inv] at h1
  have h2 : Polynomial.eval₂ (algebraMap (ring z) K) (τ l)⁻¹ p.reverse = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact h
    · exact absurd (pow_eq_zero_iff'.1 h).1 h_loc_16258
  have h_mem_1337 : (τ l)⁻¹ ∈ ring z := Algebra.subset_adjoin ⟨l, by simp [z, exists_chart_for_parameter_fiber]⟩
  let s : ring z := ⟨(τ l)⁻¹, h_mem_1337⟩
  have h3 : p.reverse.eval s = 0 := by
    apply Subtype.val_injective
    have := Polynomial.hom_eval₂ p.reverse (RingHom.id _) (algebraMap (ring z) K) s
    rw [RingHom.comp_id] at this
    change (algebraMap (ring z) K) (p.reverse.eval s) = _ at this
    have hs : algebraMap (ring z) K s = (τ l)⁻¹ := rfl
    rw [hs, h2] at this
    rw [ZeroMemClass.coe_zero]
    exact this
  obtain ⟨r, hr⟩ := Polynomial.X_dvd_sub_C (p := p.reverse)
  rw [Polynomial.coeff_zero_reverse, projection_intertwines_matrix.leadingCoeff] at hr
  have h4 : s * (-(r.eval s)) = 1 := by
    have := congrArg (Polynomial.eval s) hr
    simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
      h3] at this
    linear_combination this
  have hu : IsUnit s := ⟨⟨s, -(r.eval s), h4, by rw [mul_comm]; exact h4⟩, rfl⟩
  have hz := (transcendence_basis_chart hτ l).1
  have hs : hz.aevalEquiv (X l) = s := Subtype.ext (by
    rw [hz.aevalEquiv_apply_coe]
    simp [s, exists_chart_for_parameter_fiber])
  rw [← hs] at hu
  have hu2 : IsUnit (X l : MvPolynomial (Fin n) ℚ) :=
    (MulEquiv.isUnit_map (hz.aevalEquiv : MvPolynomial (Fin n) ℚ ≃* ring z)).1 hu
  have := hu2.map (constantCoeff (R := ℚ) (σ := Fin n))
  simp at this

theorem weighted_finset_estimate (hp : FieldExtensionData.valuation_unit_ratio_representation) (Y : Mie_100 n) (l : Fin n) :
    ∃ O, Num_100 Y.τ l O := by
  obtain ⟨O, hO, h⟩ := coordinate_pow_mem_of_homogeneous_system hp Y l (Y.τ l) (basis_coordinate_not_integral_on_chart Y.basis l)
  rcases h with h | ⟨h, -⟩
  · exact ⟨O, h⟩
  · exact absurd (h _ (is_integral_of_mem_subalgebra _ (Algebra.subset_adjoin ⟨l, rfl⟩))) hO

theorem finite_conjugates_of_integral_tuple (hp : FieldExtensionData.valuation_unit_ratio_representation) (Y : Mie_100 n) (l : Fin n) (P : MvPolynomial (Fin n) ℚ)
    (E : ℕ) (hP : IsIntegral (ring (exists_chart_for_parameter_fiber Y.τ l)) (aeval Y.τ P * ((Y.τ l)⁻¹) ^ E)) :
    P.degreeOf l ≤ E := by
  by_contra hD
  rw [not_le] at hD
  obtain ⟨O, h_loc_14065, hunit⟩ := weighted_finset_estimate hp Y l
  have hmem := mem_valuation_subring_of_is_integral _ O (chart_ring_subset_valuation_subring h_loc_14065) hP
  have hP0 : P ≠ 0 := by
    rintro rfl
    simp at hD
  have h_loc_16258 : Y.τ l ≠ 0 := Y.basis.1.ne_zero l
  have h_loc_12697 := aeval_chart_mul_pow Y.τ l h_loc_16258 P (P.degreeOf l) le_rfl
  have hv1 := hunit _ (exists_support_exponent_zero l P hP0)
  have h_loc_12225 : O.valuation ((Y.τ l)⁻¹) < 1 := by
    have := (h_loc_14065 0).2.1
    simpa [exists_chart_for_parameter_fiber] using this
  have heq : aeval Y.τ P * ((Y.τ l)⁻¹) ^ E =
      aeval (exists_chart_for_parameter_fiber Y.τ l) (aeval_map_subring l (P.degreeOf l) P) * (Y.τ l) ^ (P.degreeOf l - E) := by
    rw [← h_loc_12697]
    have ten_101 : Y.τ l ^ P.degreeOf l = Y.τ l ^ (P.degreeOf l - E) * Y.τ l ^ E := by
      rw [← pow_add, Nat.sub_add_cancel hD.le]
    rw [ten_101, inv_pow]
    have eva_108 : Y.τ l ^ E ≠ 0 := pow_ne_zero _ h_loc_16258
    field_simp
  rw [heq] at hmem
  have hle := (O.valuation_le_one_iff _).2 hmem
  rw [map_mul, hv1, one_mul, map_pow] at hle
  have hgt : 1 < O.valuation (Y.τ l) := by
    have h0 : 0 < O.valuation (Y.τ l) := by
      rw [zero_lt_iff]
      exact (Valuation.ne_zero_iff _).2 h_loc_16258
    rw [map_inv₀] at h_loc_12225
    exact (inv_lt_one₀ h0).1 h_loc_12225
  exact absurd hle (not_le.2 (one_lt_pow₀ hgt (by omega)))

theorem scaled_polynomial_mem_chart {τ : Fin n → K} (h_loc_16258 : ∀ l, τ l ≠ 0) (l : Fin n) (P : MvPolynomial (Fin n) ℚ)
    (a : ℕ) (ha : P.degreeOf l ≤ a) : aeval τ P * ((τ l)⁻¹) ^ a ∈ ring (exists_chart_for_parameter_fiber τ l) := by
  rw [← aeval_chart_mul_pow τ l (h_loc_16258 l) P a ha, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (h_loc_16258 l)),
    mul_one]
  show _ ∈ Algebra.adjoin ℚ (Set.range (exists_chart_for_parameter_fiber τ l))
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨_, rfl⟩

theorem exists_uniform_integral_denominator (Y : Mie_100 n) {x : Y.K} (hx : IsIntegral (ring Y.τ) x) :
    ∃ a, ∀ l O, dominant_after_coordinate_inversion Y.τ l O → x / Y.τ l ^ a ∈ O := by
  classical
  have h_loc_16258 : ∀ l, Y.τ l ≠ 0 := fun l => Y.basis.1.ne_zero l
  obtain ⟨p, projection_intertwines_matrix, hp0⟩ := hx
  set m := p.natDegree with hm
  have h_loc_16179 : ∀ i, ∃ P : MvPolynomial (Fin n) ℚ, aeval Y.τ P = (p.coeff i : Y.K) := by
    intro i
    have h : (p.coeff i : Y.K) ∈ Algebra.adjoin ℚ (Set.range Y.τ) := (p.coeff i).2
    rw [Algebra.adjoin_range_eq_range_aeval] at h
    obtain ⟨P, hP⟩ := h
    exact ⟨P, hP⟩
  choose P hP using h_loc_16179
  refine ⟨(Finset.range (m + 1)).sup (fun i => (P i).totalDegree), fun l O hO => ?_⟩
  set a := (Finset.range (m + 1)).sup (fun i => (P i).totalDegree)
  set s := ((Y.τ l)⁻¹) ^ a with hs
  set y := x * s with hy
  have hxy : x / Y.τ l ^ a = y := by rw [hy, hs, inv_pow, div_eq_mul_inv]
  rw [hxy]
  have hsub := chart_ring_subset_valuation_subring hO
  have h_le_1280 : (Y.τ l)⁻¹ ∈ O := by
    have := hsub _ (Algebra.subset_adjoin ⟨l, rfl⟩)
    simpa [exists_chart_for_parameter_fiber] using this
  have h_loc_7349 : s ∈ O := O.pow_mem h_le_1280 a
  have h_mem_1318 : ∀ i < m, (p.coeff i : Y.K) * s ^ (m - i) ∈ O := by
    intro i hi
    have exists_weighted_homogeneous_monic_relation : (P i).degreeOf l ≤ a :=
      ((P i).degreeOf_le_totalDegree l).trans
        (Finset.le_sup (f := fun i => (P i).totalDegree) (Finset.mem_range.2 (by omega)))
    have h1 := hsub _ (scaled_polynomial_mem_chart h_loc_16258 l (P i) a exists_weighted_homogeneous_monic_relation)
    rw [hP i] at h1
    have h2 : (p.coeff i : Y.K) * s ^ (m - i) = ((p.coeff i : Y.K) * s) * s ^ (m - i - 1) := by
      rw [mul_assoc, ← pow_succ']
      congr 2
      omega
    rw [h2]
    exact O.mul_mem _ _ h1 (O.pow_mem h_loc_7349 _)
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · have : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero projection_intertwines_matrix h
      rw [this] at hp0
      simp at hp0
    · exact h
  have hsum := projection_intertwines_matrix.as_sum
  rw [hsum] at hp0
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
    Polynomial.eval₂_mul, Polynomial.eval₂_C] at hp0
  rw [← hm] at hp0
  have key : y ^ m = -∑ i ∈ Finset.range m, ((p.coeff i : Y.K) * s ^ (m - i)) * y ^ i := by
    rw [eq_neg_iff_add_eq_zero]
    have : ∑ i ∈ Finset.range m, ((p.coeff i : Y.K) * s ^ (m - i)) * y ^ i =
        s ^ m * ∑ i ∈ Finset.range m, algebraMap (ring Y.τ) Y.K (p.coeff i) * x ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ m := (Finset.mem_range.1 hi).le
      have : s ^ m = s ^ (m - i) * s ^ i := by rw [← pow_add, Nat.sub_add_cancel hi']
      have hc : algebraMap (ring Y.τ) Y.K (p.coeff i) = (p.coeff i : Y.K) := rfl
      rw [this, hy, mul_pow, hc]
      ring
    rw [this, hy, mul_pow, mul_comm (x ^ m), ← mul_add, hp0, mul_zero]
  by_contra h_mem_1530
  have wed_100 : 1 < O.valuation y := by
    rw [← not_le, O.valuation_le_one_iff]
    exact h_mem_1530
  have hle : O.valuation (y ^ m) ≤ O.valuation y ^ (m - 1) := by
    rw [key, Valuation.map_neg]
    refine Valuation.map_sum_le _ fun i hi => ?_
    rw [map_mul, map_pow]
    have hi' : i ≤ m - 1 := by have := Finset.mem_range.1 hi; omega
    calc O.valuation ((p.coeff i : Y.K) * s ^ (m - i)) * O.valuation y ^ i
        ≤ 1 * O.valuation y ^ (m - 1) := by
          gcongr
          · exact (O.valuation_le_one_iff _).2 (h_mem_1318 i (Finset.mem_range.1 hi))
          · exact wed_100.le
      _ = O.valuation y ^ (m - 1) := one_mul _
  rw [map_pow] at hle
  exact absurd hle (not_le.2 (pow_lt_pow_right₀ wed_100 (by omega)))

theorem exists_polynomial_of_integral_adjoin (Y : Mie_100 n) {y : Y.K} (hy : y ∈ IntermediateField.adjoin ℚ (Set.range Y.τ))
    (hint : IsIntegral (ring Y.τ) y) : ∃ P : MvPolynomial (Fin n) ℚ, aeval Y.τ P = y := by
  have hind := Y.basis.1
  let e := hind.aevalEquivField
  let ψ : FractionRing (MvPolynomial (Fin n) ℚ) →+* Y.K :=
    (IntermediateField.adjoin ℚ (Set.range Y.τ)).val.toRingHom.comp (RingHomClass.toRingHom e)
  have hψ : ∀ P, ψ (algebraMap _ (FractionRing (MvPolynomial (Fin n) ℚ)) P) = aeval Y.τ P :=
    fun P => hind.aevalEquivField_algebraMap_apply_coe P
  obtain ⟨w, hw0⟩ := EquivLike.surjective e ⟨y, hy⟩
  have hw : ψ w = y := by
    show ((e w : _) : Y.K) = y
    rw [hw0]
  obtain ⟨p, projection_intertwines_matrix, hp0⟩ := hint
  let g : ring Y.τ →+* MvPolynomial (Fin n) ℚ := hind.aevalEquiv.symm.toRingEquiv.toRingHom
  have hg : ∀ c, aeval Y.τ (g c) = (c : Y.K) := fun c => by
    have := hind.algebraMap_aevalEquiv (g c)
    rw [← this]
    simp [g]
  have hint' : IsIntegral (MvPolynomial (Fin n) ℚ) w := by
    refine ⟨p.map g, projection_intertwines_matrix.map g, ?_⟩
    apply ψ.injective
    rw [map_zero, Polynomial.hom_eval₂, Polynomial.eval₂_map, hw]
    convert hp0 using 2
    ext c
    simp [hψ, hg]
  obtain ⟨P, hP⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hint'
  exact ⟨P, by rw [← hψ, hP, hw]⟩

section count
variable (Y : Mie_100 n)

abbrev transfer_of_algebraic_independent_images : IntermediateField ℚ Y.K := IntermediateField.adjoin ℚ (Set.range Y.τ)

def independent_image_hom (S : Subalgebra ℚ Y.K) (hS : ∀ x ∈ S, x ∈ transfer_of_algebraic_independent_images Y) : S →+* transfer_of_algebraic_independent_images Y where
  toFun y := ⟨y.1, hS _ y.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem exists_integer_trace_1 (S : Subalgebra ℚ Y.K) (hS : ∀ x ∈ S, x ∈ transfer_of_algebraic_independent_images Y) [FiniteDimensional (transfer_of_algebraic_independent_images Y) Y.K]
    {u : Y.K} (hu : IsIntegral S u) :
    IsIntegral S (algebraMap (transfer_of_algebraic_independent_images Y) Y.K (Algebra.trace (transfer_of_algebraic_independent_images Y) Y.K u)) := by
  let _ : Algebra S (transfer_of_algebraic_independent_images Y) := (independent_image_hom Y S hS).toAlgebra
  have _ : IsScalarTower S (transfer_of_algebraic_independent_images Y) Y.K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact (Algebra.isIntegral_trace hu).map (IsScalarTower.toAlgHom S (transfer_of_algebraic_independent_images Y) Y.K)

theorem ring_le_of_generators_mem : ∀ x ∈ ring Y.τ, x ∈ transfer_of_algebraic_independent_images Y := fun _ hx =>
  IntermediateField.algebra_adjoin_le_adjoin ℚ _ hx

theorem indicator_transform_mono (l : Fin n) : ∀ x ∈ ring (exists_chart_for_parameter_fiber Y.τ l), x ∈ transfer_of_algebraic_independent_images Y := by
  intro x hx
  refine (Algebra.adjoin_le (S := (transfer_of_algebraic_independent_images Y).toSubalgebra) ?_) hx
  rintro _ ⟨j, rfl⟩
  by_cases hj : j = l
  · subst hj
    simp only [exists_chart_for_parameter_fiber, Function.update_self]
    exact (transfer_of_algebraic_independent_images Y).inv_mem (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩)
  · simp only [exists_chart_for_parameter_fiber, Function.update_of_ne hj]
    exact IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩

theorem algebraic_over_basis_field : Algebra.IsAlgebraic (transfer_of_algebraic_independent_images Y) Y.K := by
  have h := Y.basis.isAlgebraic
  refine ⟨fun x => ?_⟩
  let _ : Algebra (ring Y.τ) (transfer_of_algebraic_independent_images Y) := (independent_image_hom Y _ (ring_le_of_generators_mem Y)).toAlgebra
  have _ : IsScalarTower (ring Y.τ) (transfer_of_algebraic_independent_images Y) Y.K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  refine (h.isAlgebraic x).extendScalars ?_
  intro a b hab
  exact Subtype.ext (congrArg Subtype.val hab :)

theorem finite_dimensional_over_basis_field : FiniteDimensional (transfer_of_algebraic_independent_images Y) Y.K := by
  have _ := algebraic_over_basis_field Y
  obtain ⟨S, hS⟩ := Y.fg
  have htop : IntermediateField.adjoin (transfer_of_algebraic_independent_images Y) (S : Set Y.K) = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    have hx : x ∈ IntermediateField.adjoin ℚ (S : Set Y.K) := by
      rw [hS]; exact IntermediateField.mem_top
    set T := IntermediateField.adjoin (transfer_of_algebraic_independent_images Y) (S : Set Y.K)
    have hle : IntermediateField.adjoin ℚ (S : Set Y.K) ≤ T.restrictScalars ℚ := by
      rw [IntermediateField.adjoin_le_iff]
      intro y hy
      exact (IntermediateField.mem_restrictScalars (K := ℚ)).2
        (IntermediateField.subset_adjoin _ _ hy)
    exact (IntermediateField.mem_restrictScalars (K := ℚ)).1 (hle hx)
  have hfin : FiniteDimensional (transfer_of_algebraic_independent_images Y) (IntermediateField.adjoin (transfer_of_algebraic_independent_images Y) (S : Set Y.K)) :=
    IntermediateField.finiteDimensional_adjoin
      (fun x _ => (Algebra.IsAlgebraic.isIntegral).isIntegral x)
  rw [htop] at hfin
  exact LinearEquiv.finiteDimensional IntermediateField.topEquiv.toLinearEquiv

end count

section main
variable (Y : Mie_100 n)

theorem exists_integral_field_basis [FiniteDimensional (transfer_of_algebraic_independent_images Y) Y.K] :
    ∃ β : Module.Basis (Fin (finrank (transfer_of_algebraic_independent_images Y) Y.K)) (transfer_of_algebraic_independent_images Y) Y.K, ∀ i, IsIntegral (ring Y.τ) (β i) := by
  let b := Module.finBasis (transfer_of_algebraic_independent_images Y) Y.K
  have h := Y.basis.isAlgebraic
  have hc : ∀ i, ∃ c : ring Y.τ, c ≠ 0 ∧ IsIntegral (ring Y.τ) (c • b i) := fun i => by
    obtain ⟨c, hc0, hci⟩ := (h.isAlgebraic (b i)).exists_integral_multiple
    exact ⟨c, hc0, hci⟩
  choose c hc0 hci using hc
  have hu : ∀ i, IsUnit ((independent_image_hom Y _ (ring_le_of_generators_mem Y)) (c i)) := fun i => by
    rw [isUnit_iff_ne_zero]
    intro h0
    apply hc0 i
    exact Subtype.ext (congrArg Subtype.val h0 :)
  refine ⟨b.isUnitSMul hu, fun i => ?_⟩
  rw [Module.Basis.isUnitSMul_apply]
  convert hci i using 1
  simp only [Algebra.smul_def]
  rfl

def bounded_pole_submodule (e : ℕ) : Submodule ℚ Y.K where
  carrier := {x | bounded_coordinate_degree Y.τ e x}
  add_mem' := fun {x y} hx hy => ⟨hx.1.add hy.1, fun l O hO => by
    rw [add_div]
    exact O.add_mem _ _ (hx.2 l O hO) (hy.2 l O hO)⟩
  zero_mem' := ⟨isIntegral_zero, fun l O _ => by rw [zero_div]; exact O.zero_mem⟩
  smul_mem' := fun r x hx => ⟨hx.1.smul r, fun l O hO => by
    rw [smul_div_assoc, Rat.smul_def]
    exact O.mul_mem _ _ ((hO 0).1.1 r) (hx.2 l O hO)⟩

theorem exists_restricted_degree_polynomial (hp : FieldExtensionData.valuation_unit_ratio_representation) [FiniteDimensional (transfer_of_algebraic_independent_images Y) Y.K] (β : Y.K) (A : ℕ)
    (hβ : IsIntegral (ring Y.τ) β) (h_le_3501 : ∀ l O, dominant_after_coordinate_inversion Y.τ l O → β / Y.τ l ^ A ∈ O)
    (e : ℕ) (x : Y.K) (hx : bounded_coordinate_degree Y.τ e x) :
    ∃ P ∈ restrictDegree (Fin n) ℚ (e + A),
      aeval Y.τ P = algebraMap (transfer_of_algebraic_independent_images Y) Y.K (Algebra.trace (transfer_of_algebraic_independent_images Y) Y.K (x * β)) := by
  set u := x * β with h_arg_9824
  have hu : IsIntegral (ring Y.τ) u := hx.1.mul hβ
  have hy := exists_integer_trace_1 Y _ (ring_le_of_generators_mem Y) hu
  obtain ⟨P, hP⟩ := exists_polynomial_of_integral_adjoin Y (Algebra.trace (transfer_of_algebraic_independent_images Y) Y.K u).2 hy
  refine ⟨P, ?_, hP⟩
  rw [mem_restrictDegree]
  intro s hs l
  have exists_weighted_homogeneous_monic_relation : P.degreeOf l ≤ e + A := by
    apply finite_conjugates_of_integral_tuple hp Y l P (e + A)
    have hρ : IsIntegral (ring (exists_chart_for_parameter_fiber Y.τ l)) (u * ((Y.τ l)⁻¹) ^ (e + A)) := by
      by_contra hni
      obtain ⟨O, hO, h⟩ := coordinate_pow_mem_of_homogeneous_system hp Y l _ hni
      apply hO
      rcases h with h | ⟨h1, h2⟩
      · have := O.mul_mem _ _ (hx.2 l O h.1) (h_le_3501 l O h.1)
        convert this using 1
        rw [h_arg_9824, div_mul_div_comm, ← pow_add, div_eq_mul_inv, inv_pow]
      · exact O.mul_mem _ _ (h1 _ hu) (O.pow_mem h2 _)
    have hint := exists_integer_trace_1 Y _ (indicator_transform_mono Y l) hρ
    let c' : transfer_of_algebraic_independent_images Y := ⟨((Y.τ l)⁻¹) ^ (e + A),
      pow_mem ((transfer_of_algebraic_independent_images Y).inv_mem (IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩)) (e + A)⟩
    have hc' : ((Y.τ l)⁻¹) ^ (e + A) = algebraMap (transfer_of_algebraic_independent_images Y) Y.K c' := rfl
    have key : algebraMap (transfer_of_algebraic_independent_images Y) Y.K (Algebra.trace (transfer_of_algebraic_independent_images Y) Y.K (u * algebraMap (transfer_of_algebraic_independent_images Y) Y.K c')) =
        algebraMap (transfer_of_algebraic_independent_images Y) Y.K (Algebra.trace (transfer_of_algebraic_independent_images Y) Y.K u) * algebraMap (transfer_of_algebraic_independent_images Y) Y.K c' := by
      rw [mul_comm u, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul, map_mul, mul_comm]
    rw [hc', key] at hint
    rw [hc', hP]
    exact hint
  exact (degreeOf_le_iff.1 exists_weighted_homogeneous_monic_relation) s hs

theorem restrict_degree_finite_finrank_le (E : ℕ) :
    Module.Finite ℚ (restrictDegree (Fin n) ℚ E) ∧
      finrank ℚ (restrictDegree (Fin n) ℚ E) ≤ (E + 1) ^ n := by
  let s : Set (Fin n →₀ ℕ) := {m | ∀ i, m i ≤ E}
  let g : s → (Fin n → Fin (E + 1)) := fun m i => ⟨m.1 i, Nat.lt_succ_of_le (m.2 i)⟩
  have hg : Function.Injective g := by
    intro m m' h
    apply Subtype.ext
    ext i
    have := congrArg (fun f => (f i : ℕ)) h
    simpa [g] using this
  have _ : Finite s := Finite.of_injective g hg
  let bs := basisRestrictSupport ℚ s
  have hfin : Module.Finite ℚ (restrictSupport ℚ s) := Module.Finite.of_basis bs
  refine ⟨hfin, ?_⟩
  have h1 : finrank ℚ (restrictSupport ℚ s) = Nat.card s := Module.finrank_eq_nat_card_basis bs
  have h2 : Nat.card s ≤ (E + 1) ^ n := by
    refine (Nat.card_le_card_of_injective g hg).trans ?_
    simp [Nat.card_eq_fintype_card]
  exact h1.le.trans h2

theorem prime_specialization_of_uniformizer (hp : FieldExtensionData.valuation_unit_ratio_representation) : ∃ a : ℕ, ∀ (e t : ℕ) (f : Fin t → Y.K),
    LinearIndependent ℚ f → (∀ i, bounded_coordinate_degree Y.τ e (f i)) →
      t ≤ finrank (transfer_of_algebraic_independent_images Y) Y.K * (e + a) ^ n := by
  classical
  have _ := finite_dimensional_over_basis_field Y
  obtain ⟨β, hβ⟩ := exists_integral_field_basis Y
  have hA : ∀ i, ∃ a, ∀ l O, dominant_after_coordinate_inversion Y.τ l O → β i / Y.τ l ^ a ∈ O :=
    fun i => exists_uniform_integral_denominator Y (hβ i)
  choose a ha using hA
  set A := Finset.univ.sup a
  have h_le_3501 : ∀ i l O, dominant_after_coordinate_inversion Y.τ l O → β i / Y.τ l ^ A ∈ O := by
    intro i l O hO
    have hle : a i ≤ A := Finset.le_sup (Finset.mem_univ i)
    have h1 := ha i l O hO
    have h_le_1280 : (Y.τ l)⁻¹ ∈ O := by
      have := chart_ring_subset_valuation_subring hO _ (Algebra.subset_adjoin ⟨l, rfl⟩)
      simpa [exists_chart_for_parameter_fiber] using this
    have h2 : β i / Y.τ l ^ A = β i / Y.τ l ^ a i * ((Y.τ l)⁻¹) ^ (A - a i) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, ← inv_pow, mul_assoc, ← pow_add,
        Nat.add_sub_cancel' hle]
    rw [h2]
    exact O.mul_mem _ _ h1 (O.pow_mem h_le_1280 _)
  refine ⟨A + 1, fun e t f hf hb => ?_⟩
  set E := e + A
  obtain ⟨h_loc_9449, h_arg_11313⟩ := restrict_degree_finite_finrank_le (n := n) E
  let M : Submodule ℚ Y.K := (restrictDegree (Fin n) ℚ E).map (aeval Y.τ).toLinearMap
  have _ : Module.Finite ℚ M := Module.Finite.map _ _
  have h_loc_10811 : finrank ℚ M ≤ (E + 1) ^ n :=
    (Submodule.finrank_map_le _ _).trans h_arg_11313
  let S := Submodule.span ℚ (Set.range f)
  have hS : ∀ x ∈ S, bounded_coordinate_degree Y.τ e x := by
    intro x hx
    have hle : S ≤ bounded_pole_submodule Y e := Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hb i)
    exact hle hx
  let Φ : Fin (finrank (transfer_of_algebraic_independent_images Y) Y.K) → (Y.K →ₗ[ℚ] Y.K) := fun i =>
    (IsScalarTower.toAlgHom ℚ (transfer_of_algebraic_independent_images Y) Y.K).toLinearMap ∘ₗ
      ((Algebra.trace (transfer_of_algebraic_independent_images Y) Y.K).restrictScalars ℚ) ∘ₗ LinearMap.mulRight ℚ (β i)
  have hΦ : ∀ i x, Φ i x = algebraMap (transfer_of_algebraic_independent_images Y) Y.K (Algebra.trace (transfer_of_algebraic_independent_images Y) Y.K (x * β i)) :=
    fun i x => rfl
  have hmem : ∀ i, ∀ x ∈ S, Φ i x ∈ M := by
    intro i x hx
    obtain ⟨P, hP, hPe⟩ := exists_restricted_degree_polynomial Y hp (β i) A (hβ i) (h_le_3501 i) e x (hS x hx)
    exact ⟨P, hP, by rw [hΦ, ← hPe]; rfl⟩
  let Ψ : S →ₗ[ℚ] (Fin (finrank (transfer_of_algebraic_independent_images Y) Y.K) → M) := LinearMap.pi fun i =>
    ((Φ i).domRestrict S).codRestrict M (fun x => hmem i x.1 x.2)
  have hinj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h0 : ∀ i, Algebra.trace (transfer_of_algebraic_independent_images Y) Y.K (x.1 * β i) = 0 := by
      intro i
      have h4 : Φ i x.1 = 0 := by
        have h3 : ((Ψ x i : M) : Y.K) = 0 := by rw [hx]; rfl
        exact h3
      rw [hΦ] at h4
      exact (algebraMap (transfer_of_algebraic_independent_images Y) Y.K).injective (h4.trans (map_zero _).symm)
    have h5 : x.1 = 0 := by
      apply β.traceDual.repr.injective
      ext i
      rw [Module.Basis.traceDual_repr_apply, Algebra.traceForm_apply, h0 i, map_zero]
      rfl
    exact Subtype.ext h5
  have ht : t = finrank ℚ S := by rw [finrank_span_eq_card hf, Fintype.card_fin]
  have abv_100 : finrank ℚ S ≤ finrank ℚ (Fin (finrank (transfer_of_algebraic_independent_images Y) Y.K) → M) :=
    LinearMap.finrank_le_finrank_of_injective hinj
  have h7 : finrank ℚ (Fin (finrank (transfer_of_algebraic_independent_images Y) Y.K) → M) = finrank (transfer_of_algebraic_independent_images Y) Y.K * finrank ℚ M := by
    rw [Module.finrank_pi_fintype]
    simp
  have h_loc_9582 : e + (A + 1) = E + 1 := by omega
  rw [h_loc_9582, ht]
  calc finrank ℚ S ≤ finrank (transfer_of_algebraic_independent_images Y) Y.K * finrank ℚ M := abv_100.trans h7.le
    _ ≤ finrank (transfer_of_algebraic_independent_images Y) Y.K * (E + 1) ^ n := Nat.mul_le_mul_left _ h_loc_10811

end main

end dedekind_weierstrass

theorem dedekind_weierstrass : weierstrass_global_of_dedekind_bound := by
  intro hp n Y
  exact dedekind_weierstrass.prime_specialization_of_uniformizer Y hp

end w_arith.Brody_1
