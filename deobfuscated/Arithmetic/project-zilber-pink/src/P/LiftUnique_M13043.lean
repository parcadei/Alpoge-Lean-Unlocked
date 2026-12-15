import P.ValuationNeighborhoodCondition_M17130
import P.ExistsSimultaneousValuationWitness_M02833
import P.FgAdjoinAndIsTranscendenceBasis_M53587

set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.weighted_degree_sequence_condition.Int_100
open SiegelGeometry.scalar_extension_condition_1 MvPolynomial Filter Topology

variable {σ L : Type} [Field L] [CharZero L] {T : σ → L}

def rational_polynomial_eval (T : σ → L) : MvPolynomial σ ℚ →+* L := (aeval T : MvPolynomial σ ℚ →ₐ[ℚ] L).toRingHom

@[simp] theorem rational_polynomial_eval_var (i : σ) : rational_polynomial_eval T (X i) = T i := by simp [rational_polynomial_eval]

@[simp] theorem rational_polynomial_eval_const (q : ℚ) : rational_polynomial_eval T (C q) = q := by simp [rational_polynomial_eval]

theorem rational_eval_mem {S : Type} [SetLike S L] [SubringClass S L] (A : S) (h1 : ∀ i, T i ∈ A) (h2 : ∀ q : ℚ, (q : L) ∈ A)
    (f : MvPolynomial σ ℚ) : rational_polynomial_eval T f ∈ A := by
  induction f using MvPolynomial.induction_on with
  | C q => rw [rational_polynomial_eval_const]; exact h2 q
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, rational_polynomial_eval_var]; exact mul_mem hp (h1 i)

theorem mem_section_space_iff_integral {a : L} : a ∈ divisor_section_space_1 T ↔ (rational_polynomial_eval T).IsIntegralElem a := by
  rw [mem_iff_forall_valuation_subrings, is_integral_adjoin_iff_monic_eval_eq_zero]
  exact forall_congr' fun O => ⟨fun h hx => h (fun i => by simpa using hx (X i)) fun q => by simpa using hx (C q),
    fun h h1 h2 => h (rational_eval_mem O h1 h2)⟩

theorem lift_unique_1 {R : Type} [CommRing R] {f g : MvPolynomial σ ℚ →+* R} (h : ∀ i, f (X i) = g (X i)) : f = g :=
  ringHom_ext' (RingHom.ext_rat _ _) h

theorem is_integral_of_comp_injective {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {f : R →+* A} {i : A →+* B}
    (hi : Function.Injective i) {a : A} (h : (i.comp f).IsIntegralElem (i a)) : f.IsIntegralElem a := by
  obtain ⟨p, hp, e⟩ := h
  exact ⟨p, hp, hi (by rw [Polynomial.hom_eval₂, e, map_zero])⟩

theorem integral_elem_map {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {f : R →+* A} (i : A →+* B)
    {a : A} (h : f.IsIntegralElem a) : (i.comp f).IsIntegralElem (i a) := by
  obtain ⟨p, hp, e⟩ := h
  exact ⟨p, hp, by rw [← Polynomial.hom_eval₂, e, map_zero]⟩

def eval_to_adjoin (T : σ → L) : MvPolynomial σ ℚ →+* divisor_section_space_1 T := (rational_polynomial_eval T).codRestrict _ (rational_eval_mem _ (coordinate_mem_generated T) (rat_cast_mem T))

theorem eval_to_adjoin_is_integral : (eval_to_adjoin T).IsIntegral := fun a =>
  is_integral_of_comp_injective (i := (divisor_section_space_1 T).subtype) Subtype.val_injective (mem_section_space_iff_integral.1 a.2)

theorem comp_eval_to_adjoin {F : Type} [Field F] [CharZero F] (φ : divisor_section_space_1 T →+* F) :
    φ.comp (eval_to_adjoin T) = rational_polynomial_eval fun i => val φ (T i) :=
  lift_unique_1 fun i => by
    rw [rational_polynomial_eval_var, val_of_cross_mul φ (coordinate_mem_generated T i)]
    exact congrArg φ (Subtype.ext (rational_polynomial_eval_var i))

theorem val_rational_polynomial_eval {F : Type} [Field F] [CharZero F] (φ : divisor_section_space_1 T →+* F) (f : MvPolynomial σ ℚ) :
    val φ (rational_polynomial_eval T f) = rational_polynomial_eval (fun i => val φ (T i)) f := by
  rw [← comp_eval_to_adjoin]; exact val_of_cross_mul φ (eval_to_adjoin T f).2

theorem eval_eq_zero_of_specialization {F : Type} [Field F] [CharZero F] (φ : divisor_section_space_1 T →+* F) {a : L} (ha : a ∈ divisor_section_space_1 T)
    {p : Polynomial (MvPolynomial σ ℚ)} (h : p.eval₂ (rational_polynomial_eval T) a = 0) :
    p.eval₂ (rational_polynomial_eval fun i => val φ (T i)) (val φ a) = 0 := by
  have : p.eval₂ (eval_to_adjoin T) ⟨a, ha⟩ = 0 := Subtype.ext ((Polynomial.hom_eval₂ p (eval_to_adjoin T) (divisor_section_space_1 T).subtype _).trans h)
  rw [← comp_eval_to_adjoin, val_of_cross_mul φ ha, ← Polynomial.hom_eval₂, this, map_zero]

theorem algebraic_mem_section_space {a : L} (h : IsAlgebraic ℚ a) : a ∈ divisor_section_space_1 T := by
  obtain ⟨p, hp, e⟩ := h.isIntegral
  exact mem_integral_closure_of_monic_root (hp.map (algebraMap ℚ L)) (fun k => by rw [Polynomial.coeff_map]; exact rat_cast_mem T _)
    (by rwa [Polynomial.eval_map])

theorem injective_of_integral_comp {R B C : Type} [CommRing R] [Nontrivial R] [CommRing B] [IsDomain B] [CommRing C] {j : R →+* B}
    (hj : j.IsIntegral) (e : B →+* C) (h : Function.Injective (e.comp j)) : Function.Injective e := by
  letI := j.toAlgebra
  haveI : Algebra.IsIntegral R B := ⟨hj⟩
  rw [RingHom.injective_iff_ker_eq_bot] at h ⊢
  exact Ideal.eq_bot_of_comap_eq_bot (R := R) h

theorem exists_extrema_of_bounded_zpow {F : Type} [Field F] [CharZero F] (hT : IsTranscendenceBasis ℚ T) (φ : divisor_section_space_1 T →+* F)
    (hφ : AlgebraicIndependent ℚ fun i => val φ (T i)) : ∃ j : L →+* F, ∀ a ∈ divisor_section_space_1 T, j a = val φ a := by
  have hinj : Function.Injective φ := injective_of_integral_comp eval_to_adjoin_is_integral φ (by rw [comp_eval_to_adjoin]; exact hφ)
  have hle : ∀ x : Algebra.adjoin ℚ (Set.range T), (x : L) ∈ divisor_section_space_1 T := by
    rintro ⟨x, hx⟩
    rw [Algebra.adjoin_range_eq_range_aeval] at hx
    obtain ⟨f, rfl⟩ := hx
    exact (eval_to_adjoin T f).2
  haveI : IsFractionRing (divisor_section_space_1 T) L := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨y, hy, p, hp, e⟩ := (hT.isAlgebraic.1 z).exists_integral_multiple
    refine ⟨⟨y • z, mem_integral_closure_of_monic_root (hp.map (algebraMap _ L)) (fun k => by rw [Polynomial.coeff_map]; exact hle _)
      (by rwa [Polynomial.eval_map])⟩, ⟨y, hle y⟩, ?_⟩
    have hy' : (y : L) ≠ 0 := fun h => hy (Subtype.ext h)
    show z = (y : L) * z / y
    field_simp
  exact ⟨IsFractionRing.lift hinj, fun a ha => by
    rw [val_of_cross_mul φ ha]; exact IsFractionRing.lift_algebraMap hinj ⟨a, ha⟩⟩

theorem exists_ring_hom_lift_1 {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (j : A →+* C)
    (hj : Function.Injective j) (e : B →+* C) (h : ∀ b, ∃ a, j a = e b) : ∃ ι : B →+* A, ∀ b, j (ι b) = e b := by
  choose f hf using h
  exact ⟨⟨⟨⟨f, hj (by simp [hf])⟩, fun a b => hj (by simp [hf])⟩, hj (by simp [hf]), fun a b => hj (by simp [hf])⟩, hf⟩

variable [IsAlgClosed L]

theorem exists_section_of_integral_element {F : Type} [Field F] (j : L →+* F) {x : F} (h : (j.comp (rational_polynomial_eval T)).IsIntegralElem x) :
    ∃ a ∈ divisor_section_space_1 T, j a = x := by
  obtain ⟨p, hp, e⟩ := id h
  obtain ⟨a, rfl⟩ := (IsAlgClosed.splits (p.map (rational_polynomial_eval T))).mem_range_of_isRoot (hp.map _).ne_zero (i := j) (x := x)
    (by rwa [Polynomial.IsRoot, Polynomial.map_map, Polynomial.eval_map])
  exact ⟨a, mem_section_space_iff_integral.2 (is_integral_of_comp_injective j.injective h), rfl⟩

theorem exists_action_comp_embedding {F : Type} [Field F] (hT : IsTranscendenceBasis ℚ T) (j j' : L →+* F)
    (h : ∀ i, j' (T i) = j (T i)) : ∃ g : L ≃ₐ[matrix_submodule T] L, ∀ a, j (g a) = j' a := by
  haveI := hT.isAlgebraic_field
  have hK : j'.comp (algebraMap (matrix_submodule T) L) = j.comp (algebraMap (matrix_submodule T) L) := by
    ext ⟨b, hb⟩
    show j' b = j b
    induction hb using IntermediateField.adjoin_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h i
    | algebraMap q => exact DFunLike.congr_fun (RingHom.ext_rat (j'.comp (algebraMap ℚ L)) (j.comp (algebraMap ℚ L))) q
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]
  obtain ⟨ι, hι⟩ := exists_ring_hom_lift_1 j j.injective j' fun b => by
    obtain ⟨p, hp, e⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := matrix_submodule T) b).isIntegral
    exact (IsAlgClosed.splits (p.map (algebraMap (matrix_submodule T) L))).mem_range_of_isRoot (hp.map _).ne_zero
      (by rw [Polynomial.IsRoot, Polynomial.map_map, Polynomial.eval_map, ← hK, ← Polynomial.hom_eval₂, e, map_zero])
  let ι' : L →ₐ[matrix_submodule T] L := { ι with commutes' := fun b => j.injective ((hι _).trans (DFunLike.congr_fun hK b)) }
  exact ⟨AlgEquiv.ofBijective ι' (Algebra.IsAlgebraic.algHom_bijective ι'), hι⟩

theorem augmented_inverse_integrality (hE : intermediate_field_matrix_condition_4) {𝒜 : Type} [CommRing 𝒜] [IsDomain 𝒜] (hT : AlgebraicIndependent ℚ T)
    (augmented_inverse_family : MvPolynomial σ ℚ →+* 𝒜) (e₀ : 𝒜 →+* ℂ) (j : L →+* ℂ) (hj : e₀.comp augmented_inverse_family = j.comp (rational_polynomial_eval T)) :
    (∀ b, augmented_inverse_family.IsIntegralElem b → ∃ a ∈ divisor_section_space_1 T, j a = e₀ b) ∧ ∀ e : 𝒜 →+* ℂ, ∃ ψ : divisor_section_space_1 T →+* ℂ,
      ∀ b, augmented_inverse_family.IsIntegralElem b → ∀ a, j a = e₀ b → val ψ a = e b := by
  have h1 : ∀ b, augmented_inverse_family.IsIntegralElem b → ∃ a ∈ divisor_section_space_1 T, j a = e₀ b := fun b hb => exists_section_of_integral_element j (hj ▸ integral_elem_map e₀ hb)
  refine ⟨h1, fun e => ?_⟩
  letI := augmented_inverse_family.toAlgebra
  let B := (integralClosure (MvPolynomial σ ℚ) 𝒜).toSubring
  let h_loc_12167 : MvPolynomial σ ℚ →+* B := augmented_inverse_family.codRestrict B fun f => augmented_inverse_family.isIntegralElem_map
  have hB : h_loc_12167.IsIntegral := fun b => is_integral_of_comp_injective (i := B.subtype) Subtype.val_injective b.2
  have hinj : Function.Injective (e₀.comp B.subtype) := injective_of_integral_comp hB _ (by
    show Function.Injective (e₀.comp augmented_inverse_family)
    rw [hj]; exact j.injective.comp hT)
  have hji : Function.Injective (j.comp (divisor_section_space_1 T).subtype) := j.injective.comp Subtype.val_injective
  obtain ⟨ι, hι⟩ := exists_ring_hom_lift_1 _ hji (e₀.comp B.subtype) fun b =>
    let ⟨a, ha, e⟩ := h1 b b.2; ⟨⟨a, ha⟩, e⟩
  have hc : ι.comp h_loc_12167 = eval_to_adjoin T := RingHom.ext fun f => hji ((hι _).trans (DFunLike.congr_fun hj f))
  obtain ⟨ψ, hψ⟩ := hE B (divisor_section_space_1 T) ℂ ι (e.comp B.subtype) (RingHom.IsIntegral.tower_top h_loc_12167 ι (hc ▸ eval_to_adjoin_is_integral)) fun b hb => by
    have : b = 0 := hinj (by rw [← hι, RingHom.mem_ker.1 hb, map_zero, map_zero])
    rw [this]; exact zero_mem _
  refine ⟨ψ, fun b hb a ha => ?_⟩
  have : a = ι ⟨b, hb⟩ := j.injective (ha.trans (hι ⟨b, hb⟩).symm)
  rw [this, val_of_cross_mul ψ (ι ⟨b, hb⟩).2]
  exact DFunLike.congr_fun hψ ⟨b, hb⟩

theorem exists_integral_fourth_power_expansion {R 𝒜 ι κ : Type} [CommRing R] [CommRing 𝒜] [IsDomain 𝒜] [Fintype κ] (augmented_inverse_family : R →+* 𝒜)
    (u : ι → 𝒜) (hf : (Set.range u).Finite)
    (h : ∀ a, ∃ (c : κ → 𝒜) (b : κ → ι), (∀ m, augmented_inverse_family.IsIntegralElem (c m)) ∧ u a ^ 4 = ∑ m, c m * u (b m)) (a : ι) :
    augmented_inverse_family.IsIntegralElem (u a) := by
  let i := algebraMap 𝒜 (FractionRing 𝒜)
  refine is_integral_of_comp_injective (i := i) (IsFractionRing.injective _ _) ((is_integral_adjoin_iff_monic_eval_eq_zero _).2 fun O hO => ?_)
  obtain ⟨_, ⟨a₀, rfl⟩, hm⟩ := Set.exists_max_image _ (fun x => O.valuation (i x)) hf ⟨_, a, rfl⟩
  refine (O.valuation_le_one_iff _).1 ((hm _ ⟨a, rfl⟩).trans (not_lt.1 fun hlt => ?_))
  obtain ⟨c, b, hc, e⟩ := h a₀
  have h1 : O.valuation (i (u a₀)) ^ 4 ≤ O.valuation (i (u a₀)) ^ 1 := by
    rw [← map_pow, ← map_pow, e, map_sum, pow_one]
    refine O.valuation.map_sum_le fun m _ => ?_
    rw [map_mul, map_mul]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 ((is_integral_adjoin_iff_monic_eval_eq_zero _).1 (integral_elem_map i (hc m)) O hO))).trans
      (hm _ ⟨_, rfl⟩)
  exact absurd h1 (not_le.2 (pow_lt_pow_right₀ hlt (by norm_num)))

end SiegelGeometry.weighted_degree_sequence_condition.Int_100
