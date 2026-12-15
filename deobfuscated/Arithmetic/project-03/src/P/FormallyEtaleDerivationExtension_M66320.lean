module
public import P.DedekindExtensionCondition_M18511

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open NumberField

private theorem form_eq_of_coeff_eq {g : ℕ} {L K : Type} [Field L] [Field K] [Algebra L K]
    {m n : AffineFunctionFieldModel L K g} (hc : ∀ j, (n.coord j : K) = m.coord j)
    (hf : (n.coeff : K) = m.coeff) : n.gram_form_eq_quadratic_of_sum = m.gram_form_eq_quadratic_of_sum := by
  simp only [AffineFunctionFieldModel.gram_form_eq_quadratic_of_sum, hc, hf]

private theorem form_eq_smul_of_coeff_eq {g : ℕ} {L K : Type} [Field L] [Field K] [Algebra L K]
    {m n : AffineFunctionFieldModel L K g} (b : K) (hc : ∀ j, (n.coord j : K) = m.coord j)
    (hf : (n.coeff : K) = b * m.coeff) : n.gram_form_eq_quadratic_of_sum = b • m.gram_form_eq_quadratic_of_sum := by
  simp only [AffineFunctionFieldModel.gram_form_eq_quadratic_of_sum, hc, hf, mul_smul]

private theorem number_field_endomorphism_bijective_1 {L : Type} [Field L] [NumberField L] (f : L →+* L) :
    Function.Bijective f :=
  AlgHom.bijective f.toRatAlgHom

private theorem exists_descended_action {L E' : Type} [Field L] [NumberField L] [Field E'] [Algebra L E']
    (Γ : E' ≃+* E') (hΓ : ∀ a : L, Γ (algebraMap L E' a) ∈ Set.range (algebraMap L E')) :
    ∃ γ : L ≃+* L, ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a) := by
  choose f hf using hΓ
  have inj := (algebraMap L E').injective
  let F : L →+* L :=
    { toFun := f
      map_one' := inj (by rw [hf, map_one, map_one])
      map_mul' := fun a b => inj (by rw [hf, map_mul, map_mul, map_mul, hf, hf])
      map_zero' := inj (by rw [hf, map_zero, map_zero])
      map_add' := fun a b => inj (by rw [hf, map_add, map_add, map_add, hf, hf]) }
  exact ⟨RingEquiv.ofBijective F (number_field_endomorphism_bijective_1 F), fun a => (hf a).symm⟩

private theorem formally_etale_derivation_extension {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (t : K →+* ℂ) : ∃ s : L →+* ℂ, s.comp (algebraMap K L) = t := by
  let : Algebra K ℂ := t.toAlgebra
  have : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  let s : L →ₐ[K] ℂ := IsAlgClosed.lift
  exact ⟨s.toRingHom, s.comp_algebraMap⟩

private def rescale_affine_model {g : ℕ} {K E : Type} [Field K] [Field E] [Algebra K E]
    (m : AffineFunctionFieldModel K E g) (b : E) (hb : b ≠ 0) : AffineFunctionFieldModel K E g where
  ring := m.ring ⊔ Algebra.adjoin K {b}
  algebra_map_compatibility := m.algebra_map_compatibility.sup ⟨{b}, by rw [Finset.coe_singleton]⟩
  isFractionRing := by
    have := m.isFractionRing
    refine IsFractionRing.of_field _ _ fun z => ?_
    obtain ⟨x, y, _, rfl⟩ := IsFractionRing.div_surjective (A := m.ring) z
    exact ⟨Subalgebra.inclusion le_sup_left x, Subalgebra.inclusion le_sup_left y, rfl⟩
  coord j := Subalgebra.inclusion le_sup_left (m.coord j)
  isTranscendenceBasis := m.isTranscendenceBasis
  coeff := ⟨b * m.coeff, mul_mem (le_sup_right (a := m.ring)
    (Algebra.subset_adjoin (Set.mem_singleton b))) (le_sup_left (b := Algebra.adjoin K {b})
    m.coeff.2)⟩
  coeff_ne_zero := by
    intro h
    have h' : b * (m.coeff : E) = 0 := congrArg Subtype.val h
    rcases mul_eq_zero.1 h' with h'' | h''
    · exact hb h''
    · exact m.coeff_ne_zero (Subtype.ext h'')

private theorem regular_model_transfer {g : ℕ} {K L E E' : Type} [Field K] [Field L] [NumberField L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E')
    (h_le_66 : theta_number_field_condition) (h_mem_2065 : theta_arithmetic_hypothesis)
    (h_loc_17868 : ∀ m m' : AffineFunctionFieldModel L E' g, m.Regular_1 → m'.Regular_1 →
      ∃ a : L, a ≠ 0 ∧ m.gram_form_eq_quadratic_of_sum = algebraMap L E' a • m'.gram_form_eq_quadratic_of_sum)
    (m₀ : AffineFunctionFieldModel K E g) (m₀' m₁ : AffineFunctionFieldModel L E' g) (hm₁ : m₁.Regular_1)
    (hc : ∀ j, (m₀'.coord j : E') = φ (m₀.coord j)) (hf : (m₀'.coeff : E') = φ m₀.coeff)
    (e : E') (he : e ≠ 0) (h1 : m₁.gram_form_eq_quadratic_of_sum ≠ 0) (complex_function_pairing : m₀'.gram_form_eq_quadratic_of_sum = e • m₁.gram_form_eq_quadratic_of_sum)
    (Γ : E' ≃+* E') (hΓ : field_embedding_automorphism_compatibility (L := L) φ Γ) :
    ∃ c : L, Γ e⁻¹ = algebraMap L E' c * e⁻¹ := by
  obtain ⟨γ, hγ⟩ := exists_descended_action Γ hΓ.2
  obtain ⟨n₀, h_le_2095, h_arg_7492, -⟩ := h_le_66 g L E' γ Γ hγ m₀'
  obtain ⟨n₁, h_arg_5298, h_arg_6300, h_arg_10483⟩ := h_le_66 g L E' γ Γ hγ m₁
  have hn₀ : n₀.gram_form_eq_quadratic_of_sum = m₀'.gram_form_eq_quadratic_of_sum :=
    form_eq_of_coeff_eq (fun j => by rw [h_le_2095, hc, hΓ.1]) (by rw [h_arg_7492, hf, hΓ.1])
  have hreg : n₁.Regular_1 := fun s => by rw [h_arg_10483]; exact hm₁ _
  obtain ⟨κ, hκ, h_arg_5826⟩ := h_loc_17868 n₁ m₁ hreg hm₁
  have hconj := h_mem_2065 g L E' γ Γ hγ m₀' m₁ n₀ n₁ e h_le_2095 h_arg_7492 h_arg_5298 h_arg_6300 complex_function_pairing
  rw [hn₀, complex_function_pairing, h_arg_5826, smul_smul] at hconj
  have heq : e = Γ e * algebraMap L E' κ := smul_left_injective E' h1 hconj
  have hκ' : algebraMap L E' κ ≠ 0 := (map_ne_zero _).2 hκ
  refine ⟨κ, ?_⟩
  rw [map_inv₀]
  have h_ne_zero_1006 : Γ e ≠ 0 := (map_ne_zero Γ).2 he
  field_simp
  linear_combination heq

theorem finite_place_condition_holds_4 : finite_place_condition_32 := by
  intro hBC hCD h_le_66 h_arg_11501 h_mem_2065 g K L E E' _ _ _ _ _ _ _ _ _ _ φ hcomp h_loc_17868 h_arg_12845 ⟨m₁, hm₁⟩ ⟨m₀⟩
  have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  obtain ⟨m₀', hc₀, hf₀, -⟩ := hBC g K L E E' φ hcomp m₀
  obtain ⟨-, e, he, complex_function_pairing⟩ := h_arg_11501 g L E' m₀' m₁
  have h1 : m₁.gram_form_eq_quadratic_of_sum ≠ 0 := (h_arg_11501 g L E' m₁ m₀').1
  obtain ⟨l, hl, b, hb⟩ := hCD K L E E' φ hcomp e⁻¹ (inv_ne_zero he)
    (regular_model_transfer φ h_le_66 h_mem_2065 h_loc_17868 m₀ m₀' m₁ hm₁ hc₀ hf₀ e he h1 complex_function_pairing)
  have analytic_polynomial_condition_of_special_linear : b ≠ 0 := by
    intro h
    rw [h, map_zero, eq_comm, mul_eq_zero] at hb
    rcases hb with h' | h'
    · exact hl ((map_eq_zero _).1 h')
    · exact inv_ne_zero he h'
  let m := rescale_affine_model m₀ b analytic_polynomial_condition_of_special_linear
  obtain ⟨m', hc', hf', hs'⟩ := hBC g K L E E' φ hcomp m
  have h_loc_6303 : m'.gram_form_eq_quadratic_of_sum = algebraMap L E' l • m₁.gram_form_eq_quadratic_of_sum := by
    have h2 : m'.gram_form_eq_quadratic_of_sum = φ b • m₀'.gram_form_eq_quadratic_of_sum :=
      form_eq_smul_of_coeff_eq (φ b) (fun j => by rw [hc', hc₀]; rfl)
        (by rw [hf', hf₀]; exact map_mul φ b m₀.coeff)
    rw [h2, hb, complex_function_pairing, smul_smul, mul_assoc, inv_mul_cancel₀ he, mul_one]
  have hm' : m'.Regular_1 := h_arg_12845 m' m₁ l hl h_loc_6303 hm₁
  refine ⟨m, fun t => ?_, m', hm', hc', hf', hs'⟩
  obtain ⟨s, rfl⟩ := formally_etale_derivation_extension (L := L) t
  rw [← hs']
  exact hm' s

end w_arith.AbelianHeights_1
