import P.ExistsRightInverseMinorBound_M05259
import P.ExistsExponentialCountingParameters_M28784

open MvPolynomial

namespace w_arith.PolynomialLinearAlgebra_1.Cone

variable {L M : Type} [Field L] [Field M]

private lemma map_aeval_int {σ : Type} (ρ : L →+* M) (x : σ → L) (P : MvPolynomial σ ℤ) :
    ρ (aeval x P) = aeval (ρ ∘ x) P := by
  exact comp_aeval_apply x ρ.toIntAlgHom P

private lemma valuation_le_iff_div_mem (O : ValuationSubring M) (a b : M) :
    O.valuation a ≤ O.valuation b ↔ (b = 0 ∧ a = 0) ∨ (b ≠ 0 ∧ a / b ∈ O) := by
  by_cases hb : b = 0
  · subst hb
    simp
  · have hvb : 0 < O.valuation b := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hb)
    rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ hvb]
    simp [hb]

private lemma comap_valuation_le_iff_1 (ρ : L →+* M) (O : ValuationSubring M) (a b : L) :
    (O.comap ρ).valuation a ≤ (O.comap ρ).valuation b ↔ O.valuation (ρ a) ≤ O.valuation (ρ b) := by
  rw [valuation_le_iff_div_mem, valuation_le_iff_div_mem, ValuationSubring.mem_comap, map_div₀]
  simp only [map_eq_zero, ne_eq]

private lemma comap_valuation_eq_one_iff_map_eq_one (ρ : L →+* M) (O : ValuationSubring M) (a : L) :
    (O.comap ρ).valuation a = 1 ↔ O.valuation (ρ a) = 1 := by
  rw [← map_one (O.comap ρ).valuation, ← map_one O.valuation, ← map_one ρ, le_antisymm_iff, le_antisymm_iff,
    comap_valuation_le_iff_1, comap_valuation_le_iff_1]

namespace System

variable (Q : System)

private lemma generic_point_comp_iff (ρ : L →+* M) (x : Fin Q.N → L) : Q.DifferentialGenericPoint (ρ ∘ x) ↔ Q.DifferentialGenericPoint x := by
  simp only [DifferentialGenericPoint, ← map_aeval_int, map_eq_zero_iff ρ ρ.injective, ne_eq]

private lemma filtered_image_map (ρ : L →+* M) (x : Fin Q.N → L) {z : Fin Q.r × (Fin Q.N → L)} (hz : z ∈ Q.filtered_piece_le_homogeneous_image x) :
    (z.1, ρ ∘ z.2) ∈ Q.filtered_piece_le_homogeneous_image (ρ ∘ x) := by
  obtain ⟨b, hb⟩ := hz
  refine ⟨ρ ∘ b, fun i => ?_⟩
  have h : Sum.elim (ρ ∘ x) (Sum.elim (ρ ∘ z.2) (ρ ∘ b)) = ρ ∘ Sum.elim x (Sum.elim z.2 b) := by
    funext j
    rcases j with j | j | j <;> rfl
  rw [h, ← map_aeval_int, hb i, map_zero]

private lemma filtered_piece_image (ρ : L →+* M) (x : Fin Q.N → L) (hx : Q.finite_lattice_configuration x) :
    Q.filtered_piece_le_homogeneous_image (ρ ∘ x) = (fun z : Fin Q.r × (Fin Q.N → L) => (z.1, ρ ∘ z.2)) '' Q.filtered_piece_le_homogeneous_image x := by
  ext z
  constructor
  · intro hz
    obtain ⟨z', hz', rfl⟩ := hx M ρ z hz
    exact ⟨z', hz', rfl⟩
  · rintro ⟨z', hz', rfl⟩
    exact Q.filtered_image_map ρ x hz'

end System

theorem valued_field_polynomial_criterion : valued_multivariate_condition := by
  intro Q L M _ _ ρ x
  refine ⟨Q.generic_point_comp_iff ρ x, fun z hz => Q.filtered_image_map ρ x hz, fun hx => ?_⟩
  have himage := Q.filtered_piece_image ρ x hx
  have hinj : Function.Injective fun z : Fin Q.r × (Fin Q.N → L) => (z.1, ρ ∘ z.2) := by
    rintro ⟨S, z⟩ ⟨S', z'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    exact Prod.ext rfl (funext fun p => ρ.injective (congrFun h p))
  refine ⟨?_, ?_, fun O => ⟨fun a => ?_, ?_⟩⟩
  · intro L' _ ρ' z hz
    obtain ⟨z', hz', rfl⟩ := hx L' (ρ'.comp ρ) z hz
    exact ⟨(z'.1, ρ ∘ z'.2), Q.filtered_image_map ρ x hz', rfl⟩
  · rw [himage, hinj.injOn.encard_image]
  · simp only [System.rooted_direction_relation, himage, Set.forall_mem_image, Function.comp_apply, ← map_zpow₀,
      comap_valuation_le_iff_1]
  · simp only [System.Num_100, himage, Set.exists_mem_image, Function.comp_apply, ← map_aeval_int,
      comap_valuation_eq_one_iff_map_eq_one, ValuationSubring.mem_comap]

end w_arith.PolynomialLinearAlgebra_1.Cone
