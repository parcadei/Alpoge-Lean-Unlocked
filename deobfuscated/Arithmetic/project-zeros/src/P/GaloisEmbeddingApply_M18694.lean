module

public import P.GaloisSeries_M82919

@[expose] public section

namespace ExtendedRiemannHypothesis_1.FiniteModularConfigurations

open NumberField NumberField.InfinitePlace IsDedekindDomain

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

namespace DedekindCriteria

open scoped Classical

variable {F : Type} [Field F] [NumberField F] [Algebra F M]

theorem mem_fixing_subgroup_iff (σ : Gal(M/ℚ)) :
    σ ∈ distinguished_galois_subgroup F M ↔ ∀ a : F, σ (algebraMap F M a) = algebraMap F M a :=
  Iff.rfl

noncomputable def conjugate_embedding (φ : M →+* ℂ) (x : Gal(M/ℚ)) : F →+* ℂ :=
  (φ.comp (x : M →+* M)).comp (algebraMap F M)

theorem galois_embedding_apply (φ : M →+* ℂ) (x : Gal(M/ℚ)) (a : F) :
    conjugate_embedding (F := F) φ x a = φ (x (algebraMap F M a)) :=
  rfl

theorem restricted_embedding_eq_iff (φ : M →+* ℂ) (x y : Gal(M/ℚ)) :
    conjugate_embedding (F := F) φ x = conjugate_embedding φ y ↔ x⁻¹ * y ∈ distinguished_galois_subgroup F M := by
  rw [mem_fixing_subgroup_iff]
  constructor
  · intro h a
    have h2 : x (algebraMap F M a) = y (algebraMap F M a) := φ.injective (RingHom.congr_fun h a)
    change x.symm (y (algebraMap F M a)) = algebraMap F M a
    rw [← h2]
    exact x.symm_apply_apply _
  · intro h
    ext a
    rw [galois_embedding_apply, galois_embedding_apply]
    have h2 : x.symm (y (algebraMap F M a)) = algebraMap F M a := h a
    congr 1
    calc x (algebraMap F M a) = x (x.symm (y (algebraMap F M a))) := by rw [h2]
      _ = y (algebraMap F M a) := x.apply_symm_apply _

theorem card_embeddings_extending (φ : M →+* ℂ) (x₀ : Gal(M/ℚ)) :
    Nat.card {x : Gal(M/ℚ) // conjugate_embedding (F := F) φ x = conjugate_embedding φ x₀} = Nat.card (distinguished_galois_subgroup F M) :=
  Nat.card_congr
    { toFun := fun x => ⟨x₀⁻¹ * x.1, (restricted_embedding_eq_iff φ x₀ x.1).1 x.2.symm⟩
      invFun := fun h => ⟨x₀ * h.1, ((restricted_embedding_eq_iff φ x₀ (x₀ * h.1)).2 (by simpa using h.2)).symm⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun h => Subtype.ext (by simp) }

theorem exists_galois_embedding_lift (φ : M →+* ℂ) (η : F →+* ℂ) : ∃ x : Gal(M/ℚ), conjugate_embedding φ x = η := by
  haveI : IsScalarTower ℚ F M := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  haveI : Algebra.IsAlgebraic F M := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  obtain ⟨σ, hσ⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) φ
    (ComplexEmbedding.lift M η) (Subsingleton.elim _ _)
  refine ⟨σ.symm, ?_⟩
  ext a
  exact (RingHom.congr_fun hσ (algebraMap F M a)).trans
    (RingHom.congr_fun (ComplexEmbedding.lift_comp_algebraMap M η) a)

theorem sum_restricted_embeddings (φ : M →+* ℂ) (f : (F →+* ℂ) → ℂ) :
    ∑ x : Gal(M/ℚ), f (conjugate_embedding φ x) = (Nat.card (distinguished_galois_subgroup F M) : ℂ) * ∑ η : F →+* ℂ, f η := by
  rw [← Fintype.sum_fiberwise (conjugate_embedding (F := F) φ) (fun x => f (conjugate_embedding φ x)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun η _ => ?_
  obtain ⟨x₀, rfl⟩ := exists_galois_embedding_lift (F := F) φ η
  rw [Finset.sum_congr rfl fun i _ => congrArg f i.2, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, card_embeddings_extending, nsmul_eq_mul]

theorem conjugate_mem_iff_is_real (φ : M →+* ℂ) {τ : Gal(M/ℚ)} (hτ : ComplexEmbedding.IsConj φ τ)
    (x : Gal(M/ℚ)) :
    x⁻¹ * τ * x ∈ distinguished_galois_subgroup F M ↔ ComplexEmbedding.IsReal (conjugate_embedding (F := F) φ x) := by
  have hc := hτ.comp x
  have key : ∀ a : F, star (conjugate_embedding (F := F) φ x a) =
      φ (x ((x⁻¹ * τ * x) (algebraMap F M a))) := fun a => (hc.eq (algebraMap F M a)).symm
  rw [ComplexEmbedding.isReal_iff, RingHom.ext_iff, mem_fixing_subgroup_iff]
  simp only [ComplexEmbedding.conjugate_coe_eq, Function.comp_apply, starRingEnd_apply, key]
  exact ⟨fun h a => by rw [h a, galois_embedding_apply],
    fun h a => (φ.comp (x : M →+* M)).injective (by simpa [galois_embedding_apply] using h a)⟩

noncomputable def residue_triple_value (c : IdealCharacterData F) (η : F →+* ℂ) : ℂ :=
  if hη : ComplexEmbedding.IsReal η then (if mkReal ⟨η, hη⟩ ∈ c.real_places then -1 else 1) else 0

theorem coefficient_product_eq_indicator_mul {ψ : Gal(M/F) →* ℂˣ} {c : IdealCharacterData F} (hc : galois_character_matches_ideal_character ψ c) (φ : M →+* ℂ)
    {τ : Gal(M/ℚ)} (hτ : ComplexEmbedding.IsConj φ τ) (x : Gal(M/ℚ)) :
    (if h : x⁻¹ * τ * x ∈ distinguished_galois_subgroup F M then ((restrict_galois_character_1 ψ ⟨x⁻¹ * τ * x, h⟩ : ℂˣ) : ℂ) else 0) =
      residue_triple_value c (conjugate_embedding φ x) := by
  by_cases h : x⁻¹ * τ * x ∈ distinguished_galois_subgroup F M
  · have hr := (conjugate_mem_iff_is_real φ hτ x).1 h
    rw [dif_pos h, residue_triple_value, dif_pos hr]
    have hconj : ComplexEmbedding.IsConj (φ.comp (x : M →+* M))
        (distinguished_automorphism (K := F) ⟨x⁻¹ * τ * x, h⟩) := by
      have h3 := hτ.comp x
      ext y
      exact RingHom.congr_fun h3 y
    have h_loc_6245 : (φ.comp (x : M →+* M)).comp (algebraMap F M) =
        (mkReal ⟨conjugate_embedding φ x, hr⟩ : {v : InfinitePlace F // v.IsReal}).1.embedding := by
      rw [mkReal_coe]
      exact (embedding_mk_eq_of_isReal hr).symm
    change ((ψ (distinguished_automorphism ⟨x⁻¹ * τ * x, h⟩) : ℂˣ) : ℂ) = _
    generalize distinguished_automorphism (K := F) ⟨x⁻¹ * τ * x, h⟩ = τ' at hconj ⊢
    have hiff := hc (mkReal ⟨conjugate_embedding φ x, hr⟩) (φ.comp (x : M →+* M)) τ' h_loc_6245 hconj
    have hsq : τ' * τ' = 1 := AlgEquiv.ext fun y => ComplexEmbedding.isConj_apply_apply hconj y
    have hu : ((ψ τ' : ℂˣ) : ℂ) * ((ψ τ' : ℂˣ) : ℂ) = 1 := by
      rw [← Units.val_mul, ← map_mul, hsq, map_one, Units.val_one]
    split_ifs with hA
    · rcases mul_self_eq_one_iff.1 hu with h1 | h1
      · exact absurd (Units.val_eq_one.1 h1) (hiff.1 hA)
      · exact h1
    · have h1 : ψ τ' = 1 := by
        by_contra eva_108
        exact hA (hiff.2 eva_108)
      rw [h1, Units.val_one]
  · rw [dif_neg h, residue_triple_value, dif_neg (mt (conjugate_mem_iff_is_real φ hτ x).2 h)]

theorem sum_archimedean_character_values (c : IdealCharacterData F) :
    ∑ η : F →+* ℂ, residue_triple_value c η = (nrRealPlaces F : ℂ) - 2 * c.real_places.card := by
  rw [← Fintype.sum_subtype_add_sum_subtype ComplexEmbedding.IsReal (residue_triple_value c)]
  have h2 : ∑ a : {η : F →+* ℂ // ¬ComplexEmbedding.IsReal η}, residue_triple_value c a.1 = 0 :=
    Finset.sum_eq_zero fun a _ => by rw [residue_triple_value, dif_neg a.2]
  have h1 : ∑ a : {η : F →+* ℂ // ComplexEmbedding.IsReal η}, residue_triple_value c a.1 =
      ∑ w : {w : InfinitePlace F // w.IsReal}, (if w ∈ c.real_places then (-1 : ℂ) else 1) := by
    rw [← Equiv.sum_comp mkReal]
    exact Finset.sum_congr rfl fun a _ => by rw [residue_triple_value, dif_pos a.2]
  have h3 : ∀ w : {w : InfinitePlace F // w.IsReal},
      (if w ∈ c.real_places then (-1 : ℂ) else 1) = 1 - 2 * (if w ∈ c.real_places then 1 else 0) := by
    intro w
    split_ifs <;> ring
  rw [h1, h2, add_zero, Finset.sum_congr rfl fun w _ => h3 w, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const, Finset.card_univ,
    Finset.filter_mem_eq_inter, Finset.univ_inter, nsmul_eq_mul, mul_one]

end DedekindCriteria

open DedekindCriteria in
theorem archimedean_place_count {F : Type} [Field F] [NumberField F] [Algebra F M] (ψ : Gal(M/F) →* ℂˣ)
    (c : IdealCharacterData F) (hc : galois_character_matches_ideal_character ψ c) (φ : M →+* ℂ) (τ : Gal(M/ℚ))
    (hτ : ComplexEmbedding.IsConj φ τ) :
    ((nrRealPlaces F - c.real_places.card + nrComplexPlaces F : ℕ) : ℂ) =
        (subgroup_character_value_1 (distinguished_galois_subgroup F M) (restrict_galois_character_1 ψ) 1 + subgroup_character_value_1 (distinguished_galois_subgroup F M) (restrict_galois_character_1 ψ) τ) / 2 ∧
      ((c.real_places.card + nrComplexPlaces F : ℕ) : ℂ) =
        (subgroup_character_value_1 (distinguished_galois_subgroup F M) (restrict_galois_character_1 ψ) 1 - subgroup_character_value_1 (distinguished_galois_subgroup F M) (restrict_galois_character_1 ψ) τ) / 2 := by
  classical
  have hH : (Nat.card (distinguished_galois_subgroup F M) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h_loc_12933 : subgroup_character_value_1 (distinguished_galois_subgroup F M) (restrict_galois_character_1 ψ) τ =
      (nrRealPlaces F : ℂ) - 2 * c.real_places.card := by
    simp only [subgroup_character_value_1, induced_function_condition]
    rw [Finset.sum_congr rfl fun x _ => coefficient_product_eq_indicator_mul hc φ hτ x, sum_restricted_embeddings φ (residue_triple_value c), sum_archimedean_character_values,
      ← mul_assoc, inv_mul_cancel₀ hH, one_mul]
  have h_loc_23618 : subgroup_character_value_1 (distinguished_galois_subgroup F M) (restrict_galois_character_1 ψ) 1 =
      (nrRealPlaces F : ℂ) + 2 * nrComplexPlaces F := by
    simp only [subgroup_character_value_1, induced_function_condition]
    have h_loc_5629 : ∀ x : Gal(M/ℚ),
        (if h : x⁻¹ * 1 * x ∈ distinguished_galois_subgroup F M then ((restrict_galois_character_1 ψ ⟨_, h⟩ : ℂˣ) : ℂ) else 0) =
          (fun _ => (1 : ℂ)) (conjugate_embedding (F := F) φ x) := by
      intro x
      have hm : x⁻¹ * 1 * x ∈ distinguished_galois_subgroup F M := by simp
      rw [dif_pos hm]
      have h1 : (⟨x⁻¹ * 1 * x, hm⟩ : distinguished_galois_subgroup F M) = 1 := Subtype.ext (by simp)
      rw [h1, map_one, Units.val_one]
    rw [Finset.sum_congr rfl fun x _ => h_loc_5629 x, sum_restricted_embeddings (F := F) φ (fun _ => (1 : ℂ)), ← mul_assoc, inv_mul_cancel₀ hH,
      one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      NumberField.Embeddings.card, ← card_add_two_mul_card_eq_rank]
    push_cast
    ring
  have hA : c.real_places.card ≤ nrRealPlaces F :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_congr (Equiv.refl _))
  rw [h_loc_23618, h_loc_12933]
  refine ⟨?_, ?_⟩
  · rw [Nat.cast_add, Nat.cast_sub hA]
    ring
  · push_cast
    ring

end ExtendedRiemannHypothesis_1.FiniteModularConfigurations
