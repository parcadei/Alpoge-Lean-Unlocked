import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.GaloisCharacterOnIdealMul_M43736
import P.CardGaloisIndexType_M27301
import P.IdealGaloisConditionOfMaximal_M13739
import P.IsCyclicOfInjectiveCharacter_M75715

namespace Deduction_1

namespace two_operator_vanishing_principle

open NumberField NumberField.InfinitePlace

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

private theorem mul_comm_of_injective_character_1 (ψ : Gal(L/K) →* ℂˣ) (hψ : Function.Injective ψ)
    (a b : Gal(L/K)) : a * b = b * a :=
  hψ (by rw [map_mul, map_mul, mul_comm])

private theorem maximal_ideal_ne_bot (p : Ideal (𝓞 K)) (hp : p.IsMaximal) : p ≠ ⊥ := by
  rintro rfl
  exact RingOfIntegers.not_isField K (Ring.isField_iff_maximal_bot.mpr hp)

private theorem galois_character_eq_value (ψ : Gal(L/K) →* ℂˣ) (I : Ideal (𝓞 K)) :
    ∃ g : Gal(L/K), galois_character_on_ideal K L ψ I = ψ g := by
  unfold galois_character_on_ideal
  generalize UniqueFactorizationMonoid.normalizedFactors I = s
  induction s using Multiset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | cons a s ih =>
    obtain ⟨g, hg⟩ := ih
    exact ⟨frobenius_scaling_of_pow_mem_subring K L a * g, by rw [Multiset.map_cons, Multiset.prod_cons, hg, map_mul, Units.val_mul]⟩

private theorem exists_coprime_ideal_character_one (ψ : Gal(L/K) →* ℂˣ) (m : Ideal (𝓞 K)) :
    ∃ I : Ideal (𝓞 K), I ≠ ⊥ ∧ IsCoprime I m ∧ galois_character_on_ideal K L ψ I = ψ 1 :=
  ⟨⊤, top_ne_bot, (valuation_matches_extension.top_ne_bot_and_coprime m).2, by rw [galois_character_top, map_one, Units.val_one]⟩

private theorem exists_coprime_ideal_of_frobenius (ψ : Gal(L/K) →* ℂˣ) (m : Ideal (𝓞 K))
    (hsurj : Subgroup.closure {g : Gal(L/K) | ∃ p : Ideal (𝓞 K), p.IsMaximal ∧
      ¬ ideal_galois_condition K L p ∧ IsCoprime p m ∧ frobenius_scaling_of_pow_mem_subring K L p = g} = ⊤) (g : Gal(L/K)) :
    ∃ I : Ideal (𝓞 K), I ≠ ⊥ ∧ IsCoprime I m ∧ galois_character_on_ideal K L ψ I = ψ g := by
  have hg : g ∈ Subgroup.closure {g : Gal(L/K) | ∃ p : Ideal (𝓞 K), p.IsMaximal ∧
      ¬ ideal_galois_condition K L p ∧ IsCoprime p m ∧ frobenius_scaling_of_pow_mem_subring K L p = g} := hsurj ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨p, hp, -, projection_intertwines_matrix, rfl⟩ := hx
    exact ⟨p, maximal_ideal_ne_bot p hp, projection_intertwines_matrix,
      ideal_character_eq_frobenius ψ hp (maximal_ideal_ne_bot p hp)⟩
  | one => exact exists_coprime_ideal_character_one ψ m
  | mul x y _ _ hx hy =>
    obtain ⟨I, hI0, hIm, hI⟩ := hx
    obtain ⟨J, h_loc_16021, h_mem_2078, blo_104⟩ := hy
    obtain ⟨h0, hc⟩ := valuation_matches_extension.mul_ne_bot_and_coprime ⟨hI0, hIm⟩ ⟨h_loc_16021, h_mem_2078⟩
    exact ⟨I * J, h0, hc, by rw [galois_character_on_ideal_mul ψ hI0 h_loc_16021, hI, blo_104, map_mul, Units.val_mul]⟩
  | inv x _ hx =>
    obtain ⟨I, hI0, hIm, hI⟩ := hx
    have ten_101 : ∀ n : ℕ, ∃ J : Ideal (𝓞 K), J ≠ ⊥ ∧ IsCoprime J m ∧
        galois_character_on_ideal K L ψ J = ψ (x ^ n) := by
      intro n
      induction n with
      | zero => rw [pow_zero]; exact exists_coprime_ideal_character_one ψ m
      | succ n ihn =>
        obtain ⟨J, h_loc_16021, h_mem_2078, blo_104⟩ := ihn
        obtain ⟨h0, hc⟩ := valuation_matches_extension.mul_ne_bot_and_coprime ⟨h_loc_16021, h_mem_2078⟩ ⟨hI0, hIm⟩
        exact ⟨J * I, h0, hc, by
          rw [galois_character_on_ideal_mul ψ h_loc_16021 hI0, blo_104, hI, pow_succ, map_mul, Units.val_mul]⟩
    have hinv : x⁻¹ = x ^ (orderOf x - 1) :=
      inv_eq_of_mul_eq_one_left (by rw [pow_sub_one_mul (orderOf_pos x).ne', pow_orderOf_eq_one])
    rw [hinv]
    exact ten_101 _

private theorem card_character_range_eq_finrank (ψ : Gal(L/K) →* ℂˣ) (hψ : Function.Injective ψ) :
    Nat.card (Set.range fun g : Gal(L/K) => (ψ g : ℂ)) = Module.finrank K L := by
  rw [← Nat.card_congr (Equiv.ofInjective (fun g : Gal(L/K) => (ψ g : ℂ))
      (Units.val_injective.comp hψ))]
  convert IsGalois.card_aut_eq_finrank K L using 1

private theorem finite_galois_index (m : Ideal (𝓞 K)) (hidx : ideal_index_2 K L m = Module.finrank K L) :
    Finite (valuation_matches_extension.galois_index_type K L m) := by
  apply Nat.finite_of_card_ne_zero
  rw [valuation_matches_extension.card_galois_index_type, hidx]
  exact Module.finrank_pos.ne'


theorem ideal_index_of_generators (ψ : Gal(L/K) →* ℂˣ) (hψ : Function.Injective ψ)
    {m : Ideal (𝓞 K)} (hm : m ≠ ⊥)
    (h_loc_23217 : ∀ p : Ideal (𝓞 K), p.IsMaximal → ideal_galois_condition K L p → m ≤ p)
    (hidx : ideal_index_2 K L m = Module.finrank K L)
    (hsurj : Subgroup.closure {g : Gal(L/K) | ∃ p : Ideal (𝓞 K), p.IsMaximal ∧
      ¬ ideal_galois_condition K L p ∧ IsCoprime p m ∧ frobenius_scaling_of_pow_mem_subring K L p = g} = ⊤)
    (h : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I m → ideal_congruent K L m I ⊤ →
      galois_character_on_ideal K L ψ I = 1) :
    ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I m →
      (galois_character_on_ideal K L ψ I = 1 ↔ ideal_congruent K L m I ⊤) := by
  classical
  intro I hI0 hIm
  have := finite_galois_index m hidx
  have hab : ∀ a b : Gal(L/K), a * b = b * a := mul_comm_of_injective_character_1 ψ hψ
  have hlo_136 : ∀ a : 𝓞 K, ideal_element_condition_3 K L m a → galois_character_on_ideal K L ψ (Ideal.span {a}) = 1 := by
    intro a ha
    have h0 : Ideal.span {a} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact ha.1
    refine h _ h0 (valuation_matches_extension.span_ne_bot_and_coprime ha.1 ha.2.1).2
      ⟨1, a, ⊤, ⊤, valuation_matches_extension.ideal_condition_one_1 m, ha, top_ne_bot, top_ne_bot, ?_, ?_, ?_⟩
    · rw [← Ideal.one_eq_top]; exact isCoprime_one_left
    · rw [← Ideal.one_eq_top]; exact isCoprime_one_left
    · simp [Ideal.relNorm_top]
  have hconst : ∀ J J' : Ideal (𝓞 K), J ≠ ⊥ → J' ≠ ⊥ → ideal_congruent K L m J J' →
      galois_character_on_ideal K L ψ J = galois_character_on_ideal K L ψ J' := by
    rintro J J' blo_104 hJ' ⟨a, b, A, B, ha, hb, hA, hB, h_measurable_7, weight_le, heq⟩
    have hsa : Ideal.span {a} ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact ha.1
    have qua_113 : Ideal.span {b} ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact hb.1
    have hnA : Ideal.relNorm (𝓞 K) A ≠ ⊥ := by rwa [Ne, Ideal.relNorm_eq_bot_iff]
    have hnB : Ideal.relNorm (𝓞 K) B ≠ ⊥ := by rwa [Ne, Ideal.relNorm_eq_bot_iff]
    have hpa : Ideal.span {a} * Ideal.relNorm (𝓞 K) A ≠ ⊥ := by
      rw [Ne, Ideal.mul_eq_bot, not_or]; exact ⟨hsa, hnA⟩
    have hpb : Ideal.span {b} * Ideal.relNorm (𝓞 K) B ≠ ⊥ := by
      rw [Ne, Ideal.mul_eq_bot, not_or]; exact ⟨qua_113, hnB⟩
    have e := congrArg (galois_character_on_ideal K L ψ) heq
    rw [galois_character_on_ideal_mul ψ hpa blo_104, galois_character_on_ideal_mul ψ hsa hnA, galois_character_on_ideal_mul ψ hpb hJ',
      galois_character_on_ideal_mul ψ qua_113 hnB, hlo_136 a ha, hlo_136 b hb, ideal_galois_condition_of_maximal hab ψ h_loc_23217 hA h_measurable_7,
      ideal_galois_condition_of_maximal hab ψ h_loc_23217 hB weight_le] at e
    simpa using e
  let χ : valuation_matches_extension.galois_index_type K L m → ℂ := fun x => galois_character_on_ideal K L ψ (Classical.choose (valuation_matches_extension.exists_coprime_ideal_representative_1 x))
  have hχ : ∀ (J : Ideal (𝓞 K)) (blo_104 : J ≠ ⊥ ∧ IsCoprime J m),
      χ (valuation_matches_extension.coprime_ideal_class blo_104) = galois_character_on_ideal K L ψ J := by
    intro J blo_104
    obtain ⟨hJ', heq⟩ := Classical.choose_spec (valuation_matches_extension.exists_coprime_ideal_representative_1 (valuation_matches_extension.coprime_ideal_class (M := L) blo_104))
    exact hconst _ _ hJ'.1 blo_104.1 ((valuation_matches_extension.coprime_class_mul hJ' blo_104).mp heq)
  have hmem : ∀ x, χ x ∈ Set.range fun g : Gal(L/K) => (ψ g : ℂ) := by
    intro x
    obtain ⟨g, hg⟩ := galois_character_eq_value ψ (Classical.choose (valuation_matches_extension.exists_coprime_ideal_representative_1 x))
    exact ⟨g, hg.symm⟩
  let f : valuation_matches_extension.galois_index_type K L m → Set.range fun g : Gal(L/K) => (ψ g : ℂ) := fun x => ⟨χ x, hmem x⟩
  have hf : Function.Surjective f := by
    rintro ⟨_, g, rfl⟩
    obtain ⟨J, h_loc_16021, h_mem_2078, blo_104⟩ := exists_coprime_ideal_of_frobenius ψ m hsurj g
    exact ⟨valuation_matches_extension.coprime_ideal_class (M := L) ⟨h_loc_16021, h_mem_2078⟩, Subtype.ext (by simp only [f, hχ, blo_104])⟩
  have hbij : Function.Bijective f := hf.bijective_of_nat_card_le (by
    rw [valuation_matches_extension.card_galois_index_type, hidx, card_character_range_eq_finrank ψ hψ])
  constructor
  · intro h1
    have e : f (valuation_matches_extension.coprime_ideal_class (M := L) ⟨hI0, hIm⟩) = f (valuation_matches_extension.coprime_ideal_class (M := L) (valuation_matches_extension.top_ne_bot_and_coprime m)) :=
      Subtype.ext (by simp only [f, hχ, h1, galois_character_top])
    exact (valuation_matches_extension.coprime_class_mul _ _).mp (hbij.1 e)
  · exact h I hI0 hIm

theorem faithful_character_of_full_ideal_index (ψ : Gal(L/K) →* ℂˣ) (hψ : Function.Injective ψ)
    {m : Ideal (𝓞 K)} (hm : m ≠ ⊥)
    (h_loc_23217 : ∀ p : Ideal (𝓞 K), p.IsMaximal → ideal_galois_condition K L p → m ≤ p)
    (hidx : ideal_index_2 K L m = Module.finrank K L)
    (hsurj : Subgroup.closure {g : Gal(L/K) | ∃ p : Ideal (𝓞 K), p.IsMaximal ∧
      ¬ ideal_galois_condition K L p ∧ IsCoprime p m ∧ frobenius_scaling_of_pow_mem_subring K L p = g} = ⊤)
    (h : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I m → galois_character_on_ideal K L ψ I = 1 →
      ideal_congruent K L m I ⊤) :
    ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I m →
      (galois_character_on_ideal K L ψ I = 1 ↔ ideal_congruent K L m I ⊤) := by
  classical
  intro I hI0 hIm
  have := finite_galois_index m hidx
  have := valuation_matches_extension.galois_index_is_cancel_mul K L m
  have h_loc_18223 : ∀ (J J' : Ideal (𝓞 K)) (blo_104 : J ≠ ⊥ ∧ IsCoprime J m) (hJ' : J' ≠ ⊥ ∧ IsCoprime J' m),
      galois_character_on_ideal K L ψ J = galois_character_on_ideal K L ψ J' → valuation_matches_extension.coprime_ideal_class (M := L) blo_104 = valuation_matches_extension.coprime_ideal_class hJ' := by
    intro J J' blo_104 hJ' heq
    obtain ⟨g, hg⟩ := galois_character_eq_value ψ J'
    obtain ⟨N, lie_103, h_loc_4948, hN⟩ := exists_coprime_ideal_of_frobenius ψ m hsurj g⁻¹
    have h_le_7275 : N ≠ ⊥ ∧ IsCoprime N m := ⟨lie_103, h_loc_4948⟩
    have bounded_field_representation_one : (ψ g : ℂ) * ψ g⁻¹ = 1 := by
      rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
    have h1 : galois_character_on_ideal K L ψ (J * N) = 1 := by
      rw [galois_character_on_ideal_mul ψ blo_104.1 lie_103, heq, hg, hN, bounded_field_representation_one]
    have h2 : galois_character_on_ideal K L ψ (J' * N) = 1 := by
      rw [galois_character_on_ideal_mul ψ hJ'.1 lie_103, hg, hN, bounded_field_representation_one]
    have r1 := (valuation_matches_extension.coprime_class_mul (M := L) (valuation_matches_extension.mul_ne_bot_and_coprime blo_104 h_le_7275) (valuation_matches_extension.top_ne_bot_and_coprime m)).mpr
      (h _ (valuation_matches_extension.mul_ne_bot_and_coprime blo_104 h_le_7275).1 (valuation_matches_extension.mul_ne_bot_and_coprime blo_104 h_le_7275).2 h1)
    have r2 := (valuation_matches_extension.coprime_class_mul (M := L) (valuation_matches_extension.mul_ne_bot_and_coprime hJ' h_le_7275) (valuation_matches_extension.top_ne_bot_and_coprime m)).mpr
      (h _ (valuation_matches_extension.mul_ne_bot_and_coprime hJ' h_le_7275).1 (valuation_matches_extension.mul_ne_bot_and_coprime hJ' h_le_7275).2 h2)
    have e1 : valuation_matches_extension.coprime_ideal_class (M := L) blo_104 * valuation_matches_extension.coprime_ideal_class h_le_7275 = 1 := by
      rw [← valuation_matches_extension.coprime_ideal_class_mul, ← valuation_matches_extension.coprime_ideal_class_of_extension]; exact r1
    have e2 : valuation_matches_extension.coprime_ideal_class (M := L) hJ' * valuation_matches_extension.coprime_ideal_class h_le_7275 = 1 := by
      rw [← valuation_matches_extension.coprime_ideal_class_mul, ← valuation_matches_extension.coprime_ideal_class_of_extension]; exact r2
    exact mul_right_cancel (e1.trans e2.symm)
  have hV : ∀ v : Set.range (fun g : Gal(L/K) => (ψ g : ℂ)),
      ∃ J : Ideal (𝓞 K), (J ≠ ⊥ ∧ IsCoprime J m) ∧ galois_character_on_ideal K L ψ J = v := by
    rintro ⟨_, g, rfl⟩
    obtain ⟨J, h_loc_16021, h_mem_2078, blo_104⟩ := exists_coprime_ideal_of_frobenius ψ m hsurj g
    exact ⟨J, ⟨h_loc_16021, h_mem_2078⟩, blo_104⟩
  let G : Set.range (fun g : Gal(L/K) => (ψ g : ℂ)) → valuation_matches_extension.galois_index_type K L m :=
    fun v => valuation_matches_extension.coprime_ideal_class (Classical.choose_spec (hV v)).1
  have hmem : ∀ J : Ideal (𝓞 K), galois_character_on_ideal K L ψ J ∈ Set.range fun g : Gal(L/K) => (ψ g : ℂ) := by
    intro J
    obtain ⟨g, hg⟩ := galois_character_eq_value ψ J
    exact ⟨g, hg.symm⟩
  have hG : ∀ (J : Ideal (𝓞 K)) (blo_104 : J ≠ ⊥ ∧ IsCoprime J m),
      G ⟨galois_character_on_ideal K L ψ J, hmem J⟩ = valuation_matches_extension.coprime_ideal_class blo_104 := fun J blo_104 =>
    h_loc_18223 _ _ _ blo_104 (Classical.choose_spec (hV ⟨galois_character_on_ideal K L ψ J, hmem J⟩)).2
  have h_le_3485 : Function.Surjective G := by
    intro x
    obtain ⟨J, blo_104, rfl⟩ := valuation_matches_extension.exists_coprime_ideal_representative_1 x
    exact ⟨_, hG J blo_104⟩
  have hbij : Function.Bijective G := h_le_3485.bijective_of_nat_card_le (by
    rw [valuation_matches_extension.card_galois_index_type, hidx, card_character_range_eq_finrank ψ hψ])
  constructor
  · exact h I hI0 hIm
  · intro hrel
    have e : G ⟨galois_character_on_ideal K L ψ I, hmem I⟩ = G ⟨galois_character_on_ideal K L ψ ⊤, hmem ⊤⟩ := by
      rw [hG I ⟨hI0, hIm⟩, hG ⊤ (valuation_matches_extension.top_ne_bot_and_coprime m)]
      exact (valuation_matches_extension.coprime_class_mul _ _).mpr hrel
    have := congrArg Subtype.val (hbij.1 e)
    simpa [galois_character_top] using this

end

end two_operator_vanishing_principle

end Deduction_1
