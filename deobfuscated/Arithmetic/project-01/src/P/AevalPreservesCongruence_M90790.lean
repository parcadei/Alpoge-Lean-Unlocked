import P.DifferentialGeneratingSystem_M97374

set_option autoImplicit false
noncomputable section
open AbelianSetting_1 CategoryTheory MonObj Matrix Multiplicative MulAction

namespace TorsionPoints_1.P.has_rational_point_1

section
variable {period_function_space β : Type} [Group period_function_space] [Fintype β] [DecidableEq β]

def ev (n : ℕ+) : TorsionPoints_1.compatible_residues →+* ZMod n := (Pi.evalRingHom (fun N : ℕ+ => ZMod N) n).comp TorsionPoints_1.compatible_residues.subtype

theorem prime_power_sum_eq_sum_components {κ : Type} (n : ℕ+) (u : Matrix κ β TorsionPoints_1.compatible_residues) : TorsionPoints_1.pow_100 n u = u.map (ev n) := rfl

def aeval_preserves_congruence (L : TorsionPoints_1.DerivationEmbeddingInvariance period_function_space β) (n : ℕ+) : MulAction period_function_space (β → ZMod n) where
  smul s p := TorsionPoints_1.pow_100 n (L.ρ s) *ᵥ p
  one_smul p := by
    change TorsionPoints_1.pow_100 n (L.ρ 1) *ᵥ p = p
    rw [map_one, prime_power_sum_eq_sum_components, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]
  mul_smul s t p := by
    change TorsionPoints_1.pow_100 n (L.ρ (s * t)) *ᵥ p = TorsionPoints_1.pow_100 n (L.ρ s) *ᵥ (TorsionPoints_1.pow_100 n (L.ρ t) *ᵥ p)
    rw [map_mul, prime_power_sum_eq_sum_components, prime_power_sum_eq_sum_components, prime_power_sum_eq_sum_components, Matrix.map_mul, mulVec_mulVec]

def pm (L : TorsionPoints_1.DerivationEmbeddingInvariance period_function_space β) (n : ℕ+) : period_function_space →* Equiv.Perm (β → ZMod n) :=
  letI := aeval_preserves_congruence L n
  { toFun := MulAction.toPerm
    map_one' := Equiv.ext (one_smul period_function_space)
    map_mul' := fun s t => Equiv.ext (mul_smul s t) }

theorem period_map_eq_matrix_mul_vec (L : TorsionPoints_1.DerivationEmbeddingInvariance period_function_space β) (n : ℕ+) (s : period_function_space) (p : β → ZMod n) :
    pm L n s p = TorsionPoints_1.pow_100 n (L.ρ s) *ᵥ p := rfl
end

theorem prime_le_card_fixed_points {β : Type} [Fintype β] [DecidableEq β] (n : ℕ+) [Fact (n : ℕ).Prime]
    (hβ : Fintype.card β ≠ 0) (S : Subgroup (Equiv.Perm (β → ZMod n))) (hS : IsPGroup (n : ℕ) S)
    (h0 : ∀ x ∈ S, x 0 = 0) : ((n : ℕ) : ℕ∞) ≤ (fixedPoints S (β → ZMod n)).encard := by
  have h_loc_17015 : (n : ℕ) ∣ Nat.card (β → ZMod n) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]
    exact dvd_pow_self _ hβ
  have h1 : Nat.card (β → ZMod n) % n = Nat.card (fixedPoints S (β → ZMod n)) % n :=
    hS.card_modEq_card_fixedPoints _
  have h_loc_10630 : (n : ℕ) ∣ Nat.card (fixedPoints S (β → ZMod n)) :=
    Nat.dvd_of_mod_eq_zero (by rw [← h1]; exact Nat.mod_eq_zero_of_dvd h_loc_17015)
  have eva_108 : (fixedPoints S (β → ZMod n)).Nonempty := ⟨0, fun x => h0 x.1 x.2⟩
  have hfin : (fixedPoints S (β → ZMod n)).Finite := Set.toFinite _
  haveI := eva_108.to_subtype
  rw [← hfin.cast_ncard_eq, ← Nat.card_coe_set_eq]
  exact_mod_cast Nat.le_of_dvd Nat.card_pos h_loc_10630

theorem exists_base_coordinates_of_galois_stable_line {K : Ground_1} {A : AbelianVariety_1 K} {g : ℕ} (Φ : TorsionPoints_1.DifferentialGeneratingSystem A g) (n : ℕ+) (s : TorsionPoints_1.compatible_group_actions K)
    (h : ∀ P : TorsionPoints_1.TranslatedThresholdFamily A, P ^ (n : ℕ) = 1 → TorsionPoints_1.arithmeticAction_1 s P = P) (p : SiegelGeometry.power_series_order_ideal g → ZMod n) :
    pm Φ.L n s p = p := by
  have e := Φ.law s n p
  rw [h (Φ.t n (ofAdd p)) (((Φ.exists_intertwining_endomorphism n).2 _).1 (MonoidHom.mem_range.2 ⟨_, rfl⟩))] at e
  rw [period_map_eq_matrix_mul_vec]
  exact (ofAdd.injective ((Φ.exists_intertwining_endomorphism n).1 e)).symm

theorem addition_formula_derivatives {K : Ground_1} {A : AbelianVariety_1 K} {g : ℕ} (Φ : TorsionPoints_1.DifferentialGeneratingSystem A g) (hg : g ≠ 0) (n : ℕ+)
    (hn : (n : ℕ).Prime) (H : Subgroup (TorsionPoints_1.compatible_group_actions K))
    (hs : ∀ s ∈ H, ∃ k : ℕ, ∀ P : TorsionPoints_1.TranslatedThresholdFamily A, P ^ (n : ℕ) = 1 → TorsionPoints_1.arithmeticAction_1 (s ^ (n : ℕ) ^ k) P = P) :
    ((n : ℕ) : ℕ∞) ≤ {P : TorsionPoints_1.TranslatedThresholdFamily A | IsOfFinOrder P ∧ ∀ s ∈ H, TorsionPoints_1.arithmeticAction_1 s P = P}.encard := by
  haveI := Fact.mk hn
  have hG : IsPGroup (n : ℕ) (H.map (pm Φ.L n)) := by
    rintro ⟨x, hx⟩
    obtain ⟨s, h_le_8393, rfl⟩ := Subgroup.mem_map.1 hx
    obtain ⟨k, hk⟩ := hs s h_le_8393
    refine ⟨k, Subtype.ext ?_⟩
    have e : pm Φ.L n (s ^ (n : ℕ) ^ k) = 1 := Equiv.ext (exists_base_coordinates_of_galois_stable_line Φ n _ hk)
    rw [map_pow] at e
    simpa using e
  have hc : Fintype.card (SiegelGeometry.power_series_order_ideal g) ≠ 0 := by
    simp only [SiegelGeometry.power_series_order_ideal, Fintype.card_sum, Fintype.card_fin]; omega
  have hinj : Set.InjOn (fun p : SiegelGeometry.power_series_order_ideal g → ZMod n => Φ.t n (ofAdd p))
      (fixedPoints (H.map (pm Φ.L n)) (SiegelGeometry.power_series_order_ideal g → ZMod n)) :=
    fun p _ q _ h => ofAdd.injective ((Φ.exists_intertwining_endomorphism n).1 h)
  refine (prime_le_card_fixed_points n hc _ hG ?_).trans (hinj.encard_image.symm.le.trans (Set.encard_mono ?_))
  · intro x hx
    obtain ⟨s, -, rfl⟩ := Subgroup.mem_map.1 hx
    rw [period_map_eq_matrix_mul_vec, mulVec_zero]
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨isOfFinOrder_iff_pow_eq_one.2 ⟨(n : ℕ), n.pos,
      ((Φ.exists_intertwining_endomorphism n).2 _).1 (MonoidHom.mem_range.2 ⟨_, rfl⟩)⟩, fun s h_le_8393 => ?_⟩
    have e : pm Φ.L n s p = p := hp ⟨pm Φ.L n s, Subgroup.mem_map_of_mem _ h_le_8393⟩
    rw [period_map_eq_matrix_mul_vec] at e
    show TorsionPoints_1.arithmeticAction_1 s (Φ.t n (ofAdd p)) = Φ.t n (ofAdd p)
    rw [Φ.law, e]

end TorsionPoints_1.P.has_rational_point_1

open AbelianSetting_1 in
theorem TorsionPoints_1.P.has_rational_point_of_cm_field_properties (hW : TorsionPoints_1.CMFieldProperties_1) : TorsionPoints_1.has_rational_point_1 := by
  intro K _ A _ Φ X hT hd l hl hs
  have h := TorsionPoints_1.P.has_rational_point_1.addition_formula_derivatives Φ hd ⟨l, hl.pos⟩ hl (fixingSubgroup (TorsionPoints_1.compatible_group_actions K) {ζ : Algebraic_1 | IsOfFinOrder ζ})
    (fun s h_le_8393 => hs s fun ζ hζ => (mem_fixingSubgroup_iff _).1 h_le_8393 ζ hζ)
  have h' : (l : ℕ∞) ≤ _ := h
  have hsub : {P : TorsionPoints_1.TranslatedThresholdFamily A | IsOfFinOrder P ∧
        ∀ s ∈ fixingSubgroup (TorsionPoints_1.compatible_group_actions K) {ζ : Algebraic_1 | IsOfFinOrder ζ}, TorsionPoints_1.arithmeticAction_1 s P = P} ⊆
      {P : TorsionPoints_1.TranslatedThresholdFamily A | IsOfFinOrder P ∧
        ∀ s : Algebraic_1 ≃ₐ[K] Algebraic_1, (∀ x, TorsionPoints_1.IsCM_1 x → s x = x) → TorsionPoints_1.arithmeticAction_1 s P = P} :=
    fun P hP => ⟨hP.1, fun s hs' => hP.2 s ((mem_fixingSubgroup_iff _).2 fun ζ hζ => hs' ζ (hW.1 ζ hζ))⟩
  exact_mod_cast h'.trans ((Set.encard_mono hsub).trans hT.1)
